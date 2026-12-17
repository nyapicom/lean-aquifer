"""Aquifer read-only MCP server (stage 2, ADR 0010).

Usage:
  uv run python -m aquifer_mcp.main --project <served Lake project> --serve-bin <aquifer-serve> \
    --modules Mathlib,Compfiles \
    --corpus compfiles <keys.ndjson> <sources.ndjson> <corpus source root> \
    --local <local.ndjson> [--exclude <names.txt>] --attempts <attempts.sqlite>

All statements are elaborated against one Mathlib version (the served project's). Statement IDs
are provisional (`v0:stmt:…`, ADR 0010 §2).
"""
import sqlite3
import argparse
import contextlib
import json
import os
import re
import sys

from mcp.server.fastmcp import FastMCP
from mcp.server.fastmcp.utilities import func_metadata
from mcp.types import TextContent

from .attempts import Attempts
from . import calls, hot
from . import memo, partial, targets, terms
from .prior_art import attach as attach_prior_art, mark_work, prior_art
from .renames import renames
from . import source_context
from .lexical import LexicalIndex
from .nl import NLIndex, goal_query, load_summaries
from .lean import LeanServer
from .verify import compile_messages, verify_file

LEGACY_INSTRUCTIONS = """Aquifer is a shared base of kernel-verified Lean 4 + Mathlib results (theorems with \
proofs, and open statements), looked up by meaning. Someone may already have proved your goal or \
the lemmas it needs. Before proving anything non-trivial:
1. `resolve` the statement: an existing proof of the same statement (up to normalization) solves it.
2. `search` with `source` if you know where the problem comes from (e.g. "imo:1969:1"): other \
formalizations of the same problem and their proved lemmas.
3. `search` with `goal` for the statement and for subgoals you get stuck on: results usable by \
`exact` / `apply`, with the module to import.
Use `get` (with `fields: ["proof_body"]`) to read a proof, `expand` to see the definitions a statement \
uses, and `check` to verify your file. Results are only as good as their verification: prefer \
"proved" statements."""

INSTRUCTIONS = """Aquifer helps connect existing Lean results to the proof you are working on.
Use `check` for feedback on your current file. At a `sorry` or a failed tactic it can suggest
stored results in the actual local context, including the import and a `hint` to use there.
`proof_checked: true` means the proposed proof term was checked by the kernel; other candidates
may leave obligations. Add the required import and check the edited file. Avoid treating an
unproved or unverified statement as a usable result.
Use `search` for goals or known sources, `resolve` for equivalent statements, and `get`/`expand`
when you need a proof or its definitions. `search` with `query` takes plain English: describe the
fact or concept you need (e.g. "product of homogeneous polynomials in two variables", "integer
solutions of a^2 + b^2 + c^2 = a^2 b^2"). It finds results stated with other definitions than
yours, which goal search cannot match. You do not need to call every tool before each step.
Before delivering a complete file, call `verify` with its target theorem name: it compiles the
file with its own imports and audits that theorem's axioms."""

# Historical benchmarks keep their instructions and explicitly disable automatic suggestions.
instruction_mode = os.environ.get("AQUIFER_MCP_INSTRUCTIONS", "on")
mcp = FastMCP("aquifer", instructions=None if instruction_mode == "off" else
              LEGACY_INSTRUCTIONS if instruction_mode == "legacy" else INSTRUCTIONS)
lexical = LexicalIndex()
nl_index = NLIndex()
lean: LeanServer
attempts: Attempts
source_roots: dict[str, str] = {}  # corpus -> directory of its Lean sources

DECL_START = re.compile(r"^(?:@\[|/--|private |protected |noncomputable |theorem |lemma |problem |def |abbrev |"
                        r"instance |structure |inductive |class |namespace |end |section |open |variable |set_option |attribute |#)")


def module_path(root: str, module: str) -> str:
    # `FormalConjectures.ErdosProblems.«53»` is the file `FormalConjectures/ErdosProblems/53.lean`
    return os.path.join(root, *[c.strip("«»") for c in module.split(".")]) + ".lean"


DECL_KEYWORDS = "theorem|lemma|problem|def|abbrev|structure|inductive|class|instance"


SCOPE_OPEN = re.compile(r"^(namespace|section|noncomputable section)\b\s*([\w.']*)")
SCOPE_END = re.compile(r"^end\b\s*([\w.']*)")


def proof_body(corpus: str | None, module: str, name: str) -> str | None:
    """The source text of a declaration (from its keyword to the next top-level declaration).
    Without a known corpus root, the served project's packages are looked in (Mathlib, ...)."""
    roots = [source_roots[corpus]] if corpus in source_roots else list(source_roots.values())
    if lean_project := getattr(globals().get("lean"), "project", None):
        pkgs = os.path.join(lean_project, ".lake", "packages")
        if os.path.isdir(pkgs):
            roots += [os.path.join(pkgs, d) for d in sorted(os.listdir(pkgs))]
    path = next((p for p in (module_path(r, module) for r in roots) if os.path.exists(p)), None)
    if path is None:
        return None
    lines = open(path, encoding="utf-8").read().split("\n")
    last = name.split(".")[-1]
    pat = re.compile(rf"^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:private |protected )?(?:noncomputable )?"
                     rf"(?:{DECL_KEYWORDS})\s+((?:[\w.]*\.)?{re.escape(last)})(?![\w'])")
    # The first declaration with the same last component was taken: `get("Set.Triplewise")`
    # returned the body of a `Triplewise` outside `namespace Set` in the same file
    # (dogfood/log/2026-12-10-erdos70-erdos-rado.md friction 14). Track the namespaces and
    # prefer the declaration whose full name is `name`.
    scopes: list[tuple[str, str]] = []  # (kind, name) of open namespace/section blocks
    first = None
    for i, line in enumerate(lines):
        if (m := SCOPE_OPEN.match(line)):
            scopes.append((m.group(1), m.group(2) or ""))
            continue
        if SCOPE_END.match(line):
            if scopes:  # `end` closes exactly one block (`namespace A.B` is one)
                scopes.pop()
            continue
        if not (m := pat.match(line)):
            continue
        declared = m.group(1)
        if declared.startswith("_root_."):
            full = declared[len("_root_."):]
        else:
            ns = ".".join(n for k, n in scopes if k == "namespace" and n)
            full = f"{ns}.{declared}" if ns else declared
        if first is None:
            first = i
        if full == name:
            first = i
            break
    if first is None:
        return None
    j = first + 1
    while j < len(lines) and not DECL_START.match(lines[j]):
        j += 1
    return "\n".join(lines[first:j]).rstrip()


def lean_source(file: str) -> tuple[str | None, dict | None]:
    """`file` is the text of a Lean file or the absolute path of a `.lean` file.
    Returns (source, None) or (None, error response)."""
    if "\n" in file or not file.strip().endswith(".lean"):
        return file, None
    path = os.path.expanduser(file.strip())
    if not os.path.isabs(path):
        return None, {"ok": False, "passed": False,
                      "error": f"relative path {file!r}: pass an absolute path or the file's text"}
    try:
        return open(path, encoding="utf-8").read(), None
    except OSError as exc:
        return None, {"ok": False, "passed": False, "error": f"cannot read {path}: {exc}"}


def ref(id_or_name: str) -> dict:
    return {"id": id_or_name} if id_or_name.startswith("v0:stmt:") else {"name": id_or_name}


@mcp.tool(structured_output=False)
async def resolve(statement: str, opens: list[str] | None = None) -> dict:
    """Look up a statement by meaning, not by name.

    `statement` is a closed Lean proposition, e.g. "∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3)",
    elaborated with `import Mathlib` (and the namespaces in `opens`). Returns its ID and the stored
    statements equal to it after normalization: "L0" (same up to names of bound variables, etc.),
    "L1" (definitionally equal by unfolding reducible definitions), "L2" (equal after pushing
    negations, currying, unfolding local definitions; proved by the kernel). Each match says whether
    it is proved and its sources (e.g. "imo:1959:1")."""
    return finish(await lean.request({"op": "resolve", "stmt": statement, "opens": opens or []}))


@mcp.tool(structured_output=False)
async def search(goal: str | None = None, source: str | None = None, query: str | None = None,
                 opens: list[str] | None = None, limit: int = 10, mode: str = "auto",
                 proved_only: bool = False, name: str | None = None, module: str | None = None,
                 offset: int = 0, imports: list[str] | None = None, detail: bool = False,
                 category: str | None = None, unproven_only: bool = False) -> dict:
    """Find stored results that close or reduce a goal, match a description, or share a source.

    - `query`: plain English (or keywords) describing the fact, object or problem you need, e.g.
      "least value of f(1998) for f(n^2 f(m)) = m f(n)^2", "homogeneous polynomial evaluation is
      multiplicative". Matches names, docstrings, the docstrings of the definitions a statement
      uses, and problem texts. Use it when your statement uses your own definitions, or when goal
      search finds nothing. Results are not applied to your goal: read the `type`, then `get` it.
      `proved_only` keeps proved statements only. `unproven_only` keeps unproven statements without
      a served `external_proof`, and `category` filters formal-conjectures statements (e.g.
      "research solved", "research open"). With `imports`, relevant memo entries
      from the named modules (e.g. "AquiferMemo.InducedDensity") receive priority.

    - `goal`: a closed Lean proposition. Leading `∀`/`→` are taken as hypotheses. Returns
      candidates whose conclusion unifies with the goal's conclusion, with `hint` ("exact X" or
      "apply X"), `new_goals` (hypotheses left after using the goal's own hypotheses), and the
      module to import. Commutativity etc. are not taken into account (like `exact?`).
    - `mode`: auto adds up to three text matches if no checked exact candidate was found.
      type returns type matches only; lexical ranks by name and statement text only. Related
      results have not been applied. remaining_conditions describes unmatched parameters
      after matching local assumptions (not the literal goals of running the bare apply hint).
    - `source`: a source ID such as "imo:2024:2", "putnam:1962:a5", "erdos:1135": every stored
      statement formalizing that problem (problem statements and their auxiliary lemmas), the
      problem's own file first, up to `limit` (`total` gives the count; `proved_only` applies).
      By default each row is short: `name`, `status`, `trust`, `category`, `axioms` (an index
      into the response's `axiom_sets`) and how many prior-art links it has (`public_proofs`,
      `public_proofs_by_authors`, `public_proofs_by_paper`, `palomar`, `upstream_pr`: counts; `upstream_formal_proof`,
      `external_proof`: true; `work_proof`: the file), and `prior_art` gives the repositories'
      names, the number of Palomar entries, the open upstream PRs' numbers and, for each paper the
      statements cite, how many files quote it (`papers`; 0: searched, none). For the links themselves, the docstrings and the statements, pass
      `detail=True`, or `name` (a statement's name or its tail, e.g. "variants.split") for those
      rows only. With details: `other_sources` lists
      the sources besides the one asked for. The rows of the problem's own file carry `doc` (the
      statement's docstring: literature, what it claims) and `statement` (as written), and
      `definitions` gives that file's definitions they use (doc and source). Prior art comes with it: `work_proof` (a work file
      here that restates and proves the statement), `public_proofs` (GitHub code search for the
      statement's name: repository and path), `public_proofs_by_authors` (files naming the
      result after the people its docstring credits, `AhlswedeKhachatrian`: a proof may be stated
      with other names and definitions; read it), `public_proofs_by_paper` (`.lean` files and
      formal-papers modules quoting the arXiv number or title of a paper the statement cites:
      a proof named after the paper's results, e.g. `Nat.exists_sumTwoSqCount_le`;
      `prior_art.papers` lists each paper searched, with the formal-papers declarations citing it
      by role, `proves`/`states`/`conjectures`) and `prior_art.repos` (public repositories with a
      proof for this problem number; `lines`/`bytes` of the proof file, `tree`: its directory's
      `.lean` files, size, largest files and `name_groups` (`Gaussian`: 27), to judge what a
      proof needed; `local_imports`: the modules of that repository the proof
      imports, with their module doc: general tools for the problem's other statements;
      `mentions`: for each statement, the proof's lines naming it, its CamelCase form, its papers'
      authors or arXiv numbers, or "none of … in N .lean files": the proof does not state it
      under those names), and `upstream_formal_proof` (a `formal_proof` link the
      statement has on formal-conjectures' main branch, which may be newer than the served
      version: a proof already exists), `upstream_pr` (a `formal_proof` link added by an open
      pull request on formal-conjectures; `prior_art.upstream_prs` lists the open PRs changing
      the statement's file), `prior_art.proof_files` (each linked proof file's lines, module doc,
      and the modules it imports from other packages, with their repository, lines and title:
      a proof under other names, e.g. formal-papers' `LandauSieve`), and for "erdos:N" `prior_art.palomar` (Palomar registry
      entries naming the problem, with titles: a result may be registered under other theorem
      names, so read the titles) and a row's `palomar` (an entry registering that statement's own
      name). These are links, not checked by Aquifer.
      With the memo served, `source="memo"` lists the memo topics and `source="memo:Sidon"` the
      entries of `AquiferMemo.Sidon` (name, kind, first sentence of the docstring, type, and
      definition `value` for `def`/`abbrev`, status, axioms). Pass `name` to filter by words,
      `limit` (up to 200) for more entries, `detail=True` for untruncated types/values, or the
      response's `next_offset` as `offset` to continue a memo topic listing.
      For target exploration (unproven `research solved` statements without served `external_proof`
      or sorry-free `work_proof`; pass `detail=True` to include work_proofs and types, `category`
      to override the category, `limit`/`offset` to page, `name` to filter):
      `source="erdos:unproven"` / `source="erdos:unproven:<N>"` (or `<N>..<M>`) lists Erdős targets
      in problem-number order; `source="memo:targets"` / `source="memo:targets:<Topic>"` lists
      targets matching the memo library (by relevance, or append `:<N>` / `:<N>..<M>` for Erdős
      problem-number order from N), with matched `memo_topics` and candidate `memo_lemmas`.
    - `name`: a name or fragment such as "Nat.Coprime.mul" or "ordCompl_mul": constants of the whole
      environment (Mathlib included, docstring or not) whose name contains its words, with types,
      and for `def`/`abbrev`, `kind` and definition body `value` (`detail=True` for longer types
      and values). Deprecated names are left out, except one named exactly: it comes first with
      `deprecated` (`use`: the replacement); a name Mathlib renamed and deleted brings the current
      name first, with `renamed_from`.
    - `module`: a module ("Mathlib.Order.LeftRightLim") or a namespace ("StieltjesFunction"): the
      names it declares, sorted (a namespace's grouped by module, relative to it; up to 300).
      Without `name` or `detail`, names only; with `name` (only names containing all of its words,
      with types and `def`/`abbrev` values up to 50 matches) or `detail=True` (with types/values up
      to 100 entries). An unknown module returns `modules_like`.
    A result with `external_proof` is not proved here, but a proof of it is linked elsewhere
    (formal-conjectures' `formal_proof`: kind and link; not checked by Aquifer). A
    formal-conjectures statement carries its `category` ("research open", "research solved",
    "textbook", "test", "API"); `status: "unproven"` means its body is `sorry`.
    A memo result's `provenance` is an index into the response's `provenance_sets`.
    Mathlib itself is not indexed; use `exact?` / Loogle for Mathlib lemmas."""
    if proved_only and unproven_only:
        return finish({"ok": False, "error": "cannot set both proved_only and unproven_only"})
    unproven_spec = targets.parse_unproven_source(source) if source else None
    memo_target_spec = targets.parse_memo_targets_source(source) if source else None
    paged_source = bool(source and not module and (
        unproven_spec is not None or memo_target_spec is not None or
        (source.startswith("memo:") and "memo" in source_roots)
    ))
    if offset < 0 or (offset and not paged_source):
        return finish({"ok": False, "error": "offset must be nonnegative and is only used for paged source listings"})
    if module:
        return finish(await module_listing(module, name, detail))
    if unproven_spec is not None:
        if proved_only:
            return finish({"ok": False, "error": "proved_only cannot be used with erdos:unproven"})
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(await targets.unproven_listing(
            nl_index, lean, unproven_spec, categories, external_proofs, prior_art,
            source, limit, offset=offset, name=name, detail=detail, category=category))
    if memo_target_spec is not None:
        if proved_only:
            return finish({"ok": False, "error": "proved_only cannot be used with memo:targets"})
        if "memo" not in source_roots:
            return finish({"ok": False, "error": "memo corpus is not served"})
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(await targets.memo_targets(
            nl_index, lean, source_roots["memo"], memo_target_spec, categories, external_proofs, prior_art,
            source, limit, offset=offset, name=name, detail=detail, category=category))
    if source and (source == "memo" or source.startswith("memo:")) and "memo" in source_roots:
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(await memo.listing(lean, source_roots["memo"], source, limit, proved_only, offset,
                                         name=name, detail=detail))
    if source and not (source == "memo" or source.startswith("memo:")):
        r = finish(await source_search(source, limit, proved_only, name, detail or bool(name)))
        return r if detail or name else compact_source(r)
    return finish(await search_inner(goal, source, query, opens, limit, mode, proved_only, name, offset, imports,
                                     detail, category=category, unproven_only=unproven_only))


async def source_search(source: str, limit: int, proved_only: bool, name: str | None, detail: bool) -> dict:
    """`search(source=…)`, with `name`: only the rows whose name is it or ends with it (or, if
    none does, contains it)."""
    if not 1 <= limit <= 200:
        return {"ok": False, "error": "limit between 1 and 200 for source search"}
    r = await lean.request({"op": "source", "source": source})
    if name and r.get("ok") and isinstance(r.get("statements"), list):
        want = name.strip()
        rows = r["statements"]
        hit = [s for s in rows if s.get("name") == want or str(s.get("name", "")).endswith("." + want)]
        hit = hit or [s for s in rows if want in str(s.get("name", ""))]
        if not hit:
            return {"ok": False, "error": f"no statement of {source} named like {want}",
                    "names": [s.get("name") for s in rows][:50]}
        r["statements"] = hit
    r = limit_source(r, source, limit, proved_only)
    add_source_context(r)
    return await attach_prior_art(r, source, detail)


# The rows of a source search by default (ADR 0031 decision 2: `search(source="erdos:89")` took
# 11 to 22 thousand characters, 26 calls 114 thousand in one Plan, docs/retro/2026-12-16.md)
SOURCE_ROW_KEEP = ("name", "status", "trust", "category", "axioms")
SOURCE_DETAIL = ("rows: name, status, trust, category, axioms, and prior-art counts; "
                 "detail=true (or name=<statement>) for links, docstrings, statements, definitions")


def compact_source(r: dict) -> dict:
    """The short form of a source search: each row's name, status and whether it has prior art
    (a count or `true`), and `prior_art` as the repositories' names and the number of Palomar
    entries. Axioms stay (invariant 4)."""
    if not isinstance(r, dict) or not r.get("ok") or not isinstance(r.get("statements"), list):
        return r
    rows = []
    for s in r["statements"]:
        row = {k: s[k] for k in SOURCE_ROW_KEEP if k in s}
        for k in ("public_proofs", "palomar", "upstream_pr"):
            if s.get(k):
                row[k] = len(s[k])
        for k in ("public_proofs_by_authors", "public_proofs_by_paper"):
            if s.get(k):
                row[k] = sum(len(v) for v in s[k].values())
        for k in ("upstream_formal_proof", "external_proof"):
            if s.get(k):
                row[k] = True
        if isinstance(w := s.get("work_proof"), dict):
            row["work_proof"] = w.get("file", True) if w.get("sorry_free") else f"{w.get('file')} (sorry)"
        rows.append(row)
    out = {k: v for k, v in r.items() if k not in ("statements", "definitions", "prior_art")}
    out["statements"] = rows
    pa = r.get("prior_art") or {}
    short: dict = {}
    if pa.get("repos"):
        short["repos"] = [x.get("repo") for x in pa["repos"]]
    if isinstance(pa.get("palomar"), dict):
        short["palomar"] = len(pa["palomar"].get("entries") or [])
    if pa.get("upstream_prs"):
        short["upstream_prs"] = [x.get("number") for x in pa["upstream_prs"]]
    if isinstance(pa.get("papers"), dict):
        short["papers"] = {x["paper"]: x.get("files", 0) for x in pa["papers"].get("found") or []}
    if pa.get("errors"):
        short["errors"] = pa["errors"]
    if short:
        out["prior_art"] = short
    out["detail"] = SOURCE_DETAIL
    return out


MODULE_LIMIT = 300
MODULE_TYPE_LIMIT = 50
MODULE_DETAIL_TYPE_LIMIT = 100
# equation lemmas and `congr_simp` lemmas generated for a definition
GENERATED = re.compile(r"\.(?:congr_simp|eq_def|eq_\d+|sizeOf_spec)$")


def name_words(s: str) -> list[str]:
    return [w for w in re.split(r"[._\s]+", s.lower()) if w]


async def module_listing(module: str, words: str | None, detail: bool = False) -> dict:
    """`search(module=…)`: a module's or namespace's names (dogfood/log/2026-12-03-erdos50-singular.md
    friction 5: the API of `StieltjesFunction` and `LeftRightLim` was read with `grep` 12 times).
    With `name` (up to `MODULE_TYPE_LIMIT` matches) or `detail=True` (up to `MODULE_DETAIL_TYPE_LIMIT`),
    each entry also carries its `type` (and `value` for `def`/`abbrev`) so callers do not have to
    re-run `search(name=…)` for every declaration (Erdős 329 Work 2-1)."""
    r = await lean.request({"op": "module_decls", "module": module})
    if not r.get("ok") and "modules_like" in r:
        # a guessed path (`Mathlib.Order.LeftRightLim` for `Mathlib.Topology.Order.LeftRightLim`):
        # the modules named like its last component; one of them is listed directly
        like = (await lean.request({"op": "module_decls", "module": module.rsplit(".", 1)[-1]})) \
            if "." in module else r
        cands = [m for m in like.get("modules_like", []) if m.rsplit(".", 1)[-1] == module.rsplit(".", 1)[-1]]
        if len(cands) == 1:
            r = await lean.request({"op": "module_decls", "module": cands[0]})
            r["guessed"] = cands[0]
        else:
            r["modules_like"] = like.get("modules_like", [])
            return r
    if not r.get("ok"):
        return r
    want = name_words(words or "")
    cap = MODULE_DETAIL_TYPE_LIMIT if detail else MODULE_LIMIT
    total, shown, out = 0, 0, {}
    for m, names in r["modules"].items():
        keep = sorted(n for n in names if all(w in n.lower() for w in want) and not GENERATED.search(n))
        total += len(keep)
        if keep and shown < cap:
            out[m] = keep[:cap - shown]
            shown += len(out[m])
    target_name = r.get("guessed", module)
    with_types = False
    truncated_any = False
    want_types = shown > 0 and (detail or (bool(want) and shown <= MODULE_TYPE_LIMIT))
    if want_types:
        is_ns = r["kind"] == "namespace"
        full_names = [f"{target_name}.{n}" if is_ns else n for ns in out.values() for n in ns]
        brief = await lean.request({"op": "decl_brief", "names": full_names, "values": True})
        if isinstance(brief, dict) and brief.get("ok") and isinstance(brief.get("decls"), list):
            info = {b["name"]: b for b in brief["decls"]}
            typed_out = {}
            for m, ns in out.items():
                rows = []
                for n in ns:
                    fn = f"{target_name}.{n}" if is_ns else n
                    b = info.get(fn)
                    row = {"name": n}
                    if b and b.get("type"):
                        t = " ".join(b["type"].split())
                        if not detail and len(t) > 300:
                            t = t[:299].rstrip() + "…"
                            truncated_any = True
                        row["type"] = t
                    if b and b.get("value"):
                        v = " ".join(b["value"].split())
                        if not detail and len(v) > 300:
                            v = v[:299].rstrip() + "…"
                            truncated_any = True
                        row["value"] = v
                    rows.append(row)
                typed_out[m] = rows
            out = typed_out
            with_types = True
    res = {"ok": True, r["kind"]: target_name, "total": total, "modules": out}
    if "guessed" in r:
        res["note_module"] = f"no module {module}; listed {r['guessed']}"
    if total > shown:
        res["note"] = (f"first {shown} of {total}" + (" (with types)" if with_types else "")
                       + "; give `name` words to narrow")
    elif want and shown > MODULE_TYPE_LIMIT and not detail:
        res["note_types"] = (f"{total} matches (>{MODULE_TYPE_LIMIT}); narrow `name` to ≤{MODULE_TYPE_LIMIT} "
                             "or pass `detail=True` for types")
    elif not want and not detail and total > 0:
        res["hint"] = "pass `name` or `detail=True` for types"
    elif truncated_any:
        res["hint"] = "pass `detail=True` for full types/values"
    return res


async def search_inner(goal, source, query, opens, limit, mode, proved_only, name, offset=0, imports=None,
                       detail=False, category=None, unproven_only=False) -> dict:
    if name:
        if limit < 1:
            return {"ok": False, "error": "limit at least 1 for name search"}
        # A larger limit is cut to 20 instead of refused: `limit=30` cost a second call
        # (dogfood/log/2026-12-02-erdos50-schoenberg.md friction 1).
        # also the camelCase joins of the last words (`Measure finset_sum_apply` reaches
        # `Measure.finsetSum_apply`, dogfood/log/2026-12-03-erdos50-singular.md friction 3): a
        # candidate ending in a joined word comes first
        joins = camel_joins(name.strip().replace(" ", "."))
        names_req = {"op": "names", "queries": [name] + joins, "limit": min(limit, 20), "values": True}
        if detail:
            names_req["max_len"] = 1000
        r = await lean.request(names_req)
        if not r.get("ok"):
            return r
        first, rest = [], []
        tails = tuple(j.rsplit(".", 1)[-1] for j in joins)
        for res in r["results"][1:]:
            first += [c for c in res["candidates"] if c["name"].endswith(tails) and c not in first]
        rest = [c for c in r["results"][0]["candidates"] if c not in first]
        # the name table leaves deprecated names out: a query naming one exactly gets it with its
        # replacement first (`cliqueFree_iff` was looked up with grep, dogfood/log/2026-12-03-erdos59-efr.md
        # friction 26)
        # a name Mathlib renamed and then deleted gets the current name first, with
        # `renamed_from` (dogfood/log/2026-12-03-erdos61-erha89.md friction 8)
        moved = renames.lookup(name.strip().replace(" ", "."))
        new = [n for t in moved for n in t["new"]][:12]
        brief = await lean.request({"op": "decl_brief", "names": [name.strip()] + joins + new, "values": True})
        decls = {c.get("name"): c for c in brief.get("decls", [])}
        old = [{k: c[k] for k in ("name", "module", "type", "value", "deprecated") if k in c}
               for c in brief.get("decls", []) if c.get("deprecated")]
        for t in moved:
            for n in t["new"]:
                c = decls.get(n)
                if c and not c.get("deprecated") and all(o["name"] != n for o in old):
                    old.append(dict({k: c[k] for k in ("name", "module", "type", "value") if k in c},
                                    renamed_from=t["old"], since=t["since"]))
        names = {o["name"] for o in old}
        first = [c for c in first if c["name"] not in names]
        rest = [c for c in rest if c["name"] not in names]
        return {"ok": True, "results": (old + first + rest)[:min(limit, 20)]}
    if source:
        if not 1 <= limit <= 200:
            return {"ok": False, "error": "limit between 1 and 200 for source search"}
        if (source == "memo" or source.startswith("memo:")) and "memo" in source_roots:
            return await memo.listing(lean, source_roots["memo"], source, limit, proved_only, offset)
        return await source_search(source, limit, proved_only, None, True)
    if query:
        if os.environ.get("AQUIFER_NL_SEARCH") == "off":
            return {"ok": False, "error": "natural-language search disabled"}
        if not 1 <= limit <= 100:
            return {"ok": False, "error": "limit between 1 and 100"}
        try:
            options: dict = {}
            if imports:
                options["imports"] = imports
            if category is not None:
                options["category"] = category
                options["categories"] = categories
            if unproven_only:
                options["unproven_only"] = True
                options["external_proofs"] = external_proofs
            return {"ok": True, "results": await nl_index.search(lean, query, limit, proved_only, **options)}
        except (ValueError, sqlite3.Error) as exc:
            return {"ok": False, "error": str(exc)}
    if goal:
        if mode not in ("auto", "type", "lexical") or not 1 <= limit <= 100:
            return {"ok": False, "error": "use auto, type or lexical and a limit between 1 and 100"}
        if os.environ.get("AQUIFER_LEXICAL_SEARCH") == "off":
            if mode == "lexical":
                return {"ok": False, "error": "lexical search disabled"}
            mode = "type"
        result = {"ok": True, "candidates": []} if mode == "lexical" else await lean.request(
            {"op": "search", "goal": goal, "opens": opens or [], "limit": limit})
        typed = result.get("candidates", [])
        if result.get("ok") and mode != "type" and not any(c["proof_checked"] for c in typed):
            try:
                result["related"] = await lexical.search(lean, goal, limit if mode == "lexical" else min(limit, 3),
                                                         {c["name"] for c in typed})
            except (ValueError, sqlite3.Error) as exc:
                result["lexical_error"] = str(exc)
        return result
    return {"ok": False, "error": "give `goal`, `query`, `name`, `module` or `source`"}


@mcp.tool(structured_output=False)
async def get(id_or_name: str, fields: list[str] | None = None) -> dict:
    """A stored statement by ID ("v0:stmt:…") or Lean name: type, status, axioms, role, sources.
    Any other constant of the environment (Mathlib's included): its whole type, axioms, module,
    and the source text of a definition (how it is stated, e.g. the direction of an inequality).

    `fields` may contain "proof_body" to also return the declaration's source text (the proof)."""
    r = await lean.request({"op": "get", **ref(id_or_name)})
    if r.get("ok") and fields and "proof_body" in fields:
        r["proof_body"] = proof_body(r["corpus"], r["module"], r["name"])
    if r.get("error") == "not found" and not id_or_name.startswith("v0:stmt:"):
        # Not a stored statement, but a constant of the environment (a definition of a served
        # corpus, a Mathlib lemma): its type, module and source text. The definition of
        # `Erdos53.sumsAndProducts` was read with grep (dogfood/log/2026-12-03-erdos53-upper.md friction 4).
        # `decl_brief` gives the whole type (the name search cuts it at 300 characters, and the
        # right side of `regularityReduced_adj` was read with grep, dogfood/log/2026-12-03-erdos59-efr.md
        # friction 3) and the axioms of a theorem
        brief = await lean.request({"op": "decl_brief", "names": [id_or_name]})
        exact = [c for c in brief.get("decls", []) if c.get("name") == id_or_name]
        if exact:
            c = exact[0]
            r = {"ok": True, **{k: c[k] for k in ("name", "type", "module", "kind", "axioms", "trust", "status")
                                if k in c},
                 "stored": False, "note": "a constant of the environment, not a stored statement"}
            body = proof_body(None, c["module"], c["name"]) if c.get("module") else None
            # a definition's body is what is asked for; a long proof only with `fields`
            if body and (len(body) <= 2000 or (fields and "proof_body" in fields)):
                r["source"] = body
            elif body:
                r["source_chars"] = len(body)
        else:
            # not found: the constants whose names end the same way. `Erdos79.graphRamsey` (the
            # problem file opens `SimpleGraph`) is `SimpleGraph.graphRamsey`, found only by two
            # more `search(name=)` calls (dogfood/log/2026-12-11-erdos79-minimal.md friction 3)
            close = await close_names(id_or_name)
            if close:
                r["did_you_mean"] = close
    return finish(r)


async def close_names(name: str, limit: int = 5) -> list[dict]:
    """Constants with names close to `name`, those ending in its last component first."""
    last = name.rpartition(".")[2]
    queries = [name] + ([last] if last != name else [])
    found = await lean.request({"op": "names", "queries": queries, "limit": limit})
    out: list[dict] = []
    for res in found.get("results", []) if isinstance(found, dict) else []:
        for c in res["candidates"]:
            if all(c["name"] != o["name"] for o in out):
                out.append({k: c[k] for k in ("name", "type", "module") if c.get(k)})
    out.sort(key=lambda c: not (c["name"] == last or c["name"].endswith("." + last)))
    return out[:limit]


@mcp.tool(structured_output=False)
async def expand(id_or_name: str) -> dict:
    """The corpus-specific definitions a stored statement depends on, dependencies first, with
    their types and bodies. Mathlib and core constants are not expanded."""
    return await lean.request({"op": "expand", **ref(id_or_name)})


external_proofs: dict[str, list[dict]] = {}


def load_external_proofs(paths: list[str]) -> dict[str, list[dict]]:
    """formal-conjectures' `@[formal_proof using <kind> at "<link>"]` (ingest/fc/FormalProofs.lean)."""
    out: dict[str, list[dict]] = {}
    for p in paths:
        with open(p, encoding="utf-8") as f:
            for line in f:
                if line.startswith("{"):
                    t = json.loads(line)
                    out.setdefault(t["n"], []).append(
                        {k: t[k] for k in ("kind", "link", "conditions") if t.get(k)})
    return out


categories: dict[str, str] = {}


def load_categories(proof_paths: list[str]) -> dict[str, str]:
    """formal-conjectures' `@[category …]` ("research open", "research solved", "textbook", "test",
    "API"; ingest/fc/Categories.lean), from `fc-categories.ndjson` next to the formal_proof file,
    so that no new server argument (and reconnect) is needed. Choosing a problem (dogfood/README.md
    rule 2) read the served sources with a shell for it (dogfood/log/2026-12-03-erdos59-efr.md
    friction 1)."""
    out: dict[str, str] = {}
    for p in proof_paths:
        c = os.path.join(os.path.dirname(os.path.abspath(p)), "fc-categories.ndjson")
        if os.path.exists(c):
            with open(c, encoding="utf-8") as f:
                for line in f:
                    if line.startswith("{"):
                        t = json.loads(line)
                        out[t["n"]] = t["category"]
    return out


def mark_external(obj):
    """Add `external_proof` to every result naming a statement with a proof linked elsewhere: its
    status here stays `unproven` (the proof is not in this environment and not checked), but it
    is not an open problem (Erdős 16 `variant.erdos` had one and showed only `unproven`). Add
    formal-conjectures' `category` too."""
    if isinstance(obj, dict):
        for v in obj.values():
            mark_external(v)
        name = obj.get("name") if isinstance(obj.get("name"), str) else None
        links = external_proofs.get(name) if name else None
        if links:
            obj["external_proof"] = links
        if name in categories and "category" not in obj:
            obj["category"] = categories[name]
    elif isinstance(obj, list):
        for v in obj:
            mark_external(v)
    return obj


class Provenance:
    """Where each memo result came from (dogfood/memo_sync.py writes memo-provenance.ndjson: the
    commit that added the declaration, its date and model, and the Lean/Mathlib versions). Read
    again when the file changes, so a memo sync needs no reconnect. Search results had no
    provenance, against AGENTS.md invariant 6 (dogfood friction, 2026-12-02)."""

    def __init__(self) -> None:
        self.paths: list[str] = []
        self.stamp: tuple = ()
        self.data: dict[str, dict] = {}

    def get(self) -> dict[str, dict]:
        stamp = tuple(os.stat(p).st_mtime_ns if os.path.exists(p) else 0 for p in self.paths)
        if stamp != self.stamp:
            self.stamp, self.data = stamp, {}
            for p in self.paths:
                if os.path.exists(p):
                    with open(p, encoding="utf-8") as f:
                        for line in f:
                            if line.startswith("{"):
                                t = json.loads(line)
                                self.data[t.pop("n")] = t
        return self.data


provenance = Provenance()


def mark_provenance(obj, data=None, sets=None):
    """Add `provenance` to every result naming a declaration with a recorded origin: an index into
    the response's `provenance_sets`, since the entries of one memo commit share it (a memo listing
    repeated the same origin on every row, about 60% of the response; 2026-12-02)."""
    top = sets is None
    data = provenance.get() if data is None else data
    sets = [] if top else sets
    if isinstance(obj, dict):
        for v in obj.values():
            mark_provenance(v, data, sets)
        prov = data.get(obj.get("name")) if isinstance(obj.get("name"), str) else None
        if prov and "provenance" not in obj:
            if prov not in sets:
                sets.append(prov)
            obj["provenance"] = sets.index(prov)
    elif isinstance(obj, list):
        for v in obj:
            mark_provenance(v, data, sets)
    if top and sets and isinstance(obj, dict):
        obj["provenance_sets"] = sets
    return obj


def compact_json(result):
    """Tool results as compact JSON text. FastMCP indents by two spaces, which made `search` and
    `check` the largest part of a long proving session's context (docs/retro/2026-12-02.md)."""
    if isinstance(result, dict):
        return [TextContent(type="text", text=json.dumps(result, ensure_ascii=False, separators=(",", ":"),
                                                         default=str))]
    return _fastmcp_convert(result)


# the original, also when this module is loaded again by `hot` (the patched one would call itself)
_fastmcp_convert = getattr(func_metadata, "_aquifer_original", func_metadata._convert_to_content)
func_metadata._aquifer_original = _fastmcp_convert
func_metadata._convert_to_content = compact_json

# Nested fields left out when they say nothing: null, and these values. Other empty lists stay
# (`axioms: []` and `new_goals: []` carry information).
NOISE = {"about_is_ai_summary": False, "sources": []}


def prune(x, top=True):
    if isinstance(x, dict):
        return {k: prune(v, False) for k, v in x.items()
                if top or not (v is None or (k in NOISE and v == NOISE[k])
                               or (k == "module" and x.get("import") == v))}
    if isinstance(x, list):
        return [prune(v, False) for v in x]
    return x


def limit_source(r: dict, source: str, limit: int, proved_only: bool) -> dict:
    """Keep the first `limit` statements of a source search: those whose first source is `source`
    (the problem's own file) before those that only cite it, in the server's order otherwise.
    `total` says how many there were. The limit used to be ignored, so `erdos:30` returned 44
    statements (dogfood friction, 2026-12-02)."""
    if not r.get("ok") or "statements" not in r:
        return r
    rows = [s for s in r["statements"] if not proved_only or s.get("status") == "proved"]
    rows.sort(key=lambda s: (s.get("sources") or [None])[0] != source)
    if source.startswith("erdos:") and rows and (rows[0].get("sources") or [None])[0] == source:
        first = rows[0]
        root = source_roots.get(first.get("corpus"))
        path = module_path(root, first["module"]) if root and first.get("module") else None
        if path and os.path.isfile(path):
            with open(path, encoding="utf-8") as f:
                source_context.order_own_file(rows, first["module"], f.read(), source)
    r["total"] = len(rows)
    r["statements"], sets = compact_source_rows(rows[:limit], source)
    if sets:
        r["axiom_sets"] = sets
    return r


def add_source_context(r: dict) -> None:
    """The docstring and the statement as written for the rows of the problem's own file (the
    first row's module), and the file's definitions they use (`source_context`)."""
    rows = r.get("statements") if r.get("ok") else None
    if not rows or not rows[0].get("module"):
        return
    first = rows[0]
    root = source_roots.get(first.get("corpus"))
    path = module_path(root, first["module"]) if root else None
    if not path or not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as f:
        defs = source_context.annotate(rows, {first["module"]: f.read()})
    if defs:
        r["definitions"] = defs


def compact_source_rows(rows: list[dict], source: str) -> tuple[list[dict], list[list[str]]]:
    """Shorten a source listing without dropping information (retro 2026-12-02-3, Try 2: 20 rows
    took about 6 thousand characters). `sources` lists only the sources other than the one asked
    for (`other_sources`), and each row's `axioms` is an index into the response's `axiom_sets`,
    since most rows repeat one of two lists. Every row still carries its axioms (invariant 4)."""
    sets: list[list[str]] = []
    out = []
    for s in rows:
        s = dict(s)
        others = [x for x in s.pop("sources", None) or [] if x != source]
        if others:
            s["other_sources"] = others
        ax = s.get("axioms")
        if isinstance(ax, list):
            if ax not in sets:
                sets.append(ax)
            s["axioms"] = sets.index(ax)
        out.append(s)
    return out, sets


def finish(r):
    """Mark linked external proofs, and say what the client should know about the server's code
    (`hot.notes`): a changed `aquifer_mcp/*.py` is loaded before the call without a reconnect
    (`hot`), but a failed reload or changed tool descriptions are reported. Rebuilding
    `aquifer-serve` needs no reconnect either: the Lean process restarts by itself."""
    mark_external(r)
    mark_work(r)
    mark_provenance(r)
    r = prune(r)
    if isinstance(r, dict):
        r.update(hot.notes())
    return r


UNKNOWN_NAME = re.compile(r"Unknown (?:identifier|constant) `([^`]+)`|does not contain `([^`]+)`")


# fields written after a lemma name (`h.mp`, `le_antisymm_iff.1`)
FIELD = re.compile(r"mp|mpr|1|2|symm|trans|le|ge|elim|resolve_left|resolve_right|not|ne|lt|out|some|choose|choose_spec")


# a constant applied to the wrong number or kind of arguments: the head of the application
MISAPPLIED = re.compile(r"^Function expected at\n\s+@?([^\s()]+)|in the application\n\s+@?([^\s()]+)")
# Mathlib renames the general version of a lemma and keeps the old name for a special case
# (`Finset.prod_le_one` takes one argument, `Finset.prod_le_one₀` two)
VARIANT_SUFFIXES = ("₀", "'")


def camel_joins(name: str) -> list[str]:
    """Names with two adjacent snake_case words of the last component joined in camelCase:
    Mathlib renames `finset_sum` to `finsetSum` (`tendsto_finset_sum` -> `tendsto_finsetSum`,
    dogfood/log/2026-12-03-erdos50-singular.md friction 3), and the fuzzy name search does not
    reach the new name from the old one."""
    prefix, _, last = name.rpartition(".")
    parts = last.split("_")
    out = []
    for i in range(len(parts) - 1):
        a, b = parts[i], parts[i + 1]
        if not a or not b or not b[0].isalpha():
            continue
        joined = parts[:i] + [a + b[0].upper() + b[1:]] + parts[i + 2:]
        out.append((a, (prefix + "." if prefix else "") + "_".join(joined)))
    # `not_mem` -> `notMem` is Mathlib's most common rename; it was cut off by the limit when it
    # came late in the name (`card_insert_of_not_mem`, dogfood/log/2026-12-03-erdos59-efr.md
    # friction 14)
    out.sort(key=lambda p: p[0] != "not")
    return [n for _, n in out][:3]


async def suggest_names(r: dict, file: str | None = None, own: list[str] | None = None) -> None:
    """Attach `did_you_mean` (constants with close names, and their types) to each error about an
    unknown identifier: guessed Mathlib names were the most frequent friction (ADR 0018 addendum 4).
    An error applying a constant (`Function expected`, `Application type mismatch`) carries its
    variants `c₀` and `c'` when they exist: the name was right but Mathlib moved the version with
    these arguments (dogfood/log/2026-12-02-erdos50-schoenberg.md friction 2).
    A name Mathlib renamed and then deleted (`renames`) gets the current name first, with
    `renamed_from` (dogfood/log/2026-12-03-erdos61-erha89.md friction 5, 8, 10).
    The file's own declarations `own` ending in the same component come first (`hF.foo` looked
    for `SimpleGraph.IsAcyclic.foo`, the file had `Erdos79Minimal.IsAcyclic.foo`), and a candidate
    of a module the file does not import carries `import` (Erdős 79 friction 4)."""
    wanted: dict[str, list[dict]] = {}
    variants: dict[str, list[str]] = {}
    renamed: dict[str, list[str]] = {}
    moved: dict[str, list[dict]] = {}
    # `Walk.mem_support_append_iff.mp` is read as one constant when the lemma takes explicit
    # arguments (Erdős 65 friction 28): the lemma without the field is the answer
    fields: dict[str, str] = {}
    for m in r.get("messages", []):
        if m.get("severity") != "error":
            continue
        if name := m.pop("earlier_local", None):
            m["note_local_scope"] = f"`{name}` was bound earlier in this declaration. Check where it went out of scope."
            continue
        if re.search(r"(?:#|\bimage\b[^\n]*\b)do\s+let\s+\S+\s+←", m.get("text", "")):
            m["note_monadic_bind"] = ("Lean displays this term as a monadic bind. If a collection operation "
                                      "was intended, qualify its name and check the receiver's type.")
        match = UNKNOWN_NAME.search(m.get("text", ""))
        if match:
            name = (match.group(1) or match.group(2)).strip("«»")
            wanted.setdefault(name, [])
            renamed.setdefault(name, camel_joins(name))
            moved.setdefault(name, renames.lookup(name))
            head, _, field = name.rpartition(".")
            if head and "." in head and FIELD.fullmatch(field):
                fields[name] = head
        elif (match := MISAPPLIED.search(m.get("text", ""))) and "." in (head := match.group(1) or match.group(2)):
            variants[head] = [head + s for s in VARIANT_SUFFIXES]
    queries = (list(wanted)[:5] + [v for vs in list(variants.values())[:3] for v in vs]
               + [v for vs in list(renamed.values())[:2] for v in vs]
               + [n for ts in list(moved.values())[:3] for t in ts for n in t["new"]][:12]
               + list(dict.fromkeys(fields.values()))[:3])
    if not queries:
        return
    req = {"op": "names", "queries": queries, "limit": 5}
    if file is not None:
        req["file"] = file
    found = await lean.request(req)
    exact: dict[str, dict] = {}
    for res in found.get("results", []) if isinstance(found, dict) else []:
        cands = [dict({k: c[k] for k in ("name", "type")},
                      **({"import": c["module"]} if c.get("outside_imports") and c.get("module") else {}))
                 for c in res["candidates"]]
        if res["query"] in wanted:
            wanted[res["query"]] = cands
        exact.update({c["name"]: c for c in cands if c["name"] == res["query"]})
        if res["query"] in fields.values():  # under `open`, the query is a suffix of the name
            hit = next((c for c in cands if c["name"] == res["query"]
                        or c["name"].endswith("." + res["query"])), None)
            if hit:
                exact[res["query"]] = hit
    for name, vs in renamed.items():
        first = [exact[v] for v in vs if v in exact]
        if first:
            wanted[name] = first + [c for c in wanted.get(name, []) if c not in first]
    for name, head in fields.items():
        if head in exact:
            field = name.rpartition(".")[2]
            note = (f"`{head}` exists; `.{field}` on it is read as part of the name when it takes explicit "
                    f"arguments: write `({head} _ _).{field}` with its explicit arguments")
            wanted[name] = [dict(exact[head], note=note)] + [c for c in wanted.get(name, [])
                                                            if c["name"] != exact[head]["name"]]
    for name, ts in moved.items():
        first = []
        for t in ts:
            for n in t["new"]:
                if n in exact and all(c["name"] != n for c in first):
                    first.append(dict(exact[n], renamed_from=t["old"], since=t["since"]))
        if first:
            names = {c["name"] for c in first}
            wanted[name] = first + [c for c in wanted.get(name, []) if c["name"] not in names]
    for name in wanted:
        mine = own_like(name, own or [])
        if mine:
            names = {c["name"] for c in mine}
            wanted[name] = mine + [c for c in wanted[name] if c["name"] not in names]
    for m in r.get("messages", []):
        if m.get("severity") != "error" or "note_local_scope" in m:
            continue
        match = UNKNOWN_NAME.search(m.get("text", ""))
        if match:
            if wanted.get((match.group(1) or match.group(2)).strip("«»")):
                m["did_you_mean"] = wanted[(match.group(1) or match.group(2)).strip("«»")]
                if any("import" in c for c in m["did_you_mean"]):
                    m["note_import"] = ("a candidate with `import` is in a module the file does not "
                                        "import: add that import to use it")
        elif (match := MISAPPLIED.search(m.get("text", ""))):
            found_variants = [exact[v] for v in variants.get(match.group(1) or match.group(2), []) if v in exact]
            if found_variants:
                m["did_you_mean"] = found_variants


NOT_FUNCTION = re.compile(r"^Function expected at\n\s+(.+?)\nbut this term has type\n\s+@?([^\s()]+)", re.S)


async def explain_not_function(r: dict) -> None:
    """A term applied as a function whose type is a structure or class (`G.loopless v`, where
    `loopless : Std.Irrefl G.Adj` after a Mathlib change): the API of that type, whose fields are
    what to apply (`Std.Irrefl.irrefl`; dogfood/log/2026-12-11-erdos79-minimal.md friction 4)."""
    for m in r.get("messages", []):
        if m.get("severity") != "error" or m.get("did_you_mean"):
            continue
        mm = NOT_FUNCTION.match(m.get("text", ""))
        if not mm or "." not in mm.group(2) and not mm.group(2)[:1].isupper():
            continue
        head = mm.group(2)
        listed = await lean.request({"op": "module_decls", "module": head})
        members = [] if not isinstance(listed, dict) or listed.get("kind") != "namespace" else \
            [head + "." + n for ns in listed["modules"].values() for n in ns]
        members = [n for n in members if not re.search(r"\.(?:mk|rec|casesOn|recOn|noConfusion\w*|ext_iff|"
                                                       r"mk\.inj\w*|ctorIdx|\w*_def)$", n)][:8]
        if not members:
            continue
        brief = await lean.request({"op": "decl_brief", "names": members})
        types = {c["name"]: c.get("type", "") for c in brief.get("decls", [])} if isinstance(brief, dict) else {}
        m["api"] = [{"name": n, "type": types.get(n, "")[:200]} for n in members]
        m["note_not_function"] = (f"`{mm.group(1).strip()}` is a proof or value of the structure `{head}`, not a "
                                  "function: apply one of its fields or lemmas in `api` "
                                  f"(e.g. `{members[0]} …`, or `h.{members[0].rpartition('.')[2]} …`)")


PROJ_ON_FUNCTION = re.compile(r"Projections cannot be used on functions, and\s+(.+?)\s+has function type\s+`?(.+?)`?\s*$",
                              re.S)
BINDER_OPEN = {"(": ")", "{": "}", "[": "]", "⦃": "⦄", "⟨": "⟩"}


def split_top(text: str, sep: str) -> list[str]:
    """`text` split at `sep` outside brackets."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        ch = text[i]
        if ch in "({[⦃⟨":
            depth += 1
        elif ch in ")}]⦄⟩":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            start = i + len(sep)
            i = start
            continue
        i += 1
    parts.append(text[start:])
    return [p.strip() for p in parts]


def explicit_args(ty: str) -> tuple[list[str], str]:
    """The explicit binders of a printed `∀ … , body` (and hypotheses `A → …`) and its conclusion."""
    args: list[str] = []
    ty = " ".join(ty.split())
    while True:
        if ty.startswith("∀"):
            head, *rest = split_top(ty[1:], ",")
            if not rest:
                break
            ty = ", ".join(rest).strip()
            depth, word = 0, ""
            for ch in head + " ":
                if ch in BINDER_OPEN and depth == 0:
                    group_start, depth = ch, 1
                    word = ch
                elif depth:
                    word += ch
                    depth += ch in BINDER_OPEN
                    depth -= ch in BINDER_OPEN.values()
                    if depth == 0:
                        if group_start == "(":
                            names, _, typ = word[1:-1].partition(":")
                            args += [f"({n} :{typ})" for n in names.split()]
                        word = ""
                elif ch == " ":
                    if word:
                        args.append(word)
                    word = ""
                else:
                    word += ch
            continue
        if len(split_top(ty, "↔")) > 1:
            break
        arrows = split_top(ty, "→")
        if len(arrows) < 2:
            break
        args += [f"(_ : {a})" for a in arrows[:-1]]
        ty = arrows[-1]
        if ty.startswith("(") and ty.endswith(")") and len(split_top(ty[1:-1], "↔")) > 1:
            ty = ty[1:-1]
    return args, ty


def explain_projection_on_function(r: dict, source: str) -> None:
    """`isPrimePow_nat_iff.1 h` where the lemma takes `(n : ℕ)` explicitly, or `Int.cast_nonneg.2 h`
    where the lemma is an implication: "Projections cannot be used on functions" with no hint
    (dogfood/log/2026-12-16-erdos89-grid.md, Work 2a friction 2, Work 2b friction 1)."""
    lines = source.split("\n")
    for m in r.get("messages") or []:
        if m.get("severity") != "error":
            continue
        mm = PROJ_ON_FUNCTION.search(m.get("text", ""))
        if not mm:
            continue
        name, ty = mm.group(1).strip(), mm.group(2).strip()
        line = lines[m["line"] - 1] if isinstance(m.get("line"), int) and 0 < m["line"] <= len(lines) else ""
        fm = re.search(re.escape(name) + r"\.(1|2|mp|mpr)\b", line)
        field = fm.group(1) if fm else "1"
        args, concl = explicit_args(ty)
        holes = " ".join("_" for _ in args)
        shown = " ".join(f"`{a}`" for a in args)
        if len(split_top(concl, "↔")) > 1:
            if not args:
                continue
            m["explicit_args"] = args
            m["note_projection"] = (f"`{name}` takes the explicit arguments {shown} before its `↔`, "
                                    f"so `.{field}` is read on a function: give them, e.g. "
                                    f"`({name} {holes}).{field}`")
        elif args:
            m["explicit_args"] = args
            m["note_projection"] = (f"`{name}` is an implication or a function, not an `↔`: `.{field}` does not apply. "
                                    f"Apply it to its arguments {shown} directly (`{name} {holes}`); "
                                    "for the converse, look for the `_iff` lemma")


def drop_self_fixes(r: dict) -> None:
    """`library_fixes` found by searching the environment after the file may use the file's own
    declarations that are not proved (the declaration being proved itself, with its error turned
    into `sorry`): drop those."""
    bad = {d["name"] for d in r.get("decls", []) if isinstance(d, dict) and d.get("trust") not in ("L1", "L2")}
    if not bad:
        return
    for m in r.get("messages", []):
        fixes = m.get("library_fixes")
        if not fixes:
            continue
        kept = [f for f in fixes if not any(re.search(r"(?<![\w.])(?:_root_\.)?" + re.escape(n) + r"(?![\w'])",
                                                      f.get("by", "")) for n in bad)]
        if kept:
            m["library_fixes"] = kept
        else:
            m.pop("library_fixes")


def own_like(name: str, own: list[str]) -> list[dict]:
    """The file's own declarations whose name ends like `name` (at least its last component),
    longest common ending first. For a name looked up by dot notation the note says how to
    declare it."""
    parts = name.split(".")
    scored = []
    for d in own:
        if d == name:
            continue
        ps = d.split(".")
        k = 0
        while k < min(len(ps), len(parts)) and ps[-1 - k] == parts[-1 - k]:
            k += 1
        if k:
            scored.append((-k, d))
    out = []
    for _, d in sorted(scored)[:2]:
        c = {"name": d, "in_this_file": True}
        if len(parts) > 1:
            c["note"] = (f"declared in this file as `{d}`, but `{name}` was looked up: call it by its full "
                         f"name (`{d} h …`), or, for dot notation `h.{parts[-1]}`, declare it in the namespace "
                         f"of the head constant of `h`'s type (`theorem _root_.<Head>.{parts[-1]}`; Lean "
                         f"also tries the heads it unfolds to, and names the last one tried)")
        out.append(c)
    return out


def compact_decls(r: dict, partial_check: bool = False) -> None:
    """Keep only the declarations that need attention: a file of 40 clean declarations otherwise
    returns ~300 lines of axioms that bury the one error (dogfood/log/2026-12-02-erdos168-limit.md)."""
    decls = r.get("decls")
    if not isinstance(decls, list):
        return
    counts: dict[str, int] = {}
    for d in decls:
        trust = d.get("trust", "?")
        axioms = set(d.get("axioms") or [])
        if partial_check and "sorryAx" in axioms and axioms <= {"sorryAx", "propext", "Classical.choice", "Quot.sound"}:
            trust = "sorry"
        counts[trust] = counts.get(trust, 0) + 1
    r["decls"] = [d for d in decls if d.get("trust") != "L1" and "sorryAx" not in (d.get("axioms") or [])]
    sorry = [d for d in decls if "sorryAx" in (d.get("axioms") or []) and "name" in d]
    if sorry:
        # A skeleton of ten `sorry` lemmas repeated the same axiom list ten times (~3 thousand
        # characters, dogfood/log/2026-12-02-erdos43-parts-ii.md friction 3); their lines are in
        # the "declaration uses `sorry`" warnings.
        # Declarations that only use a `sorry` lemma have no warning of their own at their line:
        # they go to `sorry_dependents` (23 names mixed 18 to fill with 5 that only use them,
        # dogfood/log/2026-12-03-erdos50-singular.md friction 2).
        warned = {m.get("line") for m in r.get("messages") or [] if m.get("severity") == "warning"
                  and m.get("text", "").strip() == "declaration uses `sorry`"}
        own = [d["name"] for d in sorry if "line" not in d or d["line"] in warned]
        r["sorry_decls"] = own
        if len(own) < len(sorry):
            r["sorry_dependents"] = [d["name"] for d in sorry if d["name"] not in own]
    r["decl_counts"] = counts


SOURCE_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                         r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s:({\[]+)", re.M)


def not_elaborated(r: dict, source: str) -> None:
    """Declarations written in the file that are missing from `decls`: a syntax error drops the
    declaration it is in, and the counts looked the same as before the lemma was added
    (dogfood/log/2026-12-03-erdos53-upper.md friction 8)."""
    decls = r.get("decls")
    if r.get("passed") or not isinstance(decls, list):
        return
    have = [d.get("name", "") for d in decls]
    missing = []
    for m in SOURCE_DECL.finditer(source):
        name = m.group(1)
        if not any(h == name or h.endswith("." + name) or h.endswith("." + name.split(".")[-1]) for h in have):
            missing.append({"name": name, "line": source.count("\n", 0, m.start()) + 1})
    if missing:
        r["not_elaborated"] = missing


def redeclares_served(r: dict) -> bool:
    """Three or more errors redeclare constants of modules outside the file's imports: the file is
    a served module itself. One clash is an unlucky name, reported with `outside_imports`."""
    return sum(1 for m in r.get("messages") or [] if m.get("severity") == "error"
               and "already been declared" in m.get("text", "") and m.get("outside_imports")) >= 3


# "… is preferred over `∃ᵉ`" comes from statements restated verbatim from formal-conjectures
# (dogfood/log/2026-12-02-erdos44-empty-start.md).
STYLE_WARNING = re.compile(r"This linter can be disabled|has been deprecated|syntax is preferred over")


MISMATCH = re.compile(r"has type\n(.*?)\nbut is expected to have type\n(.*)", re.S)
REWRITE_MISS = re.compile(r"Did not find an occurrence of the pattern\n(.*?)\nin the target expression\n(.*?)(?:\n\n|$)", re.S)
HIDDEN_ARGS = ("they differ only in implicit or instance arguments (often `Decidable…`/`Fintype` "
               "instances from `classical`, `open Classical` or another lemma): close it with "
               "`convert … using n`, or let the lemma take the instance as an argument (`[DecidableRel …]`) "
               "so that it unifies with either")


def term_diff(a: str, b: str) -> tuple[str, str]:
    """The parts of two printed terms between their longest common prefix and suffix, widened to
    whole tokens."""
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    j = 0
    while j < min(len(a), len(b)) - i and a[-1 - j] == b[-1 - j]:
        j += 1
    while i > 0 and a[i - 1] not in " (":
        i -= 1
    while j > 0 and a[len(a) - j] not in " )":
        j -= 1
    return a[i:len(a) - j].strip(), b[i:len(b) - j].strip()


def explain_hidden_args(m: dict) -> None:
    """A type mismatch or failed `rw` whose two sides print alike, differing only in instances:
    `exact`, `rw` and `simpa` failed on `DecidableRel` and `Fintype edgeSet` instances and the
    proof went round with `convert` (dogfood/log/2026-12-03-erdos59-efr.md friction 5, 8, 16).
    Lean prints the differing application with `@` for a mismatch, and nothing for `rw`; when it
    shows only other names for bound variables, the difference is hidden too (bnss23 friction 4, 8).
    A `rw` pattern is noted only where it occurs as a subterm of the printed target (bnss23
    friction 3, 12: `c * #B` in `2 * c * #B`, `l` in `lam`)."""
    text = m.get("text", "")
    mm = MISMATCH.search(text)
    if mm:
        # the expected type ends at the first blank line: a motive error goes on with an
        # explanation, which went into `differs` (bnss23 friction 8)
        a, b = (" ".join(x.split("\n\n")[0].split()) for x in mm.groups())
        if terms.same_up_to_binders(a, b):
            m["note_hidden_args"] = "the types are the same up to the names of bound variables: " + HIDDEN_ARGS
            return
        if a != b and len(a) + len(b) > 60:
            da, db = term_diff(a, b)
            if da or db:
                m["differs"] = [da[:200], db[:200]]
        if "@" in a and "@" in b:
            m["note_hidden_args"] = "the types print alike up to the `@` parts: " + HIDDEN_ARGS
        return
    rw = REWRITE_MISS.search(text)
    if rw:
        pat = " ".join(rw.group(1).split())
        target = " ".join(rw.group(2).split("\n\n")[0].split())
        found, sub = terms.subterm_occurrences(pat, target)
        if sub:
            m["note_hidden_args"] = "the pattern occurs in the target as printed: " + HIDDEN_ARGS + \
                "; `set_option pp.explicit true in` before the declaration shows them"
        elif (holes := terms.hole_matches(pat, target)):
            # `?f` printed where the target has `f`: a hidden instance (82 friction 8)
            m["note_hidden_args"] = (
                "the pattern matches `" + holes[0][:120] + "` in the target as printed, its `?…` "
                "standing for the arguments there: " + HIDDEN_ARGS
                + "; `set_option pp.explicit true in` before the declaration shows them")
        elif (ho := terms.higher_order_holes(pat)):
            # `rw [L _]` with `L : ∀ h, … h (x i) …`: the function is not found by matching (82 friction 4)
            m["note_higher_order"] = (
                "the pattern applies " + ", ".join(f"`{h}`" for h in ho[:3]) + " to arguments: an argument "
                "of the lemma that is a function was left to `rw` (`_` or implicit), and `rw` does not "
                "guess functions. Pass it explicitly, e.g. `L (fun x => g x * 2)`, or rewrite the "
                "target into the lemma's shape first")
        elif "?" in pat and (heads := terms.same_head(pat, target)):
            # an implicit argument fixed from an explicit one (`fun C hC => (mem_filter.1 hC).2`
            # made `s` a filter), not from the target (AK friction 7)
            m["same_head_in_target"] = heads
            m["note_implicit_inferred"] = (
                "the pattern's implicit arguments were fixed by the explicit arguments you gave "
                "(a `fun x hx => …` fixes a set from how `hx` is used), not by the target, which has "
                "`same_head_in_target`; pass the argument by name, e.g. `(s := …)`")
        elif found:
            m["note_not_subterm"] = (
                "the pattern's text occurs in the target but not as a subterm: operators of the same "
                "precedence group to the left (`a * b * c` is `(a * b) * c`; `^`, `∧`, `∨`, `→` to the "
                "right). Reassociate first (`mul_assoc`, `add_assoc`) or rewrite a subterm")


MISMATCH_TERM = re.compile(r"(?:mismatch|mismatch:)[^\n]*\n\s*(.*?)\nhas type", re.S)
HEARTBEATS_DEFEQ = re.compile(r"timeout at `(?:isDefEq|whnf)`|isDefEq|whnf")


def explain_subst(m: dict, file: str | None = None) -> None:
    """`h ▸ e` rewrites with a motive Lean computes from the whole expected type, so an equation
    whose side also occurs inside other types (`K` in the type of `overFin …`) changes those too,
    and the mismatch then prints like one of hidden instances: `note_hidden_args` sent the proof
    after instances (dogfood/log/2026-12-11-erdos79-minimal.md friction 5, Work 6)."""
    text = m.get("text", "")
    if m.get("severity") != "error" or not re.search(r"mismatch|motive", text):
        return
    # Lean reports the mismatch on the term after `▸`, so the `▸` is on the error's line
    line = ""
    if file and isinstance(m.get("line"), int):
        lines = file.split("\n")
        line = lines[m["line"] - 1] if 0 < m["line"] <= len(lines) else ""
    if "▸" not in text and "▸" not in line:
        return
    m["note_subst"] = ("`h ▸ e` rewrites every occurrence of a side of `h` that the motive finds, also inside "
                       "the types of other terms, so the result can differ from the expected type in places "
                       "you did not mean (this is not an instance problem). Chain the equation instead "
                       "(`lt_of_lt_of_eq e h`, `e.trans h`, `h ▸ e` → `by rw [h] at e; exact e`, or "
                       "`Eq.mpr (congrArg … h) e`)")


MONADIC_COERCION = re.compile(r"\bdo\s+let\s+\S+\s+←[^\n]*\n?\s*pure\s+↑")


# a message after a `gcongr` that the goals it left would explain: a bullet with nothing left to
# prove, a tactic that failed on a different goal, a branch reported unused
GCONGR_FOLLOWUP = re.compile(r"(?i)no goals|failed|mismatch|never executed|unused|unsolved goals")


def note_gcongr(m: dict) -> None:
    text = m.get("text", "")
    if (g := m.pop("after_gcongr", None)) and GCONGR_FOLLOWUP.search(text):
        # `gcongr` closed side goals itself and the bullets written for them failed as "No goals" or
        # were reported unused (dogfood/log/2026-12-11-erdos82-upper.md friction 14, 16)
        m["after_gcongr"] = g
        left = g.get("goals_left") or []
        m["note_gcongr"] = (f"`gcongr` at line {g.get('line')} left {len(left)} goal(s)"
                            + (": " + "; ".join(f"`{x}`" for x in left[:4]) if left else "")
                            + ". It closes side goals itself (its discharger `positivity` and the "
                            "hypotheses), so write one tactic per goal left, in this order")


def explain_small(m: dict, file: str | None = None) -> None:
    """Short notes for errors whose fix is one idiom (dogfood/log/2026-12-11-erdos79-minimal.md):
    a missing `Decidable…` instance (friction 7), a lambda given for `s ⊆ t` (friction 5, Work 5),
    a heartbeat timeout while unifying (friction 5, Work 3), `simp` that made no progress, with the
    hypotheses it was asked to rewrite (friction 8)."""
    if m.get("severity") != "error":
        return
    text = m.get("text", "")
    if text.startswith("failed to synthesize") and re.search(r"\bDecidable(?:Pred|Rel|Eq)?\b", text):
        m["note_decidable"] = ("no `Decidable` instance for this proposition: in a tactic proof start with "
                               "`classical`; in a statement or definition put `open scoped Classical in` "
                               "before the declaration (or take the instance as an argument "
                               "`[DecidablePred p]`, so that lemmas stated with either unify)")
    mm = MISMATCH.search(text)
    term = MISMATCH_TERM.search(text)
    if mm and term and term.group(1).lstrip().startswith("fun ") and \
            re.search(r"⊆|⊂", mm.group(2).split("\n\n")[0]):
        m["note_subset_binder"] = ("`s ⊆ t` unfolds to `∀ ⦃a⦄, a ∈ s → a ∈ t`: a `fun` is checked against it "
                                   "without unfolding `a ∈ {x | P x}`, so extra binders (`fun a ha C => …`) or "
                                   "a body of the unfolded type fail. Use `by intro a ha; …` (`intro` unfolds "
                                   "the membership), or `fun a ha => show P a from …`")
    if "maxHeartbeats" in text and HEARTBEATS_DEFEQ.search(text + " " + json.dumps(m.get("heartbeat_profile", ""))):
        untyped = untyped_projected_binders(m, file)
        if untyped:
            m["note_timeout_untyped"] = (
                "binders without a type whose projections are taken (" + ", ".join(untyped) + "): Lean has to "
                "find their type by unification while elaborating `.1`/`.field`, which can run out of time. "
                "Write the type (`∑ p : α × β, …`, `fun p : α × β => …`)")
            return
        m["note_timeout_defeq"] = ("the time went into unifying terms (`isDefEq`/`whnf`): when the lemma's "
                                   "statement matches the goal as printed, the cause is often instances that "
                                   "differ (a `Decidable…`/`Fintype` from `classical` against the lemma's), "
                                   "which Lean unfolds to compare. Try `convert h using n`, or state the lemma "
                                   "with the instance as an argument")
    if "is not an inductive datatype" in text and "Quot.lift" in text and MONADIC_COERCION.search(text):
        # `U.filter (fun v => (v : ℕ) < k)` with `U : Finset (Fin n)`: the binder's type became `ℕ`
        # and `U` was coerced through the monad, so the membership is in `do let a ← U; pure ↑a`
        # (dogfood/log/2026-12-11-erdos82-upper.md friction 11)
        m["note_quot"] = ("the set here is `do let a ← s; pure ↑a`: a coercion (`(v : ℕ)` in a `filter`/`sum` "
                          "lambda) made the binder's type the target type and Lean coerced the `Finset` itself "
                          "through the monad, so its membership unfolds to the quotient. Write the binder's type "
                          "(`fun v : Fin n => (v : ℕ) < k`); other errors nearby usually have the same cause")
    elif "is not an inductive datatype" in text and "Quot.lift" in text:
        # `simp only [mem_filter, cov] at h` unfolded `cov` inside the filter's predicate first and
        # `rcases h` then saw the quotient under `Finset` (dogfood/log/2026-12-11-erdos81-split.md, Work 3)
        m["note_quot"] = ("the hypothesis was unfolded down to the quotient that implements `Finset`/`Multiset` "
                          "(`Quot.lift`), typically by `simp`/`unfold` of a definition inside a membership "
                          "`x ∈ s.filter p` before the membership itself was rewritten. Rewrite the membership "
                          "first (`rw [Finset.mem_filter] at h`), then unfold the definition")
    if text.strip().lower().startswith("no goals"):
        hole = obtain_hole_above(m, file)
        if hole:
            # `obtain ⟨…⟩ := frame … ?_ …` and filling `?_` in a later bullet: no such goal
            # (dogfood/log/2026-12-11-erdos81-split.md, Work 2 friction 2)
            m["note_obtain_hole"] = (f"line {hole}: a `?_` in the term of `obtain`/`rcases`/`rintro` does not "
                                     "become a goal to fill later. Prove the argument first "
                                     "(`have hx : … := by …`) and pass it, or use `refine`/`apply` instead")
    if "made no progress" in text and m.get("hypotheses") and file and isinstance(m.get("line"), int):
        lines = file.split("\n")
        src = lines[m["line"] - 1] if 0 < m["line"] <= len(lines) else ""
        at = re.search(r"\bat\s+([^\n⊢]+)", src)
        if at:
            names = set(re.findall(r"[^\s,]+", at.group(1)))
            if "*" not in names:
                picked = [h for h in m["hypotheses"] if h.get("name") in names]
                if picked:
                    m["hypotheses"] = picked
        else:
            m.pop("hypotheses")  # the target: `goal` shows it


OBTAIN_HOLE = re.compile(r"^\s*(?:obtain|rcases)\b.*:=.*\?_")


def obtain_hole_above(m: dict, file: str | None) -> int | None:
    """The line (1-based) of an `obtain … := f ?_` within the 30 lines up to the error, or None."""
    if not file or not isinstance(m.get("line"), int):
        return None
    lines = file.split("\n")
    for k in range(min(m["line"], len(lines)), max(0, m["line"] - 30), -1):
        if OBTAIN_HOLE.search(lines[k - 1]):
            return k
    return None


BINDER_NO_TYPE = re.compile(r"(?:[∑∏⨆⨅∀∃]|\bfun|λ)\s+([^\W\d][\w']*)\s*(?:,|=>)")


def untyped_projected_binders(m: dict, file: str | None) -> list[str]:
    """Binders without a type (`∑ p, … p.1 …`) in the failed tactic's lines: elaborating the
    projection unifies to find the type and a heartbeat timeout follows, which `note_timeout_defeq`
    blamed on instances (dogfood/log/2026-12-11-erdos80-books.md, Work 3)."""
    if not file or not isinstance(m.get("line"), int):
        return []
    lines = file.split("\n")
    first = (m.get("tactic") or {}).get("line", m["line"])
    first = max(1, min(first, m["line"]), m["line"] - 40)
    found = []
    for ln in range(first, min(m["line"], len(lines)) + 1):
        src = lines[ln - 1]
        for b in BINDER_NO_TYPE.finditer(src):
            name = b.group(1)
            if re.search(r"(?<![\w.])" + re.escape(name) + r"\.[\w]", src[b.end():]):
                found.append(f"`{name}` at line {ln}")
    return found


def note_earlier_error(msgs: list[dict], file: str | None) -> None:
    """A heartbeat timeout after an error in the same declaration is usually a consequence of it
    (a term whose type could not be determined); point to that error first (Erdős 80, Work 3)."""
    if not file:
        return
    lines = file.split("\n")
    head = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:"
                      + DECL_KEYWORDS + r"|example)\b")

    def start(line: int) -> int:
        for i in range(min(line, len(lines)), 0, -1):
            if head.match(lines[i - 1]):
                return i
        return 1

    errors = [m for m in msgs if m.get("severity") == "error" and isinstance(m.get("line"), int)]
    for m in errors:
        if "maxHeartbeats" not in m.get("text", ""):
            continue
        s = start(m["line"])
        before = [e for e in errors if "maxHeartbeats" not in e.get("text", "") and s <= e["line"] and
                  (e["line"], e.get("column", 0)) < (m["line"], m.get("column", 0))]
        if before:
            e = min(before, key=lambda e: (e["line"], e.get("column", 0)))
            m["note_earlier_error"] = (f"the same declaration has an earlier error (line {e['line']}: "
                                       f"{e.get('text', '').split(chr(10))[0][:120]}); a timeout after it is "
                                       "often its consequence: fix that one first")
            m.pop("note_timeout_defeq", None)
            m.pop("note_timeout_untyped", None)
            continue
        # the enclosing `by` times out too: point to the timeout whose cause was found
        cause = [e for e in errors if e is not m and "note_timeout_untyped" in e and start(e["line"]) == s]
        if cause and "note_timeout_untyped" not in m:
            m["note_earlier_error"] = (f"the same declaration times out at line {cause[0]['line']}, whose cause "
                                       "is given there (`note_timeout_untyped`): fix that one first")
            m.pop("note_timeout_defeq", None)
    # the budget is the whole declaration's: a long proof timed out at light `nlinarith` lines one
    # after another, its profile ranked only `have`/`focus`, and `note_timeout_defeq` blamed
    # instances (dogfood/log/2026-12-11-erdos82-upper.md friction 15)
    for m in errors:
        if "maxHeartbeats" not in m.get("text", "") or "note_earlier_error" in m or "note_timeout_untyped" in m:
            continue
        s = start(m["line"])
        end = next((i for i in range(m["line"] + 1, len(lines) + 1) if head.match(lines[i - 1])), len(lines) + 1)
        # the enclosing `by` on the declaration's line times out with any slow tactic: not counted
        timed = sorted({e["line"] for e in errors if "maxHeartbeats" in e.get("text", "")
                        and start(e["line"]) == s and e["line"] != s})
        kinds = [str(t.get("kind", "")) for t in (m.get("heartbeat_profile") or {}).get("tactics", [])]
        # no single tactic stands out: only structural steps ranked, or none
        structural = all(STRUCTURAL_TACTIC.search(k) for k in kinds)
        if len(timed) >= 2 or (end - s >= 40 and structural and timed):
            m["note_timeout_cumulative"] = (
                f"`maxHeartbeats` is a budget for the whole declaration (line {s}, {end - s} lines"
                + (f"; timeouts at lines {', '.join(map(str, timed))}" if len(timed) >= 2 else "")
                + (", no single tactic ranks high in the profile" if structural else "")
                + "): the steps add up rather than one being slow. Split it into lemmas "
                "(each gets its own budget), or check the parts with `only`")
            m.pop("note_timeout_defeq", None)


STRUCTURAL_TACTIC = re.compile(r"(?:^|\.)(?:tacticHave_|have|focus|cdot|«·»|tacticSeq|calc|refine_lift|"
                               r"tacticSuffices_|paren|first|allGoals|case|nestedTactic)", re.I)


OMEGA_ATOMS = re.compile(r"^omega could not prove the goal:.*?\nwhere\n(.*)", re.S)
LOCAL_DEF = re.compile(r"^\s*(?:set|let|obtain ⟨)\s*([^\s:=⟨⟩,]+)")


def explain_omega(m: dict, file: str | None = None) -> None:
    """A failed `omega` whose atoms explain the failure (Erdős 65 friction 14, 24, 36, 58, 61; 7
    times, cost 10): two atoms printed alike differ in hidden instances; an atom with `?m` holds an
    implicit argument nothing determined; an atom headed by a name the file introduced with
    `set`/`let` above the error is not unfolded into the body it abbreviates."""
    mm = OMEGA_ATOMS.match(m.get("text", ""))
    if not mm:
        return
    atoms = {}
    for line in mm.group(1).split("\n"):
        a = re.match(r"^\s*(\w+) := (.*)$", line)
        if a:
            atoms[a.group(1)] = a.group(2).strip()
    notes = []
    seen: dict[str, str] = {}
    for var, t in atoms.items():
        if t in seen:
            notes.append(f"atoms {seen[t]} and {var} print alike (`{t[:120]}`) but are different terms: "
                         + HIDDEN_ARGS)
        seen.setdefault(t, var)
    holes = [v for v, t in atoms.items() if re.search(r"\?\w", t)]
    if holes:
        notes.append(f"atom {', '.join(holes)} contains a metavariable (`?…`): an implicit argument of a "
                     "lemma used above was never determined; give it explicitly (`(x := …)` or `@`)")
    if file and isinstance(m.get("line"), int):
        names = {}
        for i, line in enumerate(file.split("\n")[:m["line"]]):
            d = LOCAL_DEF.match(line)
            if d and not line.lstrip().startswith("obtain"):
                names[d.group(1)] = i + 1
        hit = sorted({(n, names[n]) for t in atoms.values()
                      for n in re.findall(r"(?<![\w.'])([^\W\d][\w']*)", t) if n in names})
        if hit:
            notes.append("atoms mention " + ", ".join(f"`{n}` (set/let at line {ln})" for n, ln in hit) +
                         ": `omega` treats such a name and the term it abbreviates as different atoms when "
                         "hypotheses obtained later still have the term; state the facts with a type "
                         "ascription (`have h : … := …`), `simp only [← hX] at *`, or move the `set` after them")
    if len(atoms) >= 2 or notes:
        notes.append("each `x := t` under `where` is an atom `omega` cannot see into; a hypothesis whose atoms "
                     "differ from these was not used")
    if notes:
        m["note_omega"] = notes


def compact_messages(r: dict, file: str | None = None) -> None:
    """Count style warnings (linters, deprecated names) instead of listing them: they repeat on
    every check of a growing file and bury the errors (dogfood/log/2026-12-02-erdos30-bfr.md)."""
    msgs = r.get("messages")
    if not isinstance(msgs, list):
        return
    keep = [m for m in msgs if not (m.get("severity") == "warning"
                                    and STYLE_WARNING.search(m.get("text", "")))]
    # A warning for an alias can explain a failed application of that alias. Other
    # diagnostics on the same line (e.g. a rewrite whose pattern did not match) keep
    # the warning in the style summary.
    for m in keep:
        if m.get("severity") != "error":
            continue
        head = MISAPPLIED.search(m.get("text", ""))
        if head:
            name = head.group(1) or head.group(2)
            for w in msgs:
                if w.get("severity") != "warning" or w.get("line") != m.get("line"):
                    continue
                first = w.get("text", "").split("\n", 1)[0]
                alias = re.match(r"^`([^`]+)` has been deprecated", first)
                if alias and (alias[1] == name or alias[1].endswith("." + name)):
                    m["deprecated"] = first
                    break
        explain_hidden_args(m)
        explain_subst(m, file)
        if "note_subst" in m:
            m.pop("note_hidden_args", None)
        explain_omega(m, file)
        explain_small(m, file)
    for m in keep:
        note_gcongr(m)
    note_earlier_error(keep, file)
    if len(keep) < len(msgs):
        r["messages"] = keep
        r["style_warnings"] = len(msgs) - len(keep)
        # one line each, so that an unused simp argument or a deprecated name can be fixed
        # without a second check with `details=True` (dogfood/log/2026-12-03-erdos53-upper.md friction 2)
        style, seen = [], set()
        for m in msgs:
            if m in keep:
                continue
            # the first paragraph: "This simp argument is unused:" names the argument on its next line
            first = " ".join(m.get("text", "").strip().split("\n\n")[0].split())
            if first in seen:
                continue
            seen.add(first)
            line = f"line {m.get('line')}: {first[:140]}"
            if "is not explicitly referenced" in first or first.startswith("unused variable"):
                # removing an assumption only `linarith` used broke the proof
                # (dogfood/log/2026-12-11-erdos81-split.md, Work 5 friction 2)
                line += " (a tactic such as `linarith`/`omega`/`simp_all`/`assumption` may still use it)"
            note_gcongr(m)
            if "note_gcongr" in m:
                # removing a branch after `gcongr` that the linter called unused left a goal open
                # (dogfood/log/2026-12-11-erdos82-upper.md friction 16)
                line += f" ({m['note_gcongr'].split('. It closes')[0]})"
            style.append(line)
        r["style"] = style[:8] + ([f"... {len(style) - 8} more (details=True)"] if len(style) > 8 else [])
    # a skeleton of 13 `sorry` lemmas listed them twice, by name (`sorry_decls`) and as 13
    # identical warnings (dogfood/log/2026-12-02-erdos50-schoenberg.md friction 3): keep the lines
    sorry = [m for m in r["messages"] if m.get("severity") == "warning"
             and m.get("text", "").strip() == "declaration uses `sorry`"]
    if sorry:
        r["messages"] = [m for m in r["messages"] if m not in sorry]
        r["sorry_lines"] = [m.get("line") for m in sorry]


OPEN_LINE = re.compile(r"^\s*open\s+(?:scoped\s+)?(.*)$")
NAME_USE = re.compile(r"(?<![\w.'`@])([^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*)")


def scope_advice(namespaces: list[str]) -> str:
    return " or ".join(f"`open scoped {ns}`" for ns in namespaces[:3])


def note_scoped_notation(r: dict) -> None:
    """A parse error inside a token of a scope the file did not open: `ℝ²` (formal-conjectures,
    `scoped[EuclideanGeometry]`) failed as "unexpected token '²'" and which `open` provides it
    was found by neither `search(name=…)` nor `#print` (dogfood/log/2026-12-16-erdos89-grid.md,
    Plan friction 2). The Lean side lists the scoped tokens covering the error (`scoped_notation`)."""
    for m in r.get("messages") or []:
        hits = m.get("scoped_notation")
        if not hits:
            continue
        h = hits[0]
        m["note_scoped_notation"] = (f"`{h['token']}` is notation scoped to {', '.join(h['namespaces'][:3])}: "
                                     f"it parses only after {scope_advice(h['namespaces'])} "
                                     "(`open <namespace>` also opens it)")


def split_signature(header: str) -> tuple[str, str]:
    """A declaration's header split at its first colon at bracket depth 0 (binders, statement)."""
    depth = 0
    for i, c in enumerate(header):
        if c in "([{⦃⟨":
            depth += 1
        elif c in ")]}⦄⟩":
            depth = max(0, depth - 1)
        elif c == ":" and depth == 0 and header[i + 1:i + 2] not in ("=", ":"):
            return header[:i], header[i + 1:]
    return header, ""


def note_notation_binders(r: dict, source: str) -> None:
    """A statement that uses scoped notation whose scope is not open: `ζ` without `open scoped
    ArithmeticFunction.zeta` became an auto-bound implicit variable, the file compiled and
    `zeta_mul_chi_nonneg` stated something false (dogfood/log/2026-12-16-erdos89-grid.md, Work 1
    friction 1). The Lean side lists leading binders named like a scoped token
    (`notation_binders`); here the ones the statement does not bind itself are reported."""
    lines = source.split("\n")
    variables = "\n".join(x for x in lines if re.match(r"\s*variable\b", x))
    warnings = []
    for d in r.get("decls") or []:
        found = d.pop("notation_binders", None) if isinstance(d, dict) else None
        if not found or not isinstance(d.get("line"), int) or not 0 < d["line"] <= len(lines):
            continue
        text = "\n".join(lines[d["line"] - 1:d["line"] + 40])
        stop = partial.proof_start(text)
        header = text[:stop - 2] if stop else text[:2000]
        header = re.sub(r"--.*", "", header)
        for b in found:
            w = re.escape(b["name"])
            if not re.search(rf"(?<![\w.']){w}(?![\w'])", header):
                continue
            # a binder group before the statement's colon, or a quantifier in the statement;
            # `(ζ : ArithmeticFunction ℤ)` after the colon is an ascription, not a binder
            group = rf"[(\{{⦃\[]\s*(?:[^\s:,()]+\s+)*{w}(?=[\s:)}}⦄\]])"
            quant = rf"(?:∀|∃!?|fun|λ|∑|∏|⋃|⋂)\s*(?:[^\s:,()]+\s+)*\(?{w}(?=[\s,:)])"
            binders, _ = split_signature(header)
            if (re.search(group, binders) or re.search(quant, header)
                    or re.search(group, variables)):
                continue
            warnings.append({
                "severity": "warning", "line": d["line"],
                "text": (f"`{b['name']}` in the statement of `{d.get('name')}` is an auto-bound implicit "
                         f"variable, not the notation `{b['name']}`: the notation is scoped and its scope "
                         "is not open here, so the statement means something else"),
                "auto_bound_notation": {"name": b["name"], "namespaces": b["namespaces"][:5]},
                "note_auto_bound": (f"add {scope_advice(b['namespaces'])} before the declaration "
                                    "(`open <namespace>` also opens it), then check again"),
            })
    if warnings:
        r.setdefault("messages", [])
        r["messages"] = warnings + r["messages"]


def file_opens(source: str) -> list[str]:
    """Namespaces opened by `open` lines of the file (`open A B in` included)."""
    out: list[str] = []
    for line in source.split("\n"):
        m = OPEN_LINE.match(line)
        if not m:
            continue
        body = re.sub(r"\(.*?\)|\bhiding\b.*|\brenaming\b.*", "", m.group(1))
        for w in body.split():
            if w == "in":
                break
            if re.fullmatch(r"[^\W\d][\w'.]*", w) and w not in out:
                out.append(w)
    return out


async def note_ambiguous(r: dict, source: str) -> None:
    """An error on a line that uses a name meaning several constants under the file's `open`s:
    with `open Finset Filter`, `rw [mem_sdiff]` silently took `Filter.mem_sdiff`, and
    `(mem_sdiff.mp h).1` failed as "projections cannot be used on functions" without saying
    that the name was ambiguous (dogfood/log/2026-12-03-erdos61-bnss23.md friction 2, 9)."""
    errors = []
    for m in r.get("messages") or []:
        local_columns = set(m.pop("local_use_columns", []))
        if (m.get("severity") == "error" and "mbiguous" not in m.get("text", "")
                and isinstance(m.get("line"), int)):
            errors.append((m, local_columns))
    opens = file_opens(source)
    if not errors or not opens:
        return
    lines = source.split("\n")
    wanted: dict[int, list[tuple[str, list[str]]]] = {}
    names: set[str] = set()
    for k, (m, local_columns) in enumerate(errors):
        text = re.sub(r"--.*", "", lines[m["line"] - 1]) if 0 < m["line"] <= len(lines) else ""
        uses = []
        words = dict.fromkeys(match[1] for match in NAME_USE.finditer(text)
                              if match.start(1) not in local_columns)
        for word in words:
            parts = word.split(".")
            for n in range(1, len(parts) + 1):
                stem = ".".join(parts[:n])
                cands = [stem] + [f"{ns}.{stem}" for ns in opens]
                uses.append((stem, cands))
                names.update(cands)
        wanted[k] = uses
    if not names or len(names) > 600:
        return
    found = await lean.request({"op": "decl_brief", "names": sorted(names)})
    every = {d["name"]: d for d in (found.get("decls") or [])} if isinstance(found, dict) else {}
    brief = {n: d for n, d in every.items() if not d.get("protected")}

    def typed(c: str) -> dict:
        return {"name": c, "type": " ".join(str(every[c].get("type", "")).split())[:160]}
    for k, (m, _) in enumerate(errors):
        out, done, hidden = [], set(), []
        for stem, cands in wanted[k]:
            root = stem.split(".")[0]
            if root in done:
                continue
            hits = [c for c in cands if c in brief]
            if len(hits) >= 2:
                done.add(root)
                out.append({"name": stem, "means": [typed(c) for c in hits]})
            elif len(hits) == 1 and len(hidden) < 3:
                # `open ArithmeticFunction` with `rw [mul_apply]`: the protected
                # `ArithmeticFunction.mul_apply` is not reached by `open`, the root `mul_apply`
                # (`IsMulApply`) was taken and failed as an instance problem
                # (dogfood/log/2026-12-16-erdos89-grid.md, Work 1 friction 3, Work 2a friction 1)
                prot = [c for c in cands[1:] if c in every and every[c].get("protected")]
                if prot:
                    done.add(root)
                    hidden.append({"name": stem, "means": typed(hits[0]), "protected": [typed(c) for c in prot]})
        if hidden:
            m["protected_in_open"] = hidden
            h = hidden[0]
            m["note_protected"] = (f"`{h['name']}` here means `{h['means']['name']}` (the one Lean tried): "
                                   f"`{h['protected'][0]['name']}` is protected, so `open` does not make "
                                   f"`{h['name']}` refer to it. If you meant it, write the full name")
        if out:
            m["ambiguous"] = out[:3]
            m["note_ambiguous"] = ("under the file's `open`s these names mean several constants; Lean "
                                   "takes the first interpretation that elaborates (`rw`/`simp` may take "
                                   "the wrong one silently): qualify the one you mean")
    await ambiguous_variants(r)


# `open Finset Filter`: `prod_le_prod` meant `Filter.prod_le_prod` and the ordered-monoid
# `Finset.prod_le_prod`; the nonnegative real version the proof needed had been renamed
# `Finset.prod_le_prod₀`, which neither the ambiguity nor a name search showed
# (dogfood/log/2026-12-11-erdos82-upper.md friction 10). Same suffixes as a misapplied constant.
async def ambiguous_variants(r: dict) -> None:
    """Add `variants` (the same name with `₀`/`'`, with types) to each `ambiguous` entry."""
    entries = [a for m in r.get("messages") or [] for a in m.get("ambiguous") or []]
    want = {v for a in entries for c in a["means"] for v in
            (c["name"] + s for s in VARIANT_SUFFIXES)}
    if not want:
        return
    found = await lean.request({"op": "decl_brief", "names": sorted(want)})
    brief = {d["name"]: d for d in (found.get("decls") or []) if not d.get("deprecated")} \
        if isinstance(found, dict) else {}
    for m in r.get("messages") or []:
        for a in m.get("ambiguous") or []:
            vs = [{"name": v, "type": " ".join(str(brief[v].get("type", "")).split())[:160]}
                  for c in a["means"] for v in (c["name"] + s for s in VARIANT_SUFFIXES) if v in brief]
            if vs:
                a["variants"] = vs[:4]
                m["note_variants"] = ("if no interpretation has the type you need, a variant may: "
                                      "Mathlib renames a lemma to `…₀` (nonnegative, or with zero) or "
                                      "`…'` when it reuses the name for a more general statement")


def unrelated_outside(r: dict) -> None:
    """On an ambiguity error the Lean side names every word of the message found in a module the
    file does not import, local hypotheses included (`h` of a Compfiles problem, bnss23 friction 2):
    keep the constants listed as interpretations."""
    for m in r.get("messages") or []:
        text = m.get("text", "")
        if "mbiguous" not in text or not m.get("outside_imports"):
            continue
        keep = [o for o in m["outside_imports"] if re.search(
            rf"^\s*(?:_root_\.)?{re.escape(o.get('name', ''))} :", text, re.M)]
        if keep:
            m["outside_imports"] = keep
        else:
            del m["outside_imports"]


def missing_imports(r: dict, only: list[str] | None) -> None:
    """With `check(imports=…)`, `uses_outside_imports` is judged against those modules: report it
    as the imports to add (`missing_imports`: module → constants), for the declarations in `only`
    (and their auxiliary declarations) when given. Not a `verify` warning, so no `note_outside`."""
    rows = r.pop("uses_outside_imports", None) or []
    if only:
        names = set(only)
        rows = [x for x in rows if x.get("decl") in names or x.get("decl", "").rsplit(".", 1)[-1] in names]
    by_module: dict[str, list[str]] = {}
    for x in rows:
        by_module.setdefault(x["module"], []).append(x["name"])
    r["missing_imports"] = [{"module": m, "uses": sorted(set(ns))} for m, ns in sorted(by_module.items())]


def opens_in_effect(r: dict, file: str, only: list[str] | None) -> None:
    """With `check(imports=…)` and `only`: the `open` lines the moved declarations rely on. A lemma
    under the work file's `open scoped Classical` failed in a memo without it (`Decidable` not
    synthesized) though `check(imports=…)` passed (dogfood/log/2026-12-10-erdos70-erdos-rado.md
    friction 5)."""
    if not only:
        return
    if (defs := memo.local_definitions(file, only)):
        # Erdős 70 friction 6, 9: lemmas stated with the work file's definitions
        r["local_definitions"] = defs
        r["note_local_definitions"] = (
            "these declarations use definitions of this file: move a definition that is a general notion "
            "to the memo with them (docstring saying what it means; prefer Mathlib's notion if there is one) "
            "and have the work file use the memo's; restate a problem-specific one unfolded")
    at = memo.opens_at(file, only)
    lines = sorted({o for os_ in at.values() for o in os_})
    if not lines:
        return
    r["opens_in_effect"] = {n: os_ for n, os_ in at.items() if os_}
    if any("Classical" in o for o in lines):
        r["note_opens"] = ("these declarations are elaborated under `open … Classical`: a `decide`, `if` or "
                           "`Finset.filter` in them may use its instances. In a file without it (a memo), put "
                           "`open scoped Classical in` before each moved declaration")


MEMO_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                        "dogfood", "Memo")


def unserved_memo(error: str) -> dict | None:
    """For "imports outside the served environment: [AquiferMemo.X, …]": the memo modules among
    them whose file exists but is not served yet, i.e. a new memo topic before `memo_sync.py`
    (dogfood/log/2026-12-16-erdos83-ak.md friction 11)."""
    m = re.match(r"imports outside the served environment: \[(.*)\]", error)
    if not m:
        return None
    dirs = [os.path.join(source_roots["memo"], "AquiferMemo")] if "memo" in source_roots else []
    dirs.append(MEMO_DIR)
    found = []
    for mod in (s.strip() for s in m.group(1).split(",")):
        if not mod.startswith("AquiferMemo."):
            continue
        rel = os.path.join(*mod.split(".")[1:]) + ".lean"
        path = next((os.path.join(d, rel) for d in dirs if os.path.isfile(os.path.join(d, rel))), None)
        if path:
            found.append({"module": mod, "file": os.path.realpath(path)})
    if not found:
        return None
    return {"unserved_memo": found,
            "note_memo_sync": ("these memo files exist but are not served yet (a new topic, or an "
                               "edit not synced): run `python3 dogfood/memo_sync.py`, then check again; "
                               "the running server reloads them on the next call")}


def unclosed_comments(src: str) -> dict | None:
    """The block comment `/- … -/` still open at the end of the file (`opened`) and the `/-`
    nested in it (`nested`, first five): Lean nests block comments, so a path
    `/private/tmp/-Users-…` in a header comment opened a nested one that took the closing `-/`, and
    the file became one comment (dogfood/log/2026-12-11-erdos82-upper.md 2)."""
    depth, outer, nested = 0, None, []
    i, line, col0, n = 0, 1, 0, len(src)
    while i < n:
        c = src[i]
        if c == "\n":
            line, col0 = line + 1, i + 1
        elif src.startswith("/-", i):
            if depth == 0:
                outer, nested = (line, i - col0), []
            else:
                nested.append((line, i - col0))
            depth += 1
            i += 2
            continue
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        elif not depth and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        elif not depth and c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            for k in range(i, min(j, n)):
                if src[k] == "\n":
                    line, col0 = line + 1, k + 1
            i = j + 1
            continue
        i += 1
    if not depth or outer is None:
        return None
    lines = src.split("\n")
    at = lambda p: {"line": p[0], "column": p[1], "text": lines[p[0] - 1].strip()[:160]}
    return {"opened": at(outer), "nested": [at(p) for p in nested[:5]]}


@mcp.tool(structured_output=False)
async def check(file: str, suggest: bool = True, details: bool = False,
                only: list[str] | None = None, imports: list[str] | None = None) -> dict:
    """Elaborate a Lean file against the served Mathlib (in seconds). `file` is the file's text
    or the absolute path of a `.lean` file (line numbers refer to that file). Imports must be modules of
    the served environment (e.g. `import Mathlib`). Returns `passed`, the messages (errors with
    line/column), and the new declarations that are not "L1" (standard axioms only) with their
    axioms and trust level ("unverified": native-shaped or legacy native axioms whose
    computation has not been authenticated, "rejected": other axioms). Declarations using `sorry`
    are listed by name in `sorry_decls` (their "declaration uses `sorry`" warnings by line in
    `sorry_lines`), those that only use such a declaration in `sorry_dependents`; L1 declarations are only counted in `decl_counts`, and style warnings (linters, deprecated
    names) in `style_warnings` (their first lines in `style`); set `details=True` to list them all.
    Declarations written in the file but missing from the result (dropped by a syntax error) are
    listed in `not_elaborated`.
    A heartbeat timeout may include `heartbeat_profile` from a profiling rerun, with the
    enclosing command's raw heartbeats (1000 per `maxHeartbeats` unit) and up to five tactic
    invocations ranked by inclusive consumption. Only the original error has a tactic location.
    An error about an unknown identifier carries `did_you_mean`: existing constants with close
    names and their types (a name Mathlib renamed and then deleted: the current name first, with
    `renamed_from`; a declaration of your file ending alike first, with `in_this_file`; one in a module
    the file does not import with `import`); an error applying a constant carries its variants (`c₀`, `c'`) there,
    a structure applied as a function its `api`, and an error on the
    line of a deprecated name carries the deprecation (it names the replacement) in `deprecated`. A type
mismatch carries the differing parts in `differs`; one that differs only in implicit or instance
arguments (and a `rw` whose pattern occurs in the target as printed) carries `note_hidden_args`, one
    from `h ▸ e` `note_subst`. One-idiom fixes come as `note_decidable`, `note_subset_binder`,
    `note_timeout_defeq` (`note_timeout_untyped` when a binder
    without a type is projected, `note_earlier_error` when an earlier error of the declaration
    likely caused the timeout); "`simp` made no progress" carries the `goal` and the `hypotheses` it rewrites. A type
    mismatch (the first three) carries `signatures`: the signatures of the constants it applies (binder
    order, explicitness, curried or a pair). A type mismatch or an unknown name (the first three
    errors) carries `library_fixes`: terms that library
    search (as `exact?`, over Mathlib) found for the failed term's expected proposition (`for: "expected"`)
    or from the mismatched term to its expected type (`for: "from_given"`); write `by` in place of
    `replace`. `goals_left: 0` means it elaborated there with nothing left. A failed
    `omega` carries `note_omega` when its atoms explain it (atoms printed alike, a `?m`, a `set`/`let` name). A name clash or ambiguity with a constant of a module your file does
    not import carries `outside_imports` (that constant and its module): the resident
    environment loads every corpus, `verify` would not see it; rename or qualify yours.
    Declarations that use a constant of such a module are listed in `uses_outside_imports`:
    `verify` may fail on them. Instances and `simp` lemmas of those modules are not used.
    A file that redeclares many served constants (a memo file already synced) is compiled
    with its own imports instead (`environment: "own_imports"`, no suggestions). An import of a memo
    file that is not synced yet carries `unserved_memo` and `note_memo_sync` (run memo_sync.py).
    A statement using scoped notation whose scope is not open (`ζ` without `open scoped
    ArithmeticFunction.zeta`) gets a warning with `auto_bound_notation`: the name became an
    auto-bound variable. A parse error inside such a token (`ℝ²`) carries `scoped_notation` and
    `note_scoped_notation` (the namespaces whose `open scoped` provides it).
    Failed checks can include stored results for open goals. `proof_checked` means the proof
    term was kernel checked in that local context; use its `hint` at the indicated line.
    `related_by_meaning` lists proved results related in meaning to a `sorry` goal and to your own
    definitions (natural-language search); they are not applied: read the type before using one.
    A `sorry` goal answered in an earlier check is not answered again (its line in `related_repeated`).
    Set `suggest=False` to skip retrieval. This is a resident-environment check: final files
    should also be compiled with their declared imports.
    `only`: names of theorems/lemmas whose proofs to elaborate; every other theorem's proof is
    taken as `sorry` (statements, definitions and instances are still elaborated, line numbers
    are unchanged). For a long file (one request has a time limit, about 60 s): pass the
    declarations you changed; their `sorry` warnings and dependents are not reported for the
    skipped ones (`skipped_proofs` counts them). Run a full `check` or `verify` at the end.
    `imports`: the modules the declarations will be compiled with instead of the file's own
    imports, e.g. a memo file's (`search(source="memo:<Topic>")` gives them in `layout`). Before
    moving lemmas from a draft under `import Mathlib`, pass these (and `only` with the lemmas):
    `missing_imports` lists, by module, the constants those modules do not reach, and
    `opens_in_effect` the file's `open` lines those declarations are elaborated under (a memo
    file needs them too, e.g. `open scoped Classical in`), and `local_definitions` the file's own
    definitions they use (to move with them)."""
    enabled = suggest and os.environ.get("AQUIFER_CHECK_SUGGESTIONS", "on") != "off"
    by_meaning = enabled and os.environ.get("AQUIFER_NL_SEARCH") != "off" and \
        os.environ.get("AQUIFER_CHECK_NL_SUGGESTIONS", "on") != "off"
    file, error = lean_source(file)
    if error:
        return error
    skipped, unknown = {}, []
    sent = file
    if only:
        sent, skipped, unknown = partial.skip_proofs(file, only)
    req = {"op": "check", "file": sent, "suggest": enabled, "goal_text": by_meaning}
    if imports is not None:
        req["reach_imports"] = list(imports)
    r = await lean.request(req)
    if isinstance(r, dict) and str(r.get("error", "")).startswith("could not parse the file header"):
        if (opened := unclosed_comments(file)):
            r["unclosed_comments"] = opened
            r["note_unclosed_comment"] = (
                "a block comment is never closed: Lean nests `/-` inside `/- … -/`, so a `/-` in a "
                "comment (a path like `/private/tmp/-Users-…`) opens another one that takes the "
                "closing `-/` (`nested` lists them). Break it (`/ -`) or move the text out of the comment")
        return finish(r)
    if isinstance(r, dict) and (memo_note := unserved_memo(str(r.get("error", "")))):
        r.update(memo_note)
        return finish(r)
    if isinstance(r, dict) and imports is not None:
        missing_imports(r, only)
        opens_in_effect(r, file, only)
    if isinstance(r, dict) and only:
        partial.drop_skipped(r, skipped, sent)
        r["skipped_proofs"] = len(skipped)
        if unknown:
            r["only_unknown"] = unknown  # no theorem or lemma of the file has these names
    if isinstance(r, dict) and redeclares_served(r):
        # The file is (a version of) a module the resident environment already loads, e.g. a
        # memo file after `memo_sync.py`: every declaration "has already been declared". Compile it
        # with its own imports instead (dogfood/log/2026-12-02-erdos30-bfr.md, friction 1).
        clashes = sorted({o.get("module") for m in r["messages"] for o in m.get("outside_imports", [])} - {None})
        async with lean.lock:
            await lean.stop()
            r = await compile_messages(lean.project, file)
        r["environment"] = "own_imports"
        r["note"] = ("the file redeclares constants of served modules " + ", ".join(clashes) +
                     ", so it was compiled with its own imports; no suggestions or declaration audit")
        if not details:
            compact_messages(r, file)
        return finish(r)
    if isinstance(r, dict):
        note_notation_binders(r, file)
        note_scoped_notation(r)
        not_elaborated(r, file)
        if skipped and r.get("not_elaborated"):
            names = set(skipped.values())
            r["not_elaborated"] = [d for d in r["not_elaborated"] if d["name"] not in names]
            if not r["not_elaborated"]:
                del r["not_elaborated"]
        if r.get("uses_outside_imports"):
            # the file relies on a constant (often an instance found by search) of a module it
            # does not import: `verify` may fail (dogfood/log/2026-12-03-erdos59-efr.md friction
            # 21). `passed` is kept: with its own imports the same proof may find another instance
            r["note_outside"] = ("declarations use constants of modules the file does not import "
                                 "(`uses_outside_imports`), so `verify` may fail there; run `verify` "
                                 "or give the instance yourself (for an instance, `instead` lists the "
                                 "ones the file's imports offer: pass one with `@` in the statement, or "
                                 "`convert` a lemma stated with it)")
    if isinstance(r, dict) and r.get("ok") and not r.get("passed"):
        unrelated_outside(r)
        await note_ambiguous(r, file)
    own = [d["name"] for d in r.get("decls", []) if isinstance(d, dict) and "name" in d] \
        if isinstance(r, dict) else []
    if isinstance(r, dict):
        drop_self_fixes(r)
    if isinstance(r, dict) and not details:
        compact_decls(r, partial_check=bool(only))
        compact_messages(r, file)
    if isinstance(r, dict) and only and r.get("ok"):
        # everything after a skipped proof depends on a `sorry`: not worth listing. `passed`
        # here means no errors in what was elaborated
        r.pop("sorry_dependents", None)
        r["passed"] = not any(m.get("severity") == "error" for m in r.get("messages") or [])
        r["note_only"] = ("proofs of the theorems not in `only` were taken as `sorry`: run a full "
                          "`check` or `verify` before relying on the file")
    if isinstance(r, dict) and r.get("ok"):
        await suggest_names(r, file, own)
        await explain_not_function(r)
        explain_projection_on_function(r, file)
    goals = r.pop("open_goals", None) if isinstance(r, dict) else None
    if by_meaning and goals and not r.get("passed"):
        # Natural-language suggestions (ADR 0014): stored results related in meaning to an open
        # goal, found from the goal and the file's own definitions. Not applied to the goal.
        shown = {c["name"] for s in r.get("suggestions", []) for c in s.get("candidates", [])}
        related = []
        # Only at a `sorry`: there the goal is a fact still to be found. At a failed tactic
        # (an unknown identifier, `ring`, `omega`, a rewrite) the goal text matched unrelated
        # results in every logged case, and the useful hits were all at a `sorry`
        # (dogfood/log/2026-12-02-erdos30-singer.md friction 2, 2026-12-02-erdos36-mrs.md friction 1).
        # A goal already answered in an earlier `check` (same goal text) is not answered again:
        # a subagent filling one section got the same results for the other sections' `sorry`s
        # on every check, unrelated memo entries among them (dogfood/log/2026-12-03-erdos53-upper.md
        # friction 3, 2026-12-03-erdos61-erha89.md friction 6). Their lines are in `related_repeated`.
        sorry_goals = [g for g in goals if g.get("at") == "sorry"]
        repeated = [g["line"] for g in sorry_goals if goal_key(g) in related_seen]
        try:
            for g in [g for g in sorry_goals if goal_key(g) not in related_seen][:3]:
                remember_related(g)
                found = [x for x in await nl_index.search(lean, goal_query(g), 3, proved_only=True)
                         if x["name"] not in shown]
                shown |= {x["name"] for x in found}
                if found:
                    related.append({"line": g["line"], "at": g["at"], "results": [
                        {k: x.get(k) for k in ("name", "type", "about", "import", "trust")} for x in found]})
        except (ValueError, sqlite3.Error) as exc:
            r["related_error"] = str(exc)
        if related:
            r["related_by_meaning"] = related
        if repeated:
            r["related_repeated"] = repeated
    return finish(r)


# goals at a `sorry` whose related results were already returned (oldest first)
related_seen: dict[str, None] = {}


def goal_key(g: dict) -> str:
    return " ".join(g.get("goal", "").split())


def remember_related(g: dict) -> None:
    related_seen[goal_key(g)] = None
    while len(related_seen) > 2000:
        del related_seen[next(iter(related_seen))]


@mcp.tool(structured_output=False)
async def verify(file: str, declaration: str = "task") -> dict:
    """Verify a final Lean file using only its declared imports, then audit the compiled theorem.

    `file` is the file's text or the absolute path of a `.lean` file.
    Use `check` while developing; use this before delivering a standalone file. `declaration`
    is the fully qualified theorem name (default `task`). Reports compilation errors (as
`messages`, with the notes `check` adds: `differs`, `note_hidden_args`, …), axioms,
    trust and `passed`. Unauthenticated native axioms are not accepted.
    This runs ordinary Lean in a fresh process, not an independent kernel or an OS sandbox.
    """
    file, error = lean_source(file)
    if error:
        return error
    # Do not keep a large resident corpus in memory while compiling a final artifact.
    async with lean.lock:
        await lean.stop()
        r = await verify_file(lean.project, lean.serve_bin, file, declaration)
    compact_messages(r, file)
    return finish(r)


@mcp.tool(structured_output=False)
async def attempt_record(stmt_id: str, strategy: str, model: str,
                         stuck_goals: list[str] | None = None,
                         rejected_counterexamples: list[str] | None = None) -> dict:
    """Record a failed or partial attempt at a statement, so that later attempts can avoid it.
    `strategy` is a short description of the approach; `stuck_goals` are the goals it got stuck
    on (as Lean text); `rejected_counterexamples` are candidate counterexamples ruled out."""
    aid = attempts.record(stmt_id, strategy, stuck_goals or [], rejected_counterexamples or [], model)
    return finish({"ok": True, "id": aid})


@mcp.tool(structured_output=False)
async def attempt_list(stmt_id: str, limit: int = 20) -> dict:
    """Past attempts at a statement (newest first). Attempts are not verified."""
    return finish({"ok": True, "attempts": attempts.list(stmt_id, limit)})


def _strict(tool) -> None:
    """Reject arguments the tool does not take. FastMCP drops them silently: `verify(theorem=…)`
    checked the default `task` and answered `declaration not found: task`
    (dogfood/log/2026-12-11-erdos78-nonconstructive.md friction 9)."""
    from pydantic import create_model, model_validator
    base = tool.fn_metadata.arg_model
    known = set(base.model_fields) | {f.alias for f in base.model_fields.values() if f.alias}
    takes = ", ".join(n for n in tool.parameters.get("properties", {}))

    def known_only(cls, data):
        if isinstance(data, dict) and (extra := sorted(set(data) - known)):
            raise ValueError(f"unknown argument(s) {', '.join(extra)}; `{tool.name}` takes: {takes}")
        return data

    tool.fn_metadata.arg_model = create_model(
        base.__name__, __base__=base,
        __validators__={"known_only": model_validator(mode="before")(classmethod(known_only))})


for _tool in mcp._tool_manager._tools.values():
    _strict(_tool)


def strip_nl() -> None:
    """Without the natural-language search, its description must not appear either (ADR 0014)."""
    if mcp._mcp_server.instructions:
        mcp._mcp_server.instructions = re.sub(r" `search` with `query`.*?cannot match\.", "",
                                              mcp._mcp_server.instructions, flags=re.S)
    tool = mcp._tool_manager._tools.get("search")
    if tool:
        tool.description = re.sub(r"\n- `query`:.*?\n(?=\n?- `goal`)", "\n", tool.description, flags=re.S)
        tool.description = tool.description.replace(", match a description,", ",")
        for p in ("query", "proved_only"):  # nor in the input schema
            tool.parameters.get("properties", {}).pop(p, None)


def describe_nl_mathlib() -> None:
    """With Mathlib's docstrings in the natural-language search, say so in the tool description."""
    tool = mcp._tool_manager._tools.get("search")
    if tool:
        tool.description = tool.description.replace(
            "`proved_only` keeps proved statements only.",
            "`proved_only` keeps proved statements only. Mathlib theorems and definitions are\n"
            "      matched too (`corpus: \"mathlib\"`): by docstring, name, and the constants and\n"
            "      formula of the type, so a formula in the query (\"f (i + 1) - f i\",\n"
            "      \"(∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2\") finds lemmas without a docstring.").replace(
            "Mathlib itself is not indexed; use `exact?` / Loogle for Mathlib lemmas.",
            "`goal` search does not cover Mathlib; use `exact?` / Loogle for Mathlib lemmas by type.")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser()
    p.add_argument("--project", required=True)
    p.add_argument("--serve-bin", required=True)
    p.add_argument("--modules", default="Mathlib")
    p.add_argument("--corpus", nargs=4, action="append", default=[],
                   metavar=("NAME", "KEYS", "SOURCES", "SOURCE_ROOT"))
    p.add_argument("--local", action="append", default=[])
    p.add_argument("--exclude", action="append", default=[],
                   help="file of names hidden from the index (benchmarks, ADR 0011)")
    p.add_argument("--deny-source", action="append", default=[],
                   help="source ID whose lookup returns nothing (benchmarks, ADR 0011)")
    p.add_argument("--nl-summaries", action="append", default=[],
                   help="AI-written statement summaries for the natural-language search (ADR 0014)")
    p.add_argument("--external-proofs", action="append", default=[],
                   help="formal_proof annotations (ingest/fc/FormalProofs.lean) shown as `external_proof`")
    p.add_argument("--provenance", action="append", default=[],
                   help="origins of corpus declarations (memo-provenance.ndjson), shown as `provenance`")
    p.add_argument("--work-dir", help="proof work files (dogfood/*.lean) shown as `work_proof`")
    p.add_argument("--prior-art", help="public repositories by problem (ingest/prior_art_sync.py)")
    p.add_argument("--prior-art-cache", help="cache of GitHub code searches; without it none are run")
    p.add_argument("--attempts", required=True)
    return p.parse_args(argv)


def setup(a: argparse.Namespace, keep=None) -> None:
    """Configure this module from the command-line arguments. `keep`: a previously loaded copy of
    this module (`hot`) whose Lean process and attempts store are reused."""
    global lean, attempts
    if os.environ.get("AQUIFER_NL_SEARCH") == "off":
        strip_nl()
    keep_tools = os.environ.get("AQUIFER_MCP_TOOLS")
    if keep_tools:
        for t in [t.name for t in mcp._tool_manager.list_tools()]:
            if t not in keep_tools.split(","):
                mcp.remove_tool(t)
    args = ["--modules", a.modules]
    for name, keys, sources, root in a.corpus:
        args += ["--corpus", name, os.path.abspath(keys), os.path.abspath(sources)]
        source_roots[name] = os.path.abspath(root)
    for f in a.local:
        args += ["--local", os.path.abspath(f)]
    for f in a.exclude:
        args += ["--exclude", os.path.abspath(f)]
    external_proofs.update(load_external_proofs(a.external_proofs))
    categories.update(load_categories(a.external_proofs))
    provenance.paths = [os.path.abspath(f) for f in a.provenance]
    prior_art.work_dir = os.path.abspath(a.work_dir) if getattr(a, "work_dir", None) else None
    prior_art.index_path = os.path.abspath(a.prior_art) if getattr(a, "prior_art", None) else None
    prior_art.cache_path = os.path.abspath(a.prior_art_cache) if getattr(a, "prior_art_cache", None) else None
    prior_art.live = prior_art.cache_path is not None
    prior_art.module_file = lambda corpus, module: (module_path(source_roots[corpus], module)
                                                    if corpus in source_roots and module else None)
    renames.configure(os.path.dirname(prior_art.index_path) if prior_art.index_path else None)
    nl_index.denied = set(a.deny_source)
    nl_index.summaries = load_summaries(a.nl_summaries)
    # Mathlib's docstrings in the natural-language search; off by default so that the recorded
    # benchmark conditions (ADR 0011/0014) stay as they were
    nl_index.mathlib = os.environ.get("AQUIFER_NL_MATHLIB", "off") == "on" and \
        os.environ.get("AQUIFER_NL_SEARCH") != "off"
    if nl_index.mathlib:
        describe_nl_mathlib()
    lexical.denied = set(a.deny_source)
    for sid in a.deny_source:
        args += ["--deny-source", sid]
    # one line per tool call next to the attempts store (dogfood/calls.ndjson), for the counts of
    # the dogfood logs (docs/retro/metrics.py)
    if os.environ.get("AQUIFER_CALL_LOG", "on") != "off":
        calls.install(mcp._tool_manager, os.path.join(os.path.dirname(os.path.abspath(a.attempts)), "calls.ndjson"))
    if keep is not None:
        lean, attempts = keep.lean, keep.attempts
        related_seen.update(getattr(keep, "related_seen", {}))
        return
    # a rebuilt `aquifer-serve` is picked up like a changed corpus file: the process restarts
    watch = [os.path.abspath(k) for _, k, _, _ in a.corpus] + [os.path.abspath(f) for f in a.local] + \
        [os.path.abspath(a.serve_bin)]
    lean = LeanServer(os.path.abspath(a.project), os.path.abspath(a.serve_bin), args, watch)
    lean.autowarm = os.environ.get("AQUIFER_WARM", "on") != "off"
    attempts = Attempts(a.attempts)


@contextlib.asynccontextmanager
async def warm_on_connect(_server):
    """Start the Lean process when the client connects rather than on the first tool call: its
    import takes about 100 s, and a new session's first `get` timed out twice
    (dogfood/log/2026-12-03-erdos61-bnss23.md friction 11). `AQUIFER_WARM=off` keeps the old way."""
    lean.warm()
    yield {}


def main() -> None:
    a = parse_args()
    setup(a)
    mcp._mcp_server.lifespan = warm_on_connect
    # a changed aquifer_mcp/*.py is loaded before the next tool call, without a reconnect
    # (AQUIFER_HOT_RELOAD=off keeps the code fixed, e.g. for a benchmark run)
    if os.environ.get("AQUIFER_HOT_RELOAD", "on") != "off":
        hot.install(sys.modules[__name__], a)
    mcp.run()


if __name__ == "__main__":
    main()
