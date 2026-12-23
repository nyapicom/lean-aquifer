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
from pathlib import Path
import re
import sys

from mcp.server.fastmcp import FastMCP
from mcp.server.fastmcp.utilities import func_metadata
from mcp.types import TextContent

from .attempts import Attempts
from . import calls, hot
from .catalog import CatalogIndex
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

INSTRUCTIONS = """Aquifer connects Lean 4 + Mathlib results, your memo library, and prior art to the proof you are working on.
- `check(file, only=…, imports=…)`: fast resident elaboration; errors carry actionable notes (`did_you_mean`, `differs`, `signatures`, `library_fixes`, `note_*`), open goals carry `suggestions` and `related_by_meaning`.
- `search`: find by `query=` (plain English/formula), `name=`, `module=`, or `source=` (`erdos:N`, `erdos:unproven:N`, `memo`, `memo:<Topic>`, `memo:targets`, `catalog`, `catalog:<Topic>`). Prefer compact calls (`name=` over `detail=True`; `detail` is a bool `True`/`False`).
- `get(id_or_name=..., fields=...)`: full type, axioms, and definition/proof source (`fields=["proof_body"]`).
- `verify(file, declaration)`: fresh standalone compile and axiom audit before finishing."""

# Historical benchmarks keep their instructions and explicitly disable automatic suggestions.
instruction_mode = os.environ.get("AQUIFER_MCP_INSTRUCTIONS", "on")
mcp = FastMCP("aquifer", instructions=None if instruction_mode == "off" else
              LEGACY_INSTRUCTIONS if instruction_mode == "legacy" else INSTRUCTIONS)
lexical = LexicalIndex()
nl_index = NLIndex()
catalog_index = CatalogIndex()
lean: LeanServer
attempts: Attempts
source_roots: dict[str, str] = {}  # corpus -> directory of its Lean sources
corpus_specs: list[tuple[str, str, str, str]] = []  # (name, keys, sources, root)
excluded_names: set[str] = set()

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


REPO_ROOT = Path(__file__).resolve().parents[2]


def _lean_path(file: str) -> Path | None:
    """Resolve `file` to a local `.lean` path (if it looks like a path, not source text)."""
    if "\n" in file or not file.strip().endswith(".lean"):
        return None
    raw = os.path.expanduser(file.strip())
    if os.path.isabs(raw):
        return Path(raw)
    root = Path(REPO_ROOT).resolve()
    path = (root / raw).resolve()
    return path if path.is_relative_to(root) else None


def lean_source(file: str) -> tuple[str | None, dict | None]:
    """`file` is the text of a Lean file or the path of a `.lean` file (absolute, or relative to
    the repository root). Returns (source, None) or (None, error response)."""
    if "\n" in file or not file.strip().endswith(".lean"):
        return file, None
    raw = os.path.expanduser(file.strip())
    if os.path.isabs(raw):
        path = Path(raw)
        try:
            return path.read_text(encoding="utf-8"), None
        except OSError as exc:
            return None, {"ok": False, "passed": False, "error": f"cannot read {path}: {exc}"}
    root = Path(REPO_ROOT).resolve()
    path = (root / raw).resolve()
    if not path.is_relative_to(root):
        return None, {"ok": False, "passed": False,
                      "error": f"relative path {file!r} escapes repository root {root}"}
    try:
        return path.read_text(encoding="utf-8"), None
    except OSError as exc:
        return None, {"ok": False, "passed": False,
                      "error": f"cannot read {path} (resolved relative to repository root {root} from {file!r}): {exc}"}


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
    """Search stored corpora, memo library, Mathlib, and prior art. Give one of `query`, `name`, `module`, `source`, or `goal`.

    - `query`: plain English or Lean formula matching names, docstrings, types, and problem texts.
      Filters: `proved_only`, `unproven_only` (no served `external_proof`), `category` (e.g. "research solved"), `imports` (prioritize memo modules).
    - `name`: space-separated words matching constants across the environment (Mathlib included) with types and `def`/`abbrev` `value`s; surfaces `deprecated`/`renamed_from`.
    - `module`: module ("Mathlib.Order.LeftRightLim") or namespace ("StieltjesFunction") listing; add `name` (≤50 matches) or `detail=True` (≤100) to include types/values.
    - `source`:
      - Problem ID ("erdos:90", "imo:2024:2"): compact summary by default (counts/flags for `prior_art`, `palomar`, `upstream_pr`, `upstream_formal_proof`, `public_proofs*`, `work_proof`). Pass `name="<tail>"` for one row's full details (doc, statement, definitions, links) instead of `detail=True`.
      - Memo / External catalog: `"memo"` / `"memo:<Topic>"` (verified memo entries + `layout`), `"catalog"` / `"catalog:<Topic>"` (read-only external Apache-2.0/MIT catalog, unverified; filter with `name`, page with `limit`/`offset`).
      - Targets (unproven `research solved`): `"erdos:unproven[:N[..M]]"`, `"memo:targets[:Topic][:N[..M]]"`.
    - `goal`: closed Lean proposition (`opens`, `mode`: auto/type/lexical); unifies conclusion (`hint`, `new_goals`).
    - `limit` (default 10), `offset`, `detail` (bool `True`/`False`, not a string; full text/links, keep `False` by default).
    Mathlib itself is not indexed; use `exact?` / Loogle for Mathlib lemmas."""
    if proved_only and unproven_only:
        return finish({"ok": False, "error": "cannot set both proved_only and unproven_only"})
    unproven_spec = targets.parse_unproven_source(source) if source else None
    memo_target_spec = targets.parse_memo_targets_source(source) if source else None
    paged_source = bool(source and not module and source not in ("memo", "catalog"))
    if offset < 0 or (offset and not paged_source):
        return finish({"ok": False, "error": "offset must be nonnegative and is only used for source listings"})
    if module:
        return finish(await module_listing(module, name, detail))
    if unproven_spec is not None:
        if proved_only:
            return finish({"ok": False, "error": "proved_only cannot be used with erdos:unproven"})
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(await targets.unproven_listing(
            nl_index, lean, unproven_spec, categories, external_proofs, prior_art,
            source, limit, offset=offset, name=name, detail=detail, category=category,
            source_roots=source_roots))
    if memo_target_spec is not None:
        if proved_only:
            return finish({"ok": False, "error": "proved_only cannot be used with memo:targets"})
        if "memo" not in source_roots:
            return finish({"ok": False, "error": "memo corpus is not served"})
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(await targets.memo_targets(
            nl_index, lean, source_roots["memo"], memo_target_spec, categories, external_proofs, prior_art,
            source, limit, offset=offset, name=name, detail=detail, category=category,
            source_roots=source_roots))
    if source and (source == "catalog" or source.startswith("catalog:")):
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        return finish(catalog_index.listing(source, limit=limit, name=name, detail=detail, offset=offset))
    if source and (source == "memo" or source.startswith("memo:")) and "memo" in source_roots:
        if not 1 <= limit <= 200:
            return finish({"ok": False, "error": "limit between 1 and 200 for source search"})
        if nl_index.served_docs is None and hasattr(nl_index, "try_load_cache"):
            nl_index.try_load_cache()
        elif hasattr(nl_index, "try_refresh_memo"):
            nl_index.try_refresh_memo()
        return finish(await memo.listing(lean, source_roots["memo"], source, limit, proved_only, offset,
                                         name=name, detail=detail, served_docs=nl_index.served_docs))
    if source and not (source == "memo" or source.startswith("memo:")):
        r = finish(await source_search(source, limit, proved_only, name, detail or bool(name), offset=offset))
        return r if detail or name else compact_source(r)
    return finish(await search_inner(goal, source, query, opens, limit, mode, proved_only, name, offset, imports,
                                     detail, category=category, unproven_only=unproven_only))


BRIEF_KEYS = ("name", "id", "corpus", "module", "role", "status", "trust", "axioms", "sources")


def _lean_busy(srv) -> bool:
    fn = getattr(srv, "is_busy", None)
    if callable(fn):
        return bool(fn())
    warming = getattr(srv, "warming", None)
    lock = getattr(srv, "lock", None)
    proc = getattr(srv, "proc", None)
    autowarm = getattr(srv, "autowarm", False)
    stamp_fn = getattr(srv, "_stamp", None)
    stale = callable(stamp_fn) and hasattr(srv, "version") and stamp_fn() != srv.version
    return bool(
        (warming is not None and not warming.done())
        or (lock is not None and lock.locked())
        or (autowarm and (proc is None or proc.returncode is not None))
        or stale
    )


def _lean_name(parts) -> str:
    if isinstance(parts, str):
        return parts
    out = []
    for c in parts:
        s = str(c).strip("«»")
        if s and not (s[0].isalpha() or s[0] == "_"):
            out.append(f"«{s}»")
        else:
            out.append(s)
    return ".".join(out)


def _source_from_served(source: str) -> dict | None:
    docs = getattr(nl_index, "served_docs", None)
    if docs is None and hasattr(nl_index, "try_load_cache"):
        nl_index.try_load_cache()
        docs = getattr(nl_index, "served_docs", None)
    if docs is None:
        return None
    stamp_fn = getattr(lean, "_stamp", None)
    if callable(stamp_fn) and nl_index.served_version != stamp_fn():
        return None
    if source in nl_index.denied:
        return {"ok": True, "statements": []}
    rows = [{k: d[k] for k in BRIEF_KEYS if k in d}
            for d in docs if source in (d.get("sources") or ())]
    return {"ok": True, "statements": rows}


def _source_from_corpus_files(source: str) -> dict | None:
    if source in nl_index.denied:
        return {"ok": True, "statements": []}
    if not corpus_specs:
        return None
    docs = getattr(nl_index, "served_docs", None)
    if docs is None and hasattr(nl_index, "try_load_cache"):
        nl_index.try_load_cache()
        docs = getattr(nl_index, "served_docs", None)
    served_by_key = (
        {(d["name"], d.get("id")): d for d in docs if isinstance(d, dict) and d.get("name") and d.get("id")}
        if docs else {}
    )
    rows: list[dict] = []
    for corpus_name, keys_path, sources_path, _root in corpus_specs:
        if not (os.path.exists(keys_path) and os.path.exists(sources_path)):
            continue
        matched: list[tuple[str, str, list[str]]] = []
        with open(sources_path, encoding="utf-8") as sf:
            for line in sf:
                if not line.startswith("{"):
                    continue
                t = json.loads(line)
                sids = [s["id"] for s in (t.get("sources") or []) if isinstance(s, dict) and s.get("id")]
                if source not in sids:
                    continue
                n = _lean_name(t["n"])
                if n in excluded_names:
                    continue
                matched.append((n, t.get("role", "unknown"), sids))
        if not matched:
            continue
        want_names = {n for n, _, _ in matched}
        keys_by_name: dict[str, tuple[str, str]] = {}
        with open(keys_path, encoding="utf-8") as kf:
            for line in kf:
                if not line.startswith("{"):
                    continue
                k = json.loads(line)
                if not k.get("h0"):
                    continue
                n = _lean_name(k["n"])
                if n in want_names:
                    mod = _lean_name(k.get("mod") or [])
                    keys_by_name[n] = ("v0:stmt:" + k["h0"].rsplit(":", 1)[-1], mod)
        for n, role, sids in matched:
            if n not in keys_by_name:
                continue
            sid, mod = keys_by_name[n]
            row = {
                "name": n, "id": sid, "corpus": corpus_name, "module": mod,
                "role": role, "status": "unknown", "trust": "unknown", "sources": sids,
            }
            if (sd := served_by_key.get((n, sid))):
                for k in ("status", "trust", "axioms"):
                    if k in sd:
                        row[k] = sd[k]
            rows.append(row)
    out: dict = {"ok": True, "statements": rows}
    if any(r.get("status") == "unknown" for r in rows):
        out["note"] = "Lean server is restarting; axioms/status omitted (corpus index used)"
    return out


async def source_search(source: str, limit: int, proved_only: bool, name: str | None, detail: bool,
                        offset: int = 0) -> dict:
    """`search(source=…)`, with `name`: only the rows whose name is it or ends with it (or, if
    none does, contains it)."""
    if not 1 <= limit <= 200:
        return {"ok": False, "error": "limit between 1 and 200 for source search"}
    r = _source_from_served(source)
    if r is None and _lean_busy(lean):
        cand = _source_from_corpus_files(source)
        if cand is not None and (
            not proved_only or all(s.get("status") != "unknown" for s in cand.get("statements") or [])
        ):
            r = cand
    if r is None:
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
    r = limit_source(r, source, limit, proved_only, offset=offset)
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


def _filter_module_decls(modules: dict[str, list[str]], word_sets: list[list[str]], cap: int) -> tuple[int, int, dict]:
    total, shown, out = 0, 0, {}
    for m, names in modules.items():
        keep = sorted(
            n for n in names
            if not GENERATED.search(n) and any(all(w in n.lower() for w in ws) for ws in word_sets)
        )
        total += len(keep)
        if keep and shown < cap:
            out[m] = keep[:cap - shown]
            shown += len(out[m])
    return total, shown, out


def _module_rename_alternatives(words: str) -> tuple[list[list[str]], list[dict]]:
    """Expand a `module_listing` filter via `renames` when the old Mathlib name returned 0 hits."""
    whole = words.strip().replace(" ", ".")
    moved = renames.lookup(whole, ignore_case=True) if whole else []
    if moved:
        word_sets: list[list[str]] = []
        seen: set[tuple[str, ...]] = set()
        used = []
        for t in moved:
            if not t.get("new"):
                continue
            used.append({"old": t["old"], "new": t["new"][0], "since": t.get("since")})
            for n in t["new"]:
                ws = name_words(n.rsplit(".", 1)[-1])
                if ws and tuple(ws) not in seen:
                    seen.add(tuple(ws))
                    word_sets.append(ws)
        return word_sets, used
    tokens = words.split()
    if len(tokens) < 2:
        return [], []
    combos: list[list[str]] = [[]]
    used = []
    for tok in tokens:
        ts = renames.lookup(tok, ignore_case=True)
        if ts and ts[0].get("new"):
            t = ts[0]
            used.append({"old": t["old"], "new": t["new"][0], "since": t.get("since")})
            opts = []
            seen_opt: set[tuple[str, ...]] = set()
            for row in ts:
                for n in row.get("new", []):
                    ws = name_words(n.rsplit(".", 1)[-1])
                    if ws and tuple(ws) not in seen_opt:
                        seen_opt.add(tuple(ws))
                        opts.append(ws)
        else:
            ws = name_words(tok)
            opts = [ws] if ws else [[]]
        combos = [c + opt for c in combos for opt in opts][:16]
    if not used:
        return [], []
    return [c for c in combos if c], used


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
    total, shown, out = _filter_module_decls(r["modules"], [want], cap)
    used_renames: list[dict] = []
    if total == 0 and words:
        alts, used_renames = _module_rename_alternatives(words)
        if alts:
            total, shown, out = _filter_module_decls(r["modules"], alts, cap)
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
    if used_renames:
        msgs = [f"{u['old']} → {u['new']}" + (f" (since {u['since']})" if u.get("since") else "")
                for u in used_renames]
        res["note_renamed"] = (
            f"Mathlib renamed {'; '.join(msgs)}; "
            + ("showing matches for the new name" if total > 0
               else "no matches for the new name in this module (try search(name=...) without module)")
        )
    if total > shown:
        res["note"] = (f"first {shown} of {total}" + (" (with types)" if with_types else "")
                       + "; give `name` words to narrow")
    elif want and shown > MODULE_TYPE_LIMIT and not detail:
        res["note_types"] = (f"{total} matches (>{MODULE_TYPE_LIMIT}); narrow `name` to ≤{MODULE_TYPE_LIMIT} "
                             "or pass `detail=True` for types")
    elif not want and not detail and total > 0:
        res["hint"] = "pass `name` or `detail=True` for types"
    elif total == 0 and words and len(words.split()) >= 2:
        res["hint"] = ("`name` filters with AND matching across space-separated tokens; "
                       "to look up multiple lemmas at once, make parallel `search` calls (one per lemma).")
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
        results = (old + first + rest)[:min(limit, 20)]
        out_res: dict = {"ok": True, "results": results}
        if not results and len(name.split()) >= 2:
            out_res["hint"] = (
                "`search(name=...)` uses AND matching across space-separated tokens for one constant; "
                "to look up multiple lemmas at once, make parallel `search(name=...)` calls (one per lemma)."
            )
        return out_res
    if source:
        if not 1 <= limit <= 200:
            return {"ok": False, "error": "limit between 1 and 200 for source search"}
        if (source == "memo" or source.startswith("memo:")) and "memo" in source_roots:
            return await memo.listing(lean, source_roots["memo"], source, limit, proved_only, offset)
        return await source_search(source, limit, proved_only, None, True, offset=offset)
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
            res = await nl_index.search(lean, query, limit, proved_only, **options)
            out: dict = {"ok": True, "results": res}
            if any(r.get("corpus") == "mathlib" and r.get("trust") == "unknown" for r in res):
                out["note"] = "Lean server is restarting; Mathlib types/axioms omitted for uncached results"
            if category is None and not unproven_only:
                ext_hits = catalog_index.search(query, limit=min(3, limit))
                if ext_hits:
                    out["external_catalog"] = ext_hits
            return out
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
    """Fetch a stored statement or environment constant by `id_or_name` (ID `"v0:stmt:…"` or Lean name):
    type, status, axioms, role, sources, and for any environment constant (Mathlib included) its whole type,
    axioms, module, and definition source text (how it is stated, e.g. the direction of an inequality).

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


def limit_source(r: dict, source: str, limit: int, proved_only: bool, offset: int = 0) -> dict:
    """Keep `rows[offset:offset + limit]` of a source search: those whose first source is `source`
    (the problem's own file) before those that only cite it, in declaration order otherwise.
    `total` says how many there were; when truncated, `next_offset` and `hint` say how to page.
    The limit used to be ignored, so `erdos:30` returned 44 statements (dogfood friction,
    2026-12-02), and `offset` used to be rejected on problem IDs (Erdős 91 Plan 1)."""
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
    end = offset + limit
    page = rows[offset:end]
    r["statements"], sets = compact_source_rows(page, source)
    if sets:
        r["axiom_sets"] = sets
    if end < len(rows):
        r["next_offset"] = end
        r["hint"] = (
            f"showing {offset + 1}..{end} of {len(rows)}; pass limit={min(len(rows), 200)} for all, "
            f"offset={end} for next page, or name=<statement> for one row"
        )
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


async def suggest_names(r: dict, file: str | None = None, own: list[str] | None = None, ask=None) -> None:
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
    found = await (ask or lean.request)(req)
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


async def explain_not_function(r: dict, ask=None) -> None:
    """A term applied as a function whose type is a structure or class (`G.loopless v`, where
    `loopless : Std.Irrefl G.Adj` after a Mathlib change): the API of that type, whose fields are
    what to apply (`Std.Irrefl.irrefl`; dogfood/log/2026-12-11-erdos79-minimal.md friction 4)."""
    send = ask or lean.request
    for m in r.get("messages", []):
        if m.get("severity") != "error" or m.get("did_you_mean"):
            continue
        mm = NOT_FUNCTION.match(m.get("text", ""))
        if not mm or "." not in mm.group(2) and not mm.group(2)[:1].isupper():
            continue
        head = mm.group(2)
        listed = await send({"op": "module_decls", "module": head})
        members = [] if not isinstance(listed, dict) or listed.get("kind") != "namespace" else \
            [head + "." + n for ns in listed["modules"].values() for n in ns]
        members = [n for n in members if not re.search(r"\.(?:mk|rec|casesOn|recOn|noConfusion\w*|ext_iff|"
                                                       r"mk\.inj\w*|ctorIdx|\w*_def)$", n)][:8]
        if not members:
            continue
        brief = await send({"op": "decl_brief", "names": members})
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
        elif (projs := terms.unreduced_proj_match(pat, target)):
            # `(n, a).1` after `Finset.sum_finset_product` kept `a` syntactically in `g (n, a).1`,
            # blocking `rw [← mul_sum]` while `note_higher_order` blamed `?f` (89 2b-3)
            m["unreduced_projections"] = projs[:4]
            m["note_unreduced_proj"] = (
                "the pattern matches after reducing pair projection(s) in the target ("
                + ", ".join(f"`{p}`" for p in projs[:3])
                + "); run `dsimp only` before `rw`")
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
    if "made no progress" in text and (smi := m.get("simp_missing_instances")):
        parts = [f"`{e['lemma']}` needs " + ", ".join(f"`{i}`" for i in e.get("missing_instances", []))
                 for e in smi[:3] if e.get("missing_instances")]
        if parts:
            m["note_simp_instances"] = (
                "a lemma in `simp` matched the target but failed to synthesize typeclass instance(s): "
                + "; ".join(parts)
                + ". Add the missing instance(s) to the context (e.g. `haveI` / `[...]` / "
                "`subsingleton_or_nontrivial`)")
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


async def note_ambiguous(r: dict, source: str, ask=None) -> None:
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
    send = ask or lean.request
    found = await send({"op": "decl_brief", "names": sorted(names)})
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
    await ambiguous_variants(r, ask=send)


# `open Finset Filter`: `prod_le_prod` meant `Filter.prod_le_prod` and the ordered-monoid
# `Finset.prod_le_prod`; the nonnegative real version the proof needed had been renamed
# `Finset.prod_le_prod₀`, which neither the ambiguity nor a name search showed
# (dogfood/log/2026-12-11-erdos82-upper.md friction 10). Same suffixes as a misapplied constant.
async def ambiguous_variants(r: dict, ask=None) -> None:
    """Add `variants` (the same name with `₀`/`'`, with types) to each `ambiguous` entry."""
    entries = [a for m in r.get("messages") or [] for a in m.get("ambiguous") or []]
    want = {v for a in entries for c in a["means"] for v in
            (c["name"] + s for s in VARIANT_SUFFIXES)}
    if not want:
        return
    found = await (ask or lean.request)({"op": "decl_brief", "names": sorted(want)})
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


_STD_MODULE_PREFIXES = ("Mathlib.", "Init.", "Std.", "Lean.", "Batteries.")
_STD_MODULE_ROOTS = {"Mathlib", "Init", "Std", "Lean", "Batteries"}
_MAX_MISSING_IMPORTS = 15
_MAX_MISSING_IMPORT_USES = 3
_MAX_NON_STD_INSTANCES = 15
_MAX_STD_INSTANCES = 2
_MAX_INSTANCE_TYPE_LEN = 160
_MAX_INSTANCE_LIST_LEN = 3


def _is_std_module(mod: str) -> bool:
    return mod in _STD_MODULE_ROOTS or mod.startswith(_STD_MODULE_PREFIXES)


def _cap_list(items: list[str], limit: int) -> tuple[list[str], int]:
    if len(items) <= limit:
        return items, 0
    return items[:limit], len(items) - limit


def _compact_instance(v: dict) -> dict:
    out: dict = {"name": v["name"], "module": v["module"]}
    if (t := v.get("type")):
        out["type"] = t if len(t) <= _MAX_INSTANCE_TYPE_LEN else t[: _MAX_INSTANCE_TYPE_LEN - 3] + "..."
    if (instead := v.get("instead")):
        kept, more = _cap_list(list(instead), _MAX_INSTANCE_LIST_LEN)
        out["instead"] = kept
        if more:
            out["instead_more"] = more
    used_by, more = _cap_list(sorted(v["used_by"]), _MAX_INSTANCE_LIST_LEN)
    out["used_by"] = used_by
    if more:
        out["used_by_more"] = more
    return out


def missing_imports(r: dict, only: list[str] | None,
                    extra_decls: list[str] | None = None) -> None:
    """With `check(imports=…)`, `uses_outside_imports` is judged against those modules: report it
    as the imports to add (`missing_imports`: module → constants), for the declarations in `only`
    (and their `included_private` helpers / local definitions) when given. Implicit typeclass
    instances from excluded modules are also surfaced in `missing_instances` (Erdős 91 Finish #5),
    prioritizing non-Mathlib/core modules and bounding response size (Fix Cycle 36).
    Not a `verify` warning, so no `note_outside`."""
    rows = r.pop("uses_outside_imports", None) or []
    if only:
        names = set(only) | set(extra_decls or [])
        rows = [x for x in rows if x.get("decl") in names or x.get("decl", "").rsplit(".", 1)[-1] in names]
    by_module: dict[str, list[str]] = {}
    insts: dict[str, dict] = {}
    for x in rows:
        by_module.setdefault(x["module"], []).append(x["name"])
        if x.get("instance"):
            entry = insts.setdefault(x["name"], {
                "name": x["name"], "module": x["module"],
                **({"type": x["type"]} if x.get("type") else {}),
                **({"instead": x["instead"]} if x.get("instead") else {}),
                "used_by": [],
            })
            if x.get("decl") and x["decl"] not in entry["used_by"]:
                entry["used_by"].append(x["decl"])

    ranked_modules = sorted(
        ((m, sorted(set(ns))) for m, ns in by_module.items()),
        key=lambda item: (1 if _is_std_module(item[0]) else 0, -len(item[1]), item[0]),
    )
    kept_modules = ranked_modules[:_MAX_MISSING_IMPORTS]
    missing_imp_entries = []
    for m, ns in kept_modules:
        uses, more = _cap_list(ns, _MAX_MISSING_IMPORT_USES)
        entry: dict = {"module": m, "uses": uses}
        if more:
            entry["uses_more"] = more
        missing_imp_entries.append(entry)
    r["missing_imports"] = missing_imp_entries
    if len(ranked_modules) > _MAX_MISSING_IMPORTS:
        r["missing_imports_omitted"] = len(ranked_modules) - _MAX_MISSING_IMPORTS

    if insts:
        non_std = [v for _, v in sorted(insts.items()) if not _is_std_module(v["module"])]
        std = sorted(
            (v for v in insts.values() if _is_std_module(v["module"])),
            key=lambda v: (-len(v["used_by"]), v["name"]),
        )
        kept_insts = non_std[:_MAX_NON_STD_INSTANCES] if non_std else std[:_MAX_STD_INSTANCES]
        omitted_insts = len(insts) - len(kept_insts)
        r["missing_instances"] = [_compact_instance(v) for v in kept_insts]
        if omitted_insts > 0:
            r["missing_instances_omitted"] = omitted_insts
        note = (
            "declarations rely on implicit typeclass instance(s) from modules outside `imports`: "
            "without those imports, typeclass synthesis will fail unless you add the import or "
            "provide the instance locally (e.g. `have : <type> := ...`)"
        )
        if omitted_insts > 0:
            note += f" ({omitted_insts} standard/excess instance(s) omitted; add `missing_imports` first)"
        r["note_missing_instances"] = note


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
                           "`open scoped Classical in` before each moved declaration (before any `/-- ... -/` "
                           "docstring, never between `/-- ... -/` and `theorem`), or use `classical` inside the proof")


MEMO_DIR = str(Path(REPO_ROOT) / "dogfood" / "Memo")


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


def _has_lean_imports(src: str) -> bool:
    """True if `src` has at least one Lean `import` command in its header."""
    i, n = 0, len(src)
    while i < n:
        if src[i].isspace():
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/-", i) and not src.startswith("/-!", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif re.match(r"prelude(?:\s|$)", src[i:]):
            i += 7
        else:
            return bool(re.match(r"import(?:\s|$)", src[i:]))
    return False


def _split_lean_header(src: str) -> tuple[list[str], int, str]:
    """Split `src` at the end of its Lean `import` header into `(imports, header_line_count, body)`."""
    imports: list[str] = []
    i, n = 0, len(src)
    last_end = 0
    import_re = re.compile(r"(?:(?:public|meta)\s+)*import(?:\s+all)?\s+((?:«[^»]*»|[^\s;])+)")
    while i < n:
        if src[i].isspace():
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j + 1
        elif src.startswith("/-", i) and not src.startswith("/-!", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif m := re.match(r"prelude(?:\s|$)", src[i:]):
            i += m.end()
            last_end = i
        elif m := import_re.match(src[i:]):
            mod = m.group(1)
            for comment in ("--", "/-"):
                if comment in mod:
                    mod = mod.split(comment, 1)[0]
            if mod and mod not in imports:
                imports.append(mod)
            i += m.end()
            last_end = i
        else:
            break
    if not imports and last_end == 0:
        return [], 0, src
    j = src.rfind("\n", last_end, i)
    if j >= 0:
        split_at = j + 1
    else:
        nl = src.find("\n", last_end)
        split_at = n if nl < 0 else nl + 1
    return imports, src[:split_at].count("\n"), src[split_at:]


def _parse_lean_imports(src: str) -> list[str]:
    """Extract module names from the Lean header `import` statements of `src`."""
    return _split_lean_header(src)[0]


def _memo_source_dir() -> Path:
    if "memo" in source_roots:
        return Path(source_roots["memo"]) / "AquiferMemo"
    return Path(MEMO_DIR)


def _memo_file_for_module(mod: str, memo_dir: Path) -> Path | None:
    if not mod.startswith("AquiferMemo."):
        return None
    p = memo_dir / Path(*mod.split(".")[1:]).with_suffix(".lean")
    return p if p.is_file() else None


def _memo_overlay_status(mod: str, lean_path: Path, project: Path) -> tuple[bool, bool]:
    """Return `(in_served_env, needs_overlay)` for a local `AquiferMemo.*` module."""
    rel = Path(*mod.split("."))
    olean = project / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
    if not olean.is_file():
        return False, True
    umbrella = project / "AquiferMemo.lean"
    if umbrella.is_file():
        text = umbrella.read_text(encoding="utf-8", errors="ignore")
        if not re.search(rf"\bimport\s+{re.escape(mod)}\b", text):
            return False, True
    try:
        stale = lean_path.stat().st_mtime_ns > olean.stat().st_mtime_ns
    except OSError:
        stale = False
    return True, stale


def _close_open_scopes(open_at_end: list[str]) -> list[str]:
    closers = []
    for entry in reversed(open_at_end):
        head = re.sub(r"\s*\(line \d+\)$", "", entry).strip()
        parts = head.split(None, 1)
        closers.append(f"end {parts[1]}" if len(parts) == 2 and parts[1] else "end")
    return closers


def _neutralize_module_docstrings(src: str) -> str:
    """Turn `/-!` module docstrings into plain `/- ` block comments, keeping exact line counts."""
    if "/-!" not in src:
        return src
    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            end = n if j < 0 else j + 1
            out.append(src[i:end])
            i = end
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            end = min(j + 1, n)
            out.append(src[i:end])
            i = end
        elif c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'?!»")):
            if i + 2 < n and src[i + 1] not in ("\\", "'", "\n") and src[i + 2] == "'":
                out.append(src[i : i + 3])
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append(src[i : i + 4])
                i += 4
                continue
            out.append(c)
            i += 1
        elif c == "«":
            j = src.find("»", i + 1)
            end = n if j < 0 else j + 1
            out.append(src[i:end])
            i = end
        elif src.startswith("/-", i):
            if src.startswith("/-!", i):
                out.append("/- ")
                i += 3
            else:
                out.append("/-")
                i += 2
            depth = 1
            body_start = i
            while i < n and depth:
                if src.startswith("/-", i):
                    depth += 1
                    i += 2
                elif src.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(src[body_start:i])
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _split_leading_module_doc(body: str) -> tuple[str, str]:
    """If `body` begins (after whitespace / plain comments) with a `/-! ... -/` module
    docstring, split `(leading_doc_prefix, rest)` so it stays right after imports."""
    i, n = 0, len(body)
    while i < n:
        if body[i].isspace():
            i += 1
        elif body.startswith("--", i):
            j = body.find("\n", i)
            i = n if j < 0 else j + 1
        elif body.startswith("/-", i):
            if body.startswith("/-!", i):
                depth, i = 1, i + 3
                while i < n and depth:
                    if body.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif body.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
                if depth != 0:
                    return "", body
                k = i
                while k < n and body[k] in " \t":
                    k += 1
                if k < n and body[k] == "\n":
                    split_at = k + 1
                elif k == n:
                    split_at = n
                else:
                    split_at = i
                return body[:split_at], body[split_at:]
            if body.startswith("/--", i):
                return "", body
            depth, i = 1, i + 2
            while i < n and depth:
                if body.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif body.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth != 0:
                return "", body
        else:
            return "", body
    return "", body


def _prepare_memo_overlay(
    work_sent: str,
    orig_path: Path | None,
    imports_override: list[str] | None,
    work_skipped: dict[int, str],
    work_clean_skipped: dict[int, str],
) -> dict | None:
    """If `work_sent` imports new unserved or locally modified `AquiferMemo.*` files before
    `memo_sync.py`, inline their proof-skipped bodies (using `clean_skipped`) so `check` works
    without waiting for `memo_sync.py`."""
    project_str = getattr(lean, "project", None)
    if not project_str:
        return None
    project = Path(project_str)
    memo_dir = _memo_source_dir()
    work_imports, header_lines, work_body = _split_lean_header(work_sent)
    if imports_override and not _has_lean_imports(work_sent):
        work_imports = [m.strip() for m in imports_override if m and m.strip()]
        header_lines = 0
        work_body = work_sent
    if not any(m.startswith("AquiferMemo.") for m in work_imports):
        return None

    self_mod: str | None = None
    if orig_path is not None:
        try:
            resolved_orig = orig_path.resolve()
            resolved_memo = memo_dir.resolve()
            if resolved_orig.is_relative_to(resolved_memo):
                rel = resolved_orig.relative_to(resolved_memo).with_suffix("")
                self_mod = "AquiferMemo." + ".".join(rel.parts)
        except OSError:
            pass

    graph: dict[str, dict] = {}
    queue = [m for m in work_imports if m.startswith("AquiferMemo.") and m != self_mod]
    while queue:
        mod = queue.pop(0)
        if mod in graph:
            continue
        lean_path = _memo_file_for_module(mod, memo_dir)
        if lean_path is None:
            continue
        text = lean_path.read_text(encoding="utf-8", errors="ignore")
        m_imports, m_hdr_lines, m_body = _split_lean_header(text)
        in_served, needs_overlay = _memo_overlay_status(mod, lean_path, project)
        graph[mod] = {
            "path": str(lean_path.resolve()),
            "imports": m_imports,
            "hdr_lines": m_hdr_lines,
            "body": m_body,
            "in_served": in_served,
            "needs_overlay": needs_overlay,
        }
        for im in m_imports:
            if im.startswith("AquiferMemo.") and im != self_mod and im not in graph:
                queue.append(im)

    changed = True
    while changed:
        changed = False
        for mod, info in graph.items():
            if not info["needs_overlay"] and any(
                im in graph and graph[im]["needs_overlay"] for im in info["imports"]
            ):
                info["needs_overlay"] = True
                changed = True

    overlaid_set = {mod for mod, info in graph.items() if info["needs_overlay"]}
    if not overlaid_set:
        return None

    topo_overlaid: list[str] = []
    seen_topo: set[str] = set()

    def visit(mod: str) -> None:
        if mod in seen_topo or mod not in overlaid_set:
            return
        seen_topo.add(mod)
        for im in graph[mod]["imports"]:
            visit(im)
        topo_overlaid.append(mod)

    for m in work_imports:
        visit(m)

    merged_imports: list[str] = []
    for m in work_imports:
        if m not in overlaid_set and m not in merged_imports:
            merged_imports.append(m)
    for mod in topo_overlaid:
        for im in graph[mod]["imports"]:
            if im not in overlaid_set and im not in merged_imports:
                merged_imports.append(im)

    lines_out = [f"import {m}" for m in merged_imports]
    doc_prefix, work_rest = _split_leading_module_doc(work_body)
    doc_prefix_lines = doc_prefix.count("\n")
    doc_start_line = len(lines_out) + 1
    if doc_prefix:
        doc_lines = doc_prefix[:-1].split("\n") if doc_prefix.endswith("\n") else doc_prefix.split("\n")
        lines_out.extend(doc_lines)
    doc_end_line = len(lines_out)
    memo_skipped: dict[int, str] = {}
    clean_entries: list[dict] = []
    block_map: list[tuple[int, int, str, str, int]] = []

    for mod in topo_overlaid:
        info = graph[mod]
        m_body_skipped, m_skipped, _, _, m_clean = partial.skip_proofs_detailed(info["body"], [])
        m_layout = memo.layout(m_body_skipped)
        closing_lines = _close_open_scopes(m_layout["open_at_end"]) if m_layout.get("open_at_end") else []
        lines_out.append("section")
        body_start = len(lines_out) + 1
        lines_out.extend(_neutralize_module_docstrings(m_body_skipped).split("\n"))
        body_end = len(lines_out)
        lines_out.extend(closing_lines)
        lines_out.append("end")
        block_map.append((body_start, body_end, mod, info["path"], info["hdr_lines"] + 1))
        off = body_start - 1
        for ln, nm in m_skipped.items():
            memo_skipped[ln + off] = nm
        for ln, nm in m_clean.items():
            clean_entries.append({"line": ln + off, "name": nm})

    prefix_lines = len(lines_out)
    work_off = prefix_lines - (header_lines + doc_prefix_lines)
    combined = ("\n".join(lines_out) + "\n" + work_rest) if lines_out else work_rest
    work_skipped_combined = {ln + work_off: nm for ln, nm in work_skipped.items()}
    for ln, nm in work_clean_skipped.items():
        clean_entries.append({"line": ln + work_off, "name": nm})
    clash_modules = [mod for mod in topo_overlaid if graph[mod]["in_served"]]
    return {
        "combined": combined,
        "prefix_lines": prefix_lines,
        "header_lines": header_lines,
        "doc_prefix_lines": doc_prefix_lines,
        "doc_start_line": doc_start_line,
        "doc_end_line": doc_end_line,
        "block_map": block_map,
        "memo_skipped": memo_skipped,
        "work_skipped": work_skipped_combined,
        "clean_entries": clean_entries,
        "overlaid_mods": topo_overlaid,
        "clash_modules": clash_modules,
        "merged_imports": merged_imports,
    }


def _strip_overlay_results(r: dict, overlay: dict) -> None:
    """Drop skipped warnings/goals and overlaid memo decls before shifting lines back to `work_file`."""
    prefix_lines = overlay["prefix_lines"]
    memo_skipped = overlay["memo_skipped"]
    if memo_skipped:
        tmp = {k: v for k, v in r.items() if k in ("messages", "open_goals", "suggestions")}
        partial.drop_skipped(tmp, memo_skipped, overlay["combined"])
        for k, v in tmp.items():
            r[k] = v
    if isinstance(r.get("decls"), list):
        memo_names = set(memo_skipped.values())
        kept_decls = []
        for d in r["decls"]:
            if isinstance(d, dict) and d.get("line", prefix_lines + 1) <= prefix_lines:
                if d.get("line") in memo_skipped or d.get("trust") == "L1":
                    continue
            if isinstance(d, dict) and isinstance(d.get("skipped_deps"), list) and memo_names:
                deps = [n for n in d["skipped_deps"] if not any(n == s or n.endswith("." + s) for s in memo_names)]
                if deps:
                    d["skipped_deps"] = deps
                else:
                    d.pop("skipped_deps", None)
            kept_decls.append(d)
        r["decls"] = kept_decls


def _remap_overlay_lines(obj, overlay: dict) -> None:
    """Map combined-buffer line numbers back to `work_file` (or the overlaid memo file)."""
    prefix_lines = overlay["prefix_lines"]
    header_lines = overlay["header_lines"]
    doc_prefix_lines = overlay.get("doc_prefix_lines", 0)
    doc_start_line = overlay.get("doc_start_line", 1)
    doc_end_line = overlay.get("doc_end_line", 0)
    block_map = overlay["block_map"]

    def map_line(v: int) -> tuple[int, tuple[str, str] | None]:
        if v > prefix_lines:
            return max(1, v - prefix_lines + header_lines + doc_prefix_lines), None
        if doc_start_line <= v <= doc_end_line:
            return max(1, (v - doc_start_line) + header_lines + 1), None
        for b_start, b_end, mod, m_path, m_body_start in block_map:
            if b_start <= v <= b_end:
                return (v - b_start) + m_body_start, (mod, m_path)
        return 1, None

    def walk(node, msg_dict: dict | None = None) -> None:
        if isinstance(node, list):
            for item in node:
                walk(item, None)
        elif isinstance(node, dict):
            cur_msg = node if "severity" in node and "text" in node else msg_dict
            for k, v in list(node.items()):
                if k in ("line", "command_line") and isinstance(v, int) and not isinstance(v, bool):
                    new_v, memo_hit = map_line(v)
                    node[k] = new_v
                    if memo_hit and cur_msg is not None and k == "line":
                        cur_msg.setdefault("module", memo_hit[0])
                        cur_msg.setdefault("memo_file", memo_hit[1])
                else:
                    walk(v, cur_msg)

    walk(obj)


_known_served_files: dict[str, tuple[str, ...]] = {}


def _served_module_for_path(path: Path | None) -> str | None:
    """If `path` is a `.lean` file built into one of `lean.served_modules`, return its module name."""
    if path is None or not hasattr(lean, "served_modules") or not getattr(lean, "project", None):
        return None
    try:
        resolved = path.resolve()
        if not resolved.is_file():
            return None
        project = Path(lean.project)
        olean_root = project / ".lake" / "build" / "lib" / "lean"
        for root in lean.served_modules:
            rel_root = Path(*root.split("."))
            root_lean = project / f"{rel_root}.lean"
            if root_lean.is_file() and resolved == root_lean.resolve():
                if (olean_root / f"{rel_root}.olean").is_file():
                    return root
            root_dir = project / rel_root
            if not root_dir.exists():
                continue
            resolved_dir = root_dir.resolve()
            if not resolved.is_relative_to(resolved_dir):
                continue
            rel = resolved.relative_to(resolved_dir).with_suffix("")
            mod = ".".join([root, *rel.parts])
            if not (olean_root / f"{rel_root / rel}.olean").is_file():
                continue
            if root_lean.is_file():
                text = root_lean.read_text(encoding="utf-8", errors="ignore")
                if re.search(rf"\bimport\s+{re.escape(mod)}\b", text):
                    return mod
    except OSError:
        return None
    return None


def _shift_lines(obj, offset: int) -> None:
    """Subtract `offset` from Lean line numbers when `import` lines were prepended."""
    if offset <= 0:
        return
    if isinstance(obj, list):
        for item in obj:
            _shift_lines(item, offset)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("line", "command_line") and isinstance(v, int) and not isinstance(v, bool):
                obj[k] = max(1, v - offset)
            else:
                _shift_lines(v, offset)


@mcp.tool(structured_output=False)
async def check(file: str, suggest: bool = True, details: bool = False,
                only: list[str] | None = None, imports: list[str] | None = None) -> dict:
    """Elaborate a Lean file (`file`: source text or absolute `.lean` path) against the resident served environment.

    Returns `passed`, `messages` (errors/warnings enriched with actionable diagnostics such as `did_you_mean`, `deprecated`, `differs`, `signatures`, `library_fixes`, `heartbeat_profile`, `note_*`), `sorry_decls`, `decl_counts`, and `style_warnings`.
    - `only`: declaration names whose proofs to elaborate (other theorems' proofs are skipped as `sorry`; keeps line numbers; use on long files to stay under the ~60s timeout).
    - `imports`: override file imports (e.g. a memo file's `layout.imports`) to report `missing_imports`, `opens_in_effect`, and `local_definitions` before moving lemmas.
    - `suggest`: attach goal `suggestions` (`proof_checked` kernel hints) and `related_by_meaning` for open `sorry`s (default True; set False when not needed to keep output smaller).
    - `details`: list all L1 declarations and full warnings (default False).
    Run `verify` at the end for a standalone compile and axiom audit."""
    enabled = suggest and os.environ.get("AQUIFER_CHECK_SUGGESTIONS", "on") != "off"
    by_meaning = enabled and os.environ.get("AQUIFER_NL_SEARCH") != "off" and \
        os.environ.get("AQUIFER_CHECK_NL_SUGGESTIONS", "on") != "off"
    orig_path = _lean_path(file)
    file, error = lean_source(file)
    if error:
        return error
    skipped, unknown, included_private, clean_skipped = {}, [], [], {}
    sent = file
    if only:
        sent, skipped, unknown, included_private, clean_skipped = partial.skip_proofs_detailed(file, only)
    body_sent = sent
    overlay = _prepare_memo_overlay(sent, orig_path, imports, skipped, clean_skipped)
    import_offset = 0
    if overlay is not None:
        sent = overlay["combined"]
        clean_entries = overlay["clean_entries"] or None
    else:
        if imports and not _has_lean_imports(sent):
            import_lines = [f"import {m.strip()}" for m in imports if m and m.strip()]
            if import_lines:
                sent = "\n".join(import_lines) + "\n" + sent
                import_offset = len(import_lines)
        clean_entries = (
            [{"line": ln + import_offset, "name": nm} for ln, nm in clean_skipped.items()]
            if clean_skipped else None
        )
    req = {"op": "check", "file": sent, "suggest": enabled, "goal_text": by_meaning}
    if imports is not None:
        req["reach_imports"] = list(overlay["merged_imports"]) if overlay is not None else list(imports)
    if clean_entries:
        req["clean_skipped"] = clean_entries

    resolved_key = str(orig_path.resolve()) if orig_path and orig_path.exists() else None
    pre_clashes: tuple[str, ...] | None = None
    if served_mod := _served_module_for_path(orig_path):
        pre_clashes = (served_mod,)
    elif resolved_key and resolved_key in _known_served_files:
        pre_clashes = _known_served_files[resolved_key]
    elif overlay is not None and overlay["clash_modules"]:
        pre_clashes = tuple(overlay["clash_modules"])

    async def run_own_imports(clash_list: list[str]) -> dict:
        if hasattr(lean, "request_own_imports"):
            own_req = {"op": "check", "file": sent, "suggest": False, "goal_text": False}
            if imports is not None:
                own_req["reach_imports"] = list(overlay["merged_imports"]) if overlay is not None else list(imports)
            if clean_entries:
                own_req["clean_skipped"] = clean_entries
            own_mods = [".".join(c.strip("«»") for c in m.split(".")) for m in _parse_lean_imports(sent)]
            res = await lean.request_own_imports(own_req, own_mods, tuple(clash_list))
            if not (isinstance(res, dict) and res.get("exit_early")):
                return res
        async with lean.lock:
            await lean.stop()
            return await compile_messages(lean.project, sent)

    def adjust_result(res: dict) -> None:
        if overlay is not None:
            if res.get("ok"):
                _strip_overlay_results(res, overlay)
            _remap_overlay_lines(res, overlay)
        elif import_offset:
            _shift_lines(res, import_offset)

    used_own_imports = False
    clashes: list[str] = []
    if pre_clashes is not None:
        clashes = list(pre_clashes)
        r = await run_own_imports(clashes)
        used_own_imports = True
    else:
        r = await lean.request(req)
    if isinstance(r, dict):
        adjust_result(r)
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
    if isinstance(r, dict) and not r.get("ok"):
        return finish(r)
    if isinstance(r, dict) and not used_own_imports and redeclares_served(r):
        # The file is (a version of) a module the resident environment already loads, e.g. a
        # memo file after `memo_sync.py`: every declaration "has already been declared". Elaborate
        # against a persistent worker with only its own imports instead (fast across repeat checks).
        clashes = sorted({o.get("module") for m in r["messages"] for o in m.get("outside_imports", [])} - {None})
        if resolved_key and clashes:
            _known_served_files[resolved_key] = tuple(clashes)
        r = await run_own_imports(clashes)
        used_own_imports = True
        if isinstance(r, dict):
            adjust_result(r)
        if isinstance(r, dict) and not r.get("ok"):
            return finish(r)
    if isinstance(r, dict) and used_own_imports and "decls" not in r:
        # Standalone `compile_messages` fallback (no `aquifer-serve` declarations/suggestions).
        r["environment"] = "own_imports"
        r["note"] = ("the file redeclares constants of served modules " + ", ".join(clashes) +
                     ", so it was compiled with its own imports; no suggestions or declaration audit")
        if not details:
            compact_messages(r, file)
        return finish(r)
    if isinstance(r, dict) and imports is not None:
        local_defs = [d["name"] for d in memo.local_definitions(file, list(only) + included_private)] if only else []
        missing_imports(r, only, included_private + local_defs)
        opens_in_effect(r, file, only)
    if isinstance(r, dict) and only:
        partial.drop_skipped(r, skipped, body_sent)
        if isinstance(r.get("decls"), list):
            used_skipped: set[str] = set()
            for d in r["decls"]:
                if isinstance(d, dict) and isinstance(d.get("skipped_deps"), list):
                    used_skipped.update(d.pop("skipped_deps"))
            if used_skipped:
                r["skipped_deps"] = sorted(used_skipped)
        r["skipped_proofs"] = len(skipped)
        if included_private:
            r["included_private"] = included_private
        if unknown:
            r["only_unknown"] = unknown  # no declaration of the file has these names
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
    ask = getattr(lean, "request_current", lean.request) if used_own_imports else lean.request
    if isinstance(r, dict) and r.get("ok") and not r.get("passed"):
        unrelated_outside(r)
        await note_ambiguous(r, file, ask=ask)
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
        await suggest_names(r, file, own, ask=ask)
        await explain_not_function(r, ask=ask)
        explain_projection_on_function(r, file)
    if isinstance(r, dict) and overlay is not None:
        r["memo_overlay"] = overlay["overlaid_mods"]
    if isinstance(r, dict) and used_own_imports:
        r["environment"] = "own_imports"
        r["note"] = (
            ("overlaid unsynced/modified memo module(s) " + ", ".join(overlay["overlaid_mods"]) +
             " against own imports; no corpus suggestions")
            if overlay is not None else
            ("the file redeclares constants of served modules " + ", ".join(clashes) +
             ", so it was checked against its own imports; no corpus suggestions")
        )
        r.pop("open_goals", None)
        return finish(r)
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
    """Standalone compile of `file` (text or absolute `.lean` path) with only its declared imports, auditing axioms of `declaration` (fully qualified name). Returns `passed`, `trust`, `axioms`, and enriched `messages`."""
    file, error = lean_source(file)
    if error:
        return error
    # Run standalone compilation without holding `lean.lock` or stopping the resident
    # `aquifer-serve`, so `check` and `search` stay responsive concurrently and afterwards
    # (dogfood/log/2026-12-17-erdos91-eight.md Finish #6).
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
        mcp._mcp_server.instructions = re.sub(r"`query=` \(plain English/formula\), ", "",
                                              mcp._mcp_server.instructions)
        mcp._mcp_server.instructions = re.sub(r" `search` with `query`.*?cannot match\.", "",
                                              mcp._mcp_server.instructions, flags=re.S)
    tool = mcp._tool_manager._tools.get("search")
    if tool:
        tool.description = re.sub(r"\n- `query`:.*?(?=\n- `(?:name|goal)`:)", "", tool.description, flags=re.S)
        tool.description = tool.description.replace("`query`, ", "")
        for p in ("query", "proved_only"):  # nor in the input schema
            tool.parameters.get("properties", {}).pop(p, None)


def describe_nl_mathlib() -> None:
    """With Mathlib's docstrings in the natural-language search, say so in the tool description."""
    tool = mcp._tool_manager._tools.get("search")
    if tool:
        tool.description = tool.description.replace(
            "Mathlib itself is not indexed; use `exact?` / Loogle for Mathlib lemmas.",
            "Mathlib lemmas are also matched by `query` (`corpus: \"mathlib\"`, including formulas); "
            "`goal` does not cover Mathlib.")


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
    p.add_argument("--external-catalog", help="read-only external lemma catalog NDJSON (ingest/external_catalog_sync.py)")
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
    corpus_specs.clear()
    excluded_names.clear()
    for name, keys, sources, root in a.corpus:
        args += ["--corpus", name, os.path.abspath(keys), os.path.abspath(sources)]
        source_roots[name] = os.path.abspath(root)
        corpus_specs.append((name, os.path.abspath(keys), os.path.abspath(sources), os.path.abspath(root)))
    for f in a.local:
        args += ["--local", os.path.abspath(f)]
    for f in a.exclude:
        args += ["--exclude", os.path.abspath(f)]
        if os.path.exists(f):
            with open(f, encoding="utf-8") as ef:
                excluded_names.update(line.strip() for line in ef if line.strip())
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
    nl_index.cache_path = (
        None if os.environ.get("AQUIFER_NL_CACHE") == "off"
        else os.path.join(os.path.dirname(os.path.abspath(a.attempts)), "nl.sqlite")
    )
    nl_index.memo_spec = next(
        ((k, s, r) for cname, k, s, r in corpus_specs if cname == "memo"),
        None,
    )
    nl_index.memo_local_path = next(
        (os.path.abspath(f) for f in a.local if os.path.basename(f) == "memo-local.ndjson"),
        None,
    )
    catalog_index.configure(getattr(a, "external_catalog", None))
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
