"""Listings of the memo corpus by topic (dogfood friction seen twice, 2026-12-02: memo lemmas were
looked up with `grep '^lemma'` instead of Aquifer, since no tool listed what a memo file holds).

`search(source="memo")` lists the topics (one per memo file); `search(source="memo:Sidon")` lists
the declarations of `AquiferMemo.Sidon` in file order: name, kind, the first sentence of the
docstring, and the type (and definition body for `def`/`abbrev`). Statuses, types and axioms come
from the resident environment (`decl_brief`). `name` filters by words; `detail=True` returns
untruncated types and values.

The topic listing also gives the file's `layout` (Erdős 65 friction, 8 times: before appending to a memo
its imports and its end were read with `head`/`tail`): the imports, and where to append — the line of
the closing `end` of the outermost namespace and what is in scope there (namespaces, sections, `open`,
`variable`), and the `header` (the lines before the first entry). The topic list gives `new_topic`,
the skeleton of a new memo file (Erdős 70 friction 8: a new topic's header was read with `head`
from another memo file, since `layout` gave only the append point)."""
import os
import re

DOC = re.compile(r"/--(.*?)-/", re.S)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?P<mods>(?:private\s+|protected\s+|noncomputable\s+)*)"
                  r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+(?P<name>[^\s:({\[]+)")
NS = re.compile(r"^(namespace|end)\s+(\S+)")
SENTENCE = re.compile(r"(?<=[.!?])\s+(?=[A-Z`$(*])")


SCOPE = re.compile(r"^(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
END = re.compile(r"^end\b\s*(\S*)\s*$")


def layout(text: str) -> dict:
    """The imports and the append point of a memo file: the last line that closes a namespace opened
    at top level, with the scopes, `open` and `variable` lines in effect just before it."""
    lines = text.split("\n")
    imports = [l.split(None, 1)[1].strip() for l in lines if l.startswith("import ")]
    stack: list[dict] = []  # {"kind", "name", "line", "open": [...], "variable": [...]}
    top_open: list[str] = []
    append = None
    for i, line in enumerate(lines):
        m = SCOPE.match(line)
        if m:
            stack.append({"kind": m.group(1), "name": m.group(2), "line": i + 1, "open": [], "variable": []})
            continue
        m = END.match(line)
        if m and stack:
            if len(stack) == 1 and stack[0]["kind"] == "namespace":
                append = {"before_line": i + 1, "closing": line.strip(),
                          "scopes": [f'{s["kind"]} {s["name"]}'.strip() for s in stack],
                          "open": top_open + stack[0]["open"], "variable": stack[0]["variable"]}
            stack.pop()
            continue
        if line.lstrip().startswith("open ") and not re.search(r"\bin\s*(?:--.*)?$", line):
            (stack[-1]["open"] if stack else top_open).append(line.strip())
        elif line.lstrip().startswith("variable ") and stack:
            stack[-1]["variable"].append(line.strip())
    out = {"imports": imports, "lines": len(lines) - (1 if lines and lines[-1] == "" else 0)}
    first = next((i for i, l in enumerate(lines) if l.startswith("/--") or DECL.match(l)), None)
    if first:
        out["header"] = "\n".join(lines[:first]).rstrip()
    if stack:  # an unclosed scope at the end of the file
        out["open_at_end"] = [f'{s["kind"]} {s["name"]} (line {s["line"]})'.strip() for s in stack]
    if append:
        out["append"] = append
        ns_parts = [s.removeprefix("namespace ").strip() for s in append["scopes"] if s.startswith("namespace ")]
        ns = ".".join(p for p in ns_parts if p)
        if ns:
            out["namespace"] = ns
        out["opens"] = list(append["open"])
    else:
        ns_parts = [s["name"] for s in stack if s["kind"] == "namespace" and s["name"]]
        if ns_parts:
            out["namespace"] = ".".join(ns_parts)
        out["opens"] = list(top_open)
    return out


NEW_TOPIC = """/-
Memo entries on <topic> (Aquifer dogfooding, <yyyy-mm>).
-/
import Mathlib

/-! <one line on what the file holds; `search(source="memo")` shows the header's first sentence> -/

namespace AquiferMemo

/-- <what the entry says, in words: it is what `search(query=…)` matches> -/
theorem <name> … := by
  …

end AquiferMemo
"""


def opens_at(text: str, names: list[str]) -> dict[str, list[str]]:
    """The `open` lines in effect at each named declaration (theorem/lemma/def …) of `text`.
    A lemma moved from a work file under `open scoped Classical` to a memo without it failed to
    find a `Decidable` instance, and `check(imports=…)` did not tell (Erdős 70 friction 5)."""
    want = set(names)
    out: dict[str, list[str]] = {}
    stack: list[list[str]] = [[]]
    for line in text.split("\n"):
        if SCOPE.match(line):
            stack.append([])
            continue
        if END.match(line):
            if len(stack) > 1:
                stack.pop()
            continue
        if line.lstrip().startswith("open ") and not re.search(r"\bin\s*(?:--.*)?$", line):
            stack[-1].append(line.strip())
            continue
        m = DECL.match(line)
        if m:
            n = m.group("name")
            hit = n if n in want else next((w for w in want if n.endswith("." + w) or w.endswith("." + n)), None)
            if hit and hit not in out:
                out[hit] = [o for scope in stack for o in scope]
    return out


def read(path: str) -> str:
    with open(path, encoding="utf-8") as f:
        return f.read()


def about(doc: str) -> str:
    """A bold title (`**…**`) and the sentence after it, or the first sentence, at most 200 chars."""
    text = " ".join(doc.split())
    title = ""
    m = re.match(r"\*\*(.+?)\*\*\s*", text)
    if m:
        title, text = m.group(1).strip(), text[m.end():]
    first = SENTENCE.split(text, 1)[0] if text else ""
    out = f"{title} {first}".strip() if title else first
    return out if len(out) <= 200 else out[:199].rstrip() + "…"


def topics(root: str) -> list[dict]:
    """The memo files under `root`/AquiferMemo with their declaration counts and header lines."""
    d = os.path.join(root, "AquiferMemo")
    out = []
    for fn in sorted(os.listdir(d)) if os.path.isdir(d) else []:
        if not fn.endswith(".lean"):
            continue
        text = read(os.path.join(d, fn))
        head = re.match(r"\s*/-(.*?)-/", text, re.S) or re.search(r"/-!(.*?)-/", text, re.S)
        line = about(head.group(1)) if head else ""  # the first sentence, not the first line
        out.append({"topic": fn[:-5], "module": f"AquiferMemo.{fn[:-5]}",
                    "count": sum(1 for d in declarations(text) if not d.get("private")), "about": line})
    return out


def _scan_declarations(text: str) -> list[dict]:
    """Scan top-level declarations of a memo file with raw docstrings and line indices."""
    ns: list[str] = []
    out = []
    pending_doc = None
    lines = text.split("\n")
    docs = {text.count("\n", 0, m.end()): m.group(1) for m in DOC.finditer(text)}
    last_doc_line = None
    for i, line in enumerate(lines):
        if i in docs:
            pending_doc, last_doc_line = docs[i], i
        m = NS.match(line)
        if m:
            if m.group(1) == "namespace":
                ns.extend(m.group(2).split("."))
            elif ns and m.group(2).split(".")[-1] == ns[-1]:
                del ns[-len(m.group(2).split(".")):]
            continue
        m = DECL.match(line)
        if not m:
            if line.strip() and not line.startswith((" ", "/--", "@[", "open ", "--")) and i != last_doc_line:
                pending_doc = None
            continue
        name = ".".join(ns + [m.group("name")]) if not m.group("name").startswith("_root_.") \
            else m.group("name").removeprefix("_root_.")
        d = {"name": name, "kind": "theorem" if m.group("kind") == "lemma" else m.group("kind"),
             "line": i + 1, "doc": pending_doc}
        if "private" in m.group("mods"):
            d["private"] = True
        out.append(d)
        pending_doc = None
    return out


def declarations(text: str) -> list[dict]:
    """Top-level declarations of a memo file in order, with their full names and docstrings."""
    out = []
    for d in _scan_declarations(text):
        row = {"name": d["name"], "kind": d["kind"], "line": d["line"]}
        if d.get("private"):
            row["private"] = True
        if d.get("doc"):
            row["about"] = about(d["doc"])
        out.append(row)
    return out


DEF_KINDS = {"def", "abbrev", "structure", "inductive", "class", "instance"}


def local_definitions(text: str, names: list[str]) -> list[dict]:
    """The file's own definitions that the named declarations use, directly or through each
    other (by name occurrence in their text), in file order. A lemma stated with a work file's
    definition (`TripleHom`, `OmegaPlus`) did not move to a memo, and the definitions it needed
    were found by reading (Erdős 70 friction 6, 9)."""
    decls = declarations(text)
    lines = text.split("\n")
    blocks = {}
    for k, d in enumerate(decls):
        end = decls[k + 1]["line"] - 1 if k + 1 < len(decls) else len(lines)
        blocks[d["name"]] = "\n".join(lines[d["line"] - 1:end])
    defs = {d["name"]: d for d in decls if d["kind"] in DEF_KINDS}

    def uses(block: str) -> set[str]:
        return {n for n in defs if re.search(r"(?<![\w.'])(?:[\w.']*\.)?" + re.escape(n.rsplit(".", 1)[-1])
                                             + r"(?![\w'])", block)}

    want = set(names)
    todo = [d["name"] for d in decls if d["name"] in want or d["name"].rsplit(".", 1)[-1] in want]
    seen: set[str] = set()
    while todo:
        n = todo.pop()
        for u in uses(blocks[n]) - seen - {n}:
            seen.add(u)
            todo.append(u)
    return [{"name": d["name"], "kind": d["kind"], "line": d["line"]} for d in decls
            if d["name"] in seen and d["name"] not in want]


def _name_words(s: str) -> list[str]:
    return [w for w in re.split(r"[._\s]+", s.lower()) if w]


def module_doc(text: str) -> str:
    """Concatenated `/-! ... -/` module docstrings of a memo file (capped at 1500 chars like `nlPage`)."""
    out = "\n".join(m.group(1).strip() for m in re.finditer(r"/-!(.*?)-/", text, re.S))
    return out[:1500] if len(out) > 1500 else out


def doc_entries(text: str) -> list[dict]:
    """Declarations of a memo file with full docstrings and raw signatures for NL indexing."""
    lines = text.split("\n")
    scanned = [d for d in _scan_declarations(text) if not d.get("private")]
    out: list[dict] = []
    for idx, d in enumerate(scanned):
        start = d["line"] - 1
        end = scanned[idx + 1]["line"] - 1 if idx + 1 < len(scanned) else len(lines)
        sig = " ".join("\n".join(lines[start:end]).split(":=", 1)[0].split())
        out.append({"name": d["name"], "kind": d["kind"], "doc": (d.get("doc") or "").strip(), "type": sig})
    return out


def _lean_busy(lean) -> bool:
    fn = getattr(lean, "is_busy", None)
    if callable(fn):
        return bool(fn())
    warming = getattr(lean, "warming", None)
    lock = getattr(lean, "lock", None)
    proc = getattr(lean, "proc", None)
    autowarm = getattr(lean, "autowarm", False)
    stamp_fn = getattr(lean, "_stamp", None)
    stale = callable(stamp_fn) and hasattr(lean, "version") and stamp_fn() != lean.version
    return bool(
        (warming is not None and not warming.done())
        or (lock is not None and lock.locked())
        or (autowarm and (proc is None or proc.returncode is not None))
        or stale
    )


async def listing(lean, root: str, source: str, limit: int, proved_only: bool, offset: int = 0,
                  name: str | None = None, detail: bool = False,
                  served_docs: list[dict] | None = None) -> dict:
    """`memo` → the topics; `memo:<Topic>` → that file's declarations (see the module docstring)."""
    if source == "memo":
        ts = topics(root)
        if name:
            want = _name_words(name)
            ts = [t for t in ts if all(w in (t["topic"] + " " + t["about"]).lower() for w in want)]
        return {"ok": True, "topics": ts,
                "hint": 'search(source="memo:<topic>") lists a topic\'s entries (with types; use name/limit/detail as needed); import its module',
                "new_topic": {"file": os.path.join(os.path.realpath(os.path.join(root, "AquiferMemo")), "<Topic>.lean"),
                              "skeleton": NEW_TOPIC,
                              "note": "`import Mathlib` works; narrower imports build faster (check(imports=[…]) lists missing ones); "
                                      "definitions the entries need go in the same file; run dogfood/memo_sync.py after"}}
    topic = source.split(":", 1)[1]
    path = os.path.join(root, "AquiferMemo", topic + ".lean")
    if "/" in topic or not os.path.exists(path):
        return {"ok": False, "error": f"no memo topic {topic!r}",
                "topics": [t["topic"] for t in topics(root)]}
    text = read(path)
    all_decls = [d for d in declarations(text) if not d.pop("private", False)]
    want = _name_words(name or "")
    decls = [d for d in all_decls if all(w in d["name"].lower() for w in want)] if want else all_decls
    lean_restarting = bool(decls) and _lean_busy(lean)
    if not decls or lean_restarting:
        info = ({d["name"]: d for d in served_docs if isinstance(d, dict) and d.get("name")}
                if lean_restarting and served_docs else {})
    else:
        brief = await lean.request({"op": "decl_brief", "names": [d["name"] for d in decls], "values": True})
        info = {b["name"]: b for b in brief.get("decls", [])} if brief.get("ok") else {}
    full = detail or bool(want)
    rows, sets = [], []
    truncated: set[str] = set()
    for d in decls:
        b = info.get(d["name"])
        if b is None:
            if not lean_restarting:
                d["status"] = "not_synced"  # in the file but not in the served environment yet
        else:
            if b.get("type"):
                t = " ".join(b["type"].split())
                if not full and len(t) > 300:
                    t = t[:299].rstrip() + "…"
                    truncated.add(d["name"])
                d["type"] = t
            if b.get("value"):
                v = " ".join(b["value"].split())
                if not full and len(v) > 300:
                    v = v[:299].rstrip() + "…"
                    truncated.add(d["name"])
                d["value"] = v
            if "status" in b:
                d["status"] = b["status"]
            if "axioms" in b:
                if b["axioms"] not in sets:
                    sets.append(b["axioms"])
                d["axioms"] = sets.index(b["axioms"])
        if proved_only and d.get("kind") == "theorem" and d.get("status") != "proved":
            continue
        rows.append(d)
    end = offset + limit
    page = rows[offset:end]
    r = {"ok": True, "module": f"AquiferMemo.{topic}", "file": os.path.realpath(path), "layout": layout(text),
         "total": len(rows), "entries": page}
    if want:
        r["total_in_topic"] = len(all_decls)
    hints = []
    if end < len(rows):
        r["next_offset"] = end
        hints.append(
            f"showing {offset + 1}..{end} of {len(rows)}; pass limit={min(len(rows), 200)} for all, "
            f"offset={end} for next page, or name=<words> to filter"
        )
    if any(d["name"] in truncated for d in page):
        hints.append("pass detail=True for full types/values")
    if hints:
        r["hint"] = "; ".join(hints)
    if sets:
        r["axiom_sets"] = sets
    if lean_restarting and any("status" not in d for d in rows):
        r["note"] = "Lean server is restarting; types/values/axioms omitted (entries read from file)"
    elif any(d.get("status") == "not_synced" for d in rows):
        r["note"] = "entries marked not_synced are in the file but not served: run dogfood/memo_sync.py"
    return r
