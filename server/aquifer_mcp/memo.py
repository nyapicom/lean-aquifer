"""Listings of the memo corpus by topic (dogfood friction seen twice, 2026-12-02: memo lemmas were
looked up with `grep '^lemma'` instead of Aquifer, since no tool listed what a memo file holds).

`search(source="memo")` lists the topics (one per memo file); `search(source="memo:Sidon")` lists
the declarations of `AquiferMemo.Sidon` in file order: name, kind and the first sentence of the
docstring (the type, cut at 200 chars, when there is none). Statuses and axioms come from the resident environment (`decl_brief`).

The topic listing also gives the file's `layout` (Erdős 65 friction, 8 times: before appending to a memo
its imports and its end were read with `head`/`tail`): the imports, and where to append — the line of
the closing `end` of the outermost namespace and what is in scope there (namespaces, sections, `open`,
`variable`)."""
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
        if line.startswith("open ") and not line.rstrip().endswith(" in"):
            (stack[-1]["open"] if stack else top_open).append(line.strip())
        elif line.startswith("variable ") and stack:
            stack[-1]["variable"].append(line.strip())
    out = {"imports": imports, "lines": len(lines) - (1 if lines and lines[-1] == "" else 0)}
    if stack:  # an unclosed scope at the end of the file
        out["open_at_end"] = [f'{s["kind"]} {s["name"]} (line {s["line"]})'.strip() for s in stack]
    if append:
        out["append"] = append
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
        head = re.match(r"\s*/-(.*?)-/", text, re.S)
        line = about(head.group(1)) if head else ""  # the first sentence, not the first line
        out.append({"topic": fn[:-5], "module": f"AquiferMemo.{fn[:-5]}",
                    "count": sum(1 for d in declarations(text) if not d.get("private")), "about": line})
    return out


def declarations(text: str) -> list[dict]:
    """Top-level declarations of a memo file in order, with their full names and docstrings."""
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
        d = {"name": name, "kind": "theorem" if m.group("kind") == "lemma" else m.group("kind"), "line": i + 1}
        if "private" in m.group("mods"):
            d["private"] = True
        if pending_doc:
            d["about"] = about(pending_doc)
        out.append(d)
        pending_doc = None
    return out


async def listing(lean, root: str, source: str, limit: int, proved_only: bool, offset: int = 0) -> dict:
    """`memo` → the topics; `memo:<Topic>` → that file's declarations (see the module docstring)."""
    if source == "memo":
        ts = topics(root)
        return {"ok": True, "topics": ts,
                "hint": 'search(source="memo:<topic>") lists a topic\'s entries; import its module'}
    topic = source.split(":", 1)[1]
    path = os.path.join(root, "AquiferMemo", topic + ".lean")
    if "/" in topic or not os.path.exists(path):
        return {"ok": False, "error": f"no memo topic {topic!r}",
                "topics": [t["topic"] for t in topics(root)]}
    decls = [d for d in declarations(read(path)) if not d.pop("private", False)]
    brief = await lean.request({"op": "decl_brief", "names": [d["name"] for d in decls]})
    info = {b["name"]: b for b in brief.get("decls", [])} if brief.get("ok") else {}
    rows, sets = [], []
    for d in decls:
        b = info.get(d["name"])
        if b is None:
            d["status"] = "not_synced"  # in the file but not in the served environment yet
        else:
            if "about" not in d and b.get("type"):  # no docstring: the statement says what it is
                t = " ".join(b["type"].split())
                d["type"] = t if len(t) <= 200 else t[:199] + "…"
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
    r = {"ok": True, "module": f"AquiferMemo.{topic}", "file": os.path.realpath(path), "layout": layout(read(path)),
         "total": len(rows), "entries": rows[offset:end]}
    if end < len(rows):
        r["next_offset"] = end
    if sets:
        r["axiom_sets"] = sets
    if any(d.get("status") == "not_synced" for d in rows):
        r["note"] = "entries marked not_synced are in the file but not served: run dogfood/memo_sync.py"
    return r
