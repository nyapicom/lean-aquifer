"""Listings of the memo corpus by topic (dogfood friction seen twice, 2026-12-02: memo lemmas were
looked up with `grep '^lemma'` instead of Aquifer, since no tool listed what a memo file holds).

`search(source="memo")` lists the topics (one per memo file); `search(source="memo:Sidon")` lists
the declarations of `AquiferMemo.Sidon` in file order: name, kind and the first sentence of the
docstring (the type, cut at 200 chars, when there is none). Statuses and axioms come from the resident environment (`decl_brief`)."""
import os
import re

DOC = re.compile(r"/--(.*?)-/", re.S)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?P<mods>(?:private\s+|protected\s+|noncomputable\s+)*)"
                  r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+(?P<name>[^\s:({\[]+)")
NS = re.compile(r"^(namespace|end)\s+(\S+)")
SENTENCE = re.compile(r"(?<=[.!?])\s+(?=[A-Z`$(*])")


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
    r = {"ok": True, "module": f"AquiferMemo.{topic}", "total": len(rows), "entries": rows[offset:end]}
    if end < len(rows):
        r["next_offset"] = end
    if sets:
        r["axiom_sets"] = sets
    if any(d.get("status") == "not_synced" for d in rows):
        r["note"] = "entries marked not_synced are in the file but not served: run dogfood/memo_sync.py"
    return r
