"""What a problem's statements say, next to a source listing (`search(source=…)`).

The rows gave names and status only; the docstring (the literature and what the variant claims)
and the file's own definitions the statement uses were read from the served file with
`find`/`grep`/`sed`, by the parent and again by a subagent (dogfood/log/2026-12-03-erdos61-erha89.md
friction 1, 12). For the statements of the problem's own file this adds

- `doc`: the comment before the statement (its docstring), whitespace collapsed, cut at `DOC_MAX`;
- `statement`: the statement as written, up to `:=`, cut at `STATEMENT_MAX`;

and to the response `definitions`: the file's definitions that those statements use (directly or
through another of them), each once, with its comment and source text (cut at `DEF_MAX`; `get`
returns it whole).
"""
import re

DOC_MAX = 500
STATEMENT_MAX = 600
DEF_MAX = 800
DEF_KINDS = ("def", "abbrev", "structure", "inductive", "class")

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|public)\s+)*"
                  r"(theorem|lemma|problem|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)")
STOP = re.compile(r"^(?:namespace|end|section|open|variable|set_option|attribute|#|@\[|/-|"
                  r"(?:noncomputable|private|protected|public)\s|theorem\s|lemma\s|problem\s|def\s|abbrev\s|"
                  r"instance\s|structure\s|inductive\s|class\s)")
WORD = re.compile(r"[\w.'’]+")


def squash(s: str, limit: int) -> str:
    s = " ".join(s.split())
    return s if len(s) <= limit else s[:limit - 1].rstrip() + "…"


def parse(text: str) -> list[dict]:
    """Top-level declarations: kind, name as written, the comment just before, the statement up to
    `:=`, and the whole text up to the next top-level command."""
    lines = text.split("\n")
    out: list[dict] = []
    comment: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if s.startswith("/-"):
            j = i
            if "-/" not in s[2:]:
                j = i + 1
                while j < len(lines) and "-/" not in lines[j]:
                    j += 1
            block = "\n".join(lines[i:j + 1]).strip()
            # a module docstring `/-! … -/` belongs to no declaration
            comment = [] if s.startswith("/-!") else [re.sub(r"^/--?|-/$", "", block).strip()]
            i = j + 1
            continue
        if s.startswith("@[") and not DECL.match(s):
            # an attribute of its own keeps the comment, also over several lines (Erdős 90's
            # `@[category …,\n  formal_proof using lean4 at "…"]` lost the docstring citing the papers)
            depth = s.count("[") - s.count("]")
            while depth > 0 and i + 1 < len(lines) and not DECL.match(lines[i + 1].strip()):
                i += 1
                depth += lines[i].count("[") - lines[i].count("]")
            i += 1
            continue
        m = DECL.match(s)
        if m and not line.startswith((" ", "\t")):
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]):
                j += 1
            body = "\n".join(lines[i:j]).rstrip()
            head = body.split(":=", 1)[0]
            out.append({"kind": m.group(1), "name": m.group(2), "doc": comment[0] if comment else None,
                        "statement": head, "text": body})
            comment = []
            i = j
            continue
        if s:
            comment = []
        i += 1
    return out


def order_own_file(rows: list[dict], module: str, text: str, source: str) -> None:
    """Put the problem's own statements in declaration order, before references."""
    names = [d["name"] for d in parse(text)]

    def position(row: dict) -> tuple[int, int]:
        if (row.get("sources") or [None])[0] != source:
            return (1, 0)
        name = row.get("name", "")
        if row.get("module") == module:
            for i, written in enumerate(names):
                if name == written or name.endswith("." + written):
                    return (0, i)
        return (0, len(names))

    rows.sort(key=position)


def last(name: str) -> str:
    return name.split(".")[-1]


def annotate(rows: list[dict], texts: dict[str, str]) -> list[dict]:
    """Add `doc` and `statement` to the rows whose module text is in `texts`; return the
    definitions they use (see the module docstring)."""
    defs_out: list[dict] = []
    seen: set[str] = set()
    for module, text in texts.items():
        decls = parse(text)
        # a statement `erdos_61.variants.erha89` in `namespace Erdos61` is `Erdos61.erdos_61.variants.erha89`
        by_suffix = {d["name"]: d for d in decls}
        defs = {d["name"]: d for d in decls if d["kind"] in DEF_KINDS}
        used: list[str] = []

        def uses(t: str) -> None:
            for w in WORD.findall(t):
                for cand in (w, last(w)):
                    if cand in defs and cand not in used:
                        used.append(cand)

        for r in rows:
            if r.get("module") != module or not isinstance(r.get("name"), str):
                continue
            d = next((by_suffix[k] for k in by_suffix if r["name"] == k or r["name"].endswith("." + k)), None)
            if d is None:
                continue
            if d["doc"]:
                r["doc"] = squash(d["doc"], DOC_MAX)
            r["statement"] = squash(d["statement"], STATEMENT_MAX)
            uses(d["statement"])
        k = 0
        while k < len(used):  # definitions used by the used definitions
            uses(defs[used[k]]["text"])
            k += 1
        for name in used:
            if name in seen:
                continue
            seen.add(name)
            d = defs[name]
            e = {"name": name, "module": module, "kind": d["kind"]}
            if d["doc"]:
                e["doc"] = squash(d["doc"], DOC_MAX)
            if len(d["text"]) <= DEF_MAX:
                e["source"] = d["text"]
            else:
                e["source"] = d["text"][:DEF_MAX].rstrip() + "\n…"
                e["source_chars"] = len(d["text"])
            defs_out.append(e)
    return defs_out
