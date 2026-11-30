"""Natural-language search over the served statements (ADR 0014).

Each statement is indexed by words, not by the shape of its type: its name split into words, its
docstring, the docstrings of the constants it mentions (corpus definitions in full, Mathlib's
first paragraph), its module's docstrings (the problem text in Compfiles, the reference in
formal-conjectures) and its type as text. A solver whose proof uses its own definitions can
describe what it needs in words ("product of homogeneous polynomials in two variables") and
still reach a stored result stated with other definitions.

Ranking is BM25 (SQLite FTS5, English stemming), with per-field weights. No model, network or
cost; embeddings or AI-written summaries can be added later without changing the tool.
"""
import asyncio
import json
import re
import sqlite3

from .lexical import terms

# bm25 weights for: words, summary, uses (use-case queries and usual names), doc, dep_docs, module_doc, type
WEIGHTS = (3.0, 5.0, 5.0, 4.0, 1.5, 1.0, 0.5)
# competition names and problem numbers, removed from the descriptions of a hidden problem
COMPETITION = re.compile(r"\b(IMO|USAMO|USA(?:MO)?|olympiads?|competitions?|(?:19|20)\d\d\s+Problem\s+\d+|"
                         r"Problem\s+\d+)\b", re.I)
RRF_K = 20
SYM_WEIGHT = 1.0
STOP = set("a an and are as at be by for from has have in into is it its of on or that the then "
           "there these this to was where which with whose show prove proof lemma theorem result "
           "statement every all any some".split())


def name_words(name: str) -> str:
    parts = re.split(r"[._'«»]+", name)
    words = []
    for p in parts:
        # camelCase / PascalCase / digits
        words += re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+", p)
    return " ".join(w.lower() for w in words)


def fts_query(text: str) -> str:
    words = [w for w in re.findall(r"[A-Za-z]+|\d+", text.lower()) if w not in STOP and len(w) > 1]
    return " OR ".join(f'"{w}"' for w in dict.fromkeys(words))


def snippet(doc: dict, n: int = 300) -> str:
    for k in ("summary", "doc", "module_doc"):
        t = " ".join((doc.get(k) or "").split())
        if t:
            return t if len(t) <= n else t[:n] + " …"
    return ""


def hide_denied(docs: list[dict], denied: set[str]) -> list[dict]:
    """Benchmarks (ADR 0011): statements of a denied source keep their own text but lose
    everything that names the problem: the module docstring (problem text), the module part of the
    name (e.g. "usa 2022 p 1") in the word and symbol rankings, and the source IDs."""
    out = []
    for d in docs:
        if denied and set(d.get("sources") or []) & denied:
            prefix, _, short = d["name"].partition(".")
            # the names of the module's own definitions in the type name the problem as well
            ty = (d.get("type") or "").replace(prefix + ".", "")
            d = dict(d, module_doc="", sources=[], words=name_words(short), sym_name=short, type=ty,
                     hidden_problem=True)
        out.append(d)
    return out


class NLIndex:
    def __init__(self, denied_sources: set[str] | None = None, summaries: dict | None = None):
        self.denied = set(denied_sources or [])
        # AI-written descriptions by statement name: a summary string, or a dict with "summary",
        # "uses" and "names" (retrieval aids, not verified; ADR 0014)
        self.summaries = dict(summaries or {})
        self.db = None
        self.lock = asyncio.Lock()

    async def fetch(self, lean) -> list[dict]:
        """The documents of every served statement (`nl_page`)."""
        docs, start = [], 0
        while True:
            page = await lean.request({"op": "nl_page", "start": start})
            if not page.get("ok"):
                raise ValueError(page.get("error", "natural-language catalog unavailable"))
            docs += page["docs"]
            if page["done"]:
                return docs
            start = page["next"]

    def load(self, docs: list[dict]) -> None:
        db = sqlite3.connect(":memory:")
        db.execute("CREATE VIRTUAL TABLE nl USING fts5(name UNINDEXED, raw UNINDEXED, words, summary, uses, doc, "
                   "dep_docs, module_doc, type, tokenize='porter unicode61 remove_diacritics 2')")
        # identifiers, numbers and symbols of the name and type (formulas in a query)
        db.execute("CREATE VIRTUAL TABLE sym USING fts5(name UNINDEXED, tokens)")
        for d in docs:
            desc = self.summaries.get(d["name"], "")
            if isinstance(desc, str):
                desc = {"summary": desc}
            summary = desc.get("summary", "")
            uses = "\n".join(list(desc.get("uses") or []) + list(desc.get("names") or []))
            if d.get("hidden_problem"):
                # AI-written descriptions occasionally name the competition (ADR 0014)
                summary, uses = COMPETITION.sub(" ", summary), COMPETITION.sub(" ", uses)
            db.execute("INSERT INTO nl VALUES (?,?,?,?,?,?,?,?,?)",
                       (d["name"], json.dumps({k: d.get(k) for k in (
                           "name", "id", "corpus", "module", "role", "status", "trust", "axioms",
                           "sources", "type", "doc", "module_doc")} | {"summary": summary}),
                        d.get("words", name_words(d["name"])), summary, uses, d.get("doc") or "",
                        "\n".join(d.get("dep_docs") or []), d.get("module_doc") or "", d.get("type") or ""))
            db.execute("INSERT INTO sym VALUES (?,?)", (d["name"], terms(d.get("sym_name", d["name"]) + " " + (d.get("type") or ""))))
        db.commit()
        if self.db is not None:
            self.db.close()
        self.db = db

    async def build(self, lean) -> None:
        self.load(hide_denied(await self.fetch(lean), self.denied))

    async def search(self, lean, query: str, limit: int, proved_only: bool = False,
                     parts: tuple[str, ...] = ("words", "symbols")) -> list[dict]:
        async with self.lock:
            if self.db is None:
                await self.build(lean)
        # Reciprocal rank fusion of the word ranking and the symbol ranking: a description in
        # words and a formula in the same query both count.
        depth = max(50, limit * 4)
        scores: dict[str, float] = {}
        q = fts_query(query) if "words" in parts else ""
        if q:
            w = ", ".join(str(x) for x in WEIGHTS)
            for r, (name,) in enumerate(self.db.execute(
                    f"SELECT name FROM nl WHERE nl MATCH ? ORDER BY bm25(nl, 0, 0, {w}), name LIMIT ?", (q, depth))):
                scores[name] = scores.get(name, 0) + 1 / (RRF_K + r + 1)
        sq = " OR ".join(sorted(set(terms(query).split()))) if "symbols" in parts else ""
        if sq:
            for r, (name,) in enumerate(self.db.execute(
                    "SELECT name FROM sym WHERE sym MATCH ? ORDER BY rank, name LIMIT ?", (sq, depth))):
                scores[name] = scores.get(name, 0) + SYM_WEIGHT / (RRF_K + r + 1)
        out = []
        for name in sorted(scores, key=lambda n: (-scores[n], n)):
            (raw,) = self.db.execute("SELECT raw FROM nl WHERE name = ?", (name,)).fetchone()
            d = json.loads(raw)
            if proved_only and d.get("status") != "proved":
                continue
            out.append({"name": d["name"], "id": d.get("id"), "type": d.get("type"), "status": d.get("status"),
                        "trust": d.get("trust"), "corpus": d.get("corpus"), "role": d.get("role"),
                        "import": d.get("module"), "sources": d.get("sources"), "about": snippet(d),
                        "about_is_ai_summary": bool(d.get("summary")),
                        "match": "natural_language"})
            if len(out) >= limit:
                break
        return out


def load_summaries(paths: list[str]) -> dict[str, dict]:
    """`summarize.py` output files (one JSON object per line: name, and summary and/or uses and
    names, with model and date). Files are merged per name; later files add to earlier ones."""
    out: dict[str, dict] = {}
    for p in paths:
        with open(p) as f:
            for line in f:
                r = json.loads(line)
                d = out.setdefault(r["name"], {})
                for k in ("summary", "uses", "names"):
                    if r.get(k):
                        d[k] = r[k]
    return out


def goal_query(goal: dict) -> str:
    """A natural-language query from an open goal of `check` (ADR 0014): the goal's text, the
    words of the solver's own definitions it mentions, and their docstrings. The solver does not
    have to write a query: what it already wrote is the query."""
    parts = [goal.get("goal", "")]
    for c in goal.get("local_constants", []):
        parts.append(name_words(c.get("name", "")))
        parts.append(c.get("doc", ""))
    return " ".join(p for p in parts if p)
