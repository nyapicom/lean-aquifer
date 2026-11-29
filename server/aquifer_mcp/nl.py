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

# bm25 weights for: words, doc, dep_docs, module_doc, type
WEIGHTS = (3.0, 4.0, 1.5, 1.0, 0.5)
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
    for k in ("doc", "module_doc"):
        t = " ".join((doc.get(k) or "").split())
        if t:
            return t if len(t) <= n else t[:n] + " …"
    return ""


class NLIndex:
    def __init__(self):
        self.db = None
        self.lock = asyncio.Lock()

    async def build(self, lean) -> None:
        db = sqlite3.connect(":memory:")
        try:
            db.execute("CREATE VIRTUAL TABLE nl USING fts5(name UNINDEXED, raw UNINDEXED, words, doc, "
                       "dep_docs, module_doc, type, tokenize='porter unicode61 remove_diacritics 2')")
            # identifiers, numbers and symbols of the name and type (formulas in a query)
            db.execute("CREATE VIRTUAL TABLE sym USING fts5(name UNINDEXED, tokens)")
            start = 0
            while True:
                page = await lean.request({"op": "nl_page", "start": start})
                if not page.get("ok"):
                    raise ValueError(page.get("error", "natural-language catalog unavailable"))
                for d in page["docs"]:
                    db.execute("INSERT INTO nl VALUES (?,?,?,?,?,?,?)",
                               (d["name"], json.dumps({k: d.get(k) for k in (
                                   "name", "id", "corpus", "module", "role", "status", "trust", "axioms",
                                   "sources", "type", "doc", "module_doc")}),
                                name_words(d["name"]), d.get("doc") or "", "\n".join(d.get("dep_docs") or []),
                                d.get("module_doc") or "", d.get("type") or ""))
                    db.execute("INSERT INTO sym VALUES (?,?)", (d["name"], terms(d["name"] + " " + (d.get("type") or ""))))
                if page["done"]:
                    break
                start = page["next"]
            db.commit()
            self.db = db
        except BaseException:
            db.close()
            raise

    async def search(self, lean, query: str, limit: int, proved_only: bool = False) -> list[dict]:
        async with self.lock:
            if self.db is None:
                await self.build(lean)
        # Reciprocal rank fusion of the word ranking and the symbol ranking: a description in
        # words and a formula in the same query both count.
        depth = max(50, limit * 4)
        scores: dict[str, float] = {}
        q = fts_query(query)
        if q:
            w = ", ".join(str(x) for x in WEIGHTS)
            for r, (name,) in enumerate(self.db.execute(
                    f"SELECT name FROM nl WHERE nl MATCH ? ORDER BY bm25(nl, 0, 0, {w}), name LIMIT ?", (q, depth))):
                scores[name] = scores.get(name, 0) + 1 / (RRF_K + r + 1)
        sq = " OR ".join(sorted(set(terms(query).split())))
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
                        "match": "natural_language"})
            if len(out) >= limit:
                break
        return out
