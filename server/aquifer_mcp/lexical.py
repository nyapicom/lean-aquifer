"""In-memory FTS5 index over the proved declarations visible in this server session."""
import asyncio
import json
import re
import sqlite3


def terms(text):
    return " ".join("t" + t.casefold().encode().hex() for t in re.findall(r"[^\W_]+|[^\w\s]", text))


class LexicalIndex:
    def __init__(self):
        # benchmarks (ADR 0011): the module part of a denied source's names is not indexed
        self.denied: set[str] = set()
        self.db = None
        self.version = None  # the corpus version (`LeanServer.refresh`) the index was built from
        self.lock = asyncio.Lock()

    async def search(self, lean, goal, limit, exclude):
        async with self.lock:
            version = await lean.refresh()
            if self.db is None or self.version != version:
                db = sqlite3.connect(":memory:")
                try:
                    db.execute("CREATE VIRTUAL TABLE corpus USING fts5(name UNINDEXED, doc UNINDEXED, tokens)")
                    start = 0
                    while True:
                        page = await lean.request({"op": "lexical_page", "start": start})
                        if not page.get("ok"):
                            raise ValueError(page.get("error", "lexical catalog unavailable"))
                        for d in page["docs"]:
                            shown = d["name"] + " " + d["type"]
                            if self.denied and set(d.get("sources") or []) & self.denied:
                                prefix = d["name"].split(".", 1)[0] + "."
                                shown = shown.replace(prefix, "")
                            db.execute("INSERT INTO corpus VALUES (?,?,?)",
                                       (d["name"], json.dumps(d), terms(shown)))
                        if page["done"]:
                            break
                        start = page["next"]
                    db.commit()
                    if self.db is not None:
                        self.db.close()
                    self.db = db
                    self.version = version
                except BaseException:
                    db.close()
                    raise
            query = " OR ".join(sorted(set(terms(goal).split())))
            if not query:
                return []
            rows = self.db.execute("SELECT name,doc FROM corpus WHERE corpus MATCH ? ORDER BY rank,name LIMIT ?",
                                   (query, limit + len(exclude)))
            matches = []
            for name, raw in rows:
                if name not in exclude:
                    doc = json.loads(raw)
                    doc.update({"import": doc["module"], "match": "lexical", "proof_checked": False})
                    matches.append(doc)
            return matches[:limit]
