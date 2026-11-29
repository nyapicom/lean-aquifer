"""In-memory FTS5 index over the proved declarations visible in this server session."""
import asyncio
import json
import re
import sqlite3


def terms(text):
    return " ".join("t" + t.casefold().encode().hex() for t in re.findall(r"[^\W_]+|[^\w\s]", text))


class LexicalIndex:
    def __init__(self):
        self.db = None
        self.lock = asyncio.Lock()

    async def search(self, lean, goal, limit, exclude):
        async with self.lock:
            if self.db is None:
                db = sqlite3.connect(":memory:")
                try:
                    db.execute("CREATE VIRTUAL TABLE corpus USING fts5(name UNINDEXED, doc UNINDEXED, tokens)")
                    start = 0
                    while True:
                        page = await lean.request({"op": "lexical_page", "start": start})
                        if not page.get("ok"):
                            raise ValueError(page.get("error", "lexical catalog unavailable"))
                        for d in page["docs"]:
                            db.execute("INSERT INTO corpus VALUES (?,?,?)",
                                       (d["name"], json.dumps(d), terms(d["name"] + " " + d["type"])))
                        if page["done"]:
                            break
                        start = page["next"]
                    db.commit()
                    self.db = db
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
