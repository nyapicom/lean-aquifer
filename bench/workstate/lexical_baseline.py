"""Compare lexical and type retrieval on the same T4 opening queries and Compfiles corpus."""
import asyncio
import hashlib
import json
import re
import sqlite3
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer


def terms(text):
    # Encode punctuation too: FTS5 would otherwise drop mathematical operators such as ∣.
    return " ".join("t" + token.casefold().encode().hex()
                    for token in re.findall(r"[^\W_]+|[^\w\s]", text))


async def main():
    work = ROOT / "ingest/work"
    keys = work / "serve/compfiles-keys.ndjson"
    server = LeanServer(str(work / "compfiles"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"),
                        ["--modules", "Mathlib,Compfiles", "--corpus", "compfiles", str(keys), "-"])
    db = sqlite3.connect(":memory:")
    db.execute("CREATE VIRTUAL TABLE corpus USING fts5(name UNINDEXED, tokens)")
    try:
        for line in keys.read_text().splitlines():
            key = json.loads(line)
            if not key.get("h0"):
                continue
            name = ".".join(str(x) for x in key["n"])
            doc = await server.request({"op": "get", "name": name})
            if not doc.get("ok"):
                raise RuntimeError((name, doc))
            if doc["status"] == "proved":
                db.execute("INSERT INTO corpus VALUES (?,?)", (name, terms(name + " " + doc["type"])))
    finally:
        await server.stop()
    rows = []
    initial = json.loads((ROOT / "bench/workstate/results/t4-after-lower-bound.json").read_text())
    by_task = {r["task"]: r for r in initial}
    for line in (ROOT / "bench/stage2/tasks-t4.jsonl").read_text().splitlines():
        task = json.loads(line)
        query = " OR ".join(sorted(set(terms(task["statement"]).split())))
        hits = [r[0] for r in db.execute("SELECT name FROM corpus WHERE corpus MATCH ? ORDER BY rank,name LIMIT 3",
                                         (query,))]
        recorded = by_task[task["task"]]
        assert not recorded.get("initial_error")
        typed = [c["name"] for c in recorded["initial_candidates"]]
        rows.append(dict(task=task["task"], reference=task["key_lemma"], lexical=hits, type_search=typed))
    report = dict(indexed=db.execute("SELECT count(*) FROM corpus").fetchone()[0],
                  keys_sha256=hashlib.sha256(keys.read_bytes()).hexdigest(), rows=rows)
    output = ROOT / "bench/workstate/results/t4-lexical.json"
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    for kind in ["lexical", "type_search"]:
        print(kind, sum(r["reference"] in r[kind] for r in rows), "/", len(rows))


if __name__ == "__main__":
    asyncio.run(main())
