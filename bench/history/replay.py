"""Replay assisted failures without starting any model session."""
import asyncio
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from session import HERE, resident


async def main():
    runs = json.loads((HERE / "results.json").read_text())["rows"]
    rows = []
    server = resident()
    try:
        for run in runs:
            if run["arm"] != "aquifer":
                continue
            for i, call in enumerate(run["calls"]):
                if (call.get("check") or {}).get("passed") is not False:
                    continue
                source = call["input"]["file"]
                original = json.loads(json.loads(call["result_excerpt"])[0]["text"])
                replay = await server.request({"op": "check", "file": source, "suggest": True})
                if not replay.get("ok") or replay["passed"] or replay.get("suggestions", []) != original.get("suggestions", []):
                    raise RuntimeError(replay)
                rows.append(dict(task=run["task"], call_index=i,
                                 sha256=hashlib.sha256(source.encode()).hexdigest(),
                                 suggestions=replay.get("suggestions", []), messages=replay["messages"]))
    finally:
        await server.stop()
    (HERE / "replay.json").write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")
    print([(r["task"], len(r["suggestions"])) for r in rows])


if __name__ == "__main__":
    asyncio.run(main())
