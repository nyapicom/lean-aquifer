"""Replay the first failed check from each archived T4 base run without an AI model.

Keep all twelve tasks in the denominator. Save the call index and input digest so each
result can be traced to the exact archived proof state. One hit can close a local goal;
it does not establish that the agent would have used it or finished the whole task.
"""
import asyncio
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp.lean import LeanServer


async def main():
    work = ROOT / "ingest/work"
    server = LeanServer(str(work / "compfiles"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"), [
        "--modules", "Mathlib,Compfiles", "--corpus", "compfiles",
        str(work / "serve/compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson")])
    results = ROOT / "bench/stage2/results/t4"
    tasks = {t["task"]: t for t in map(json.loads, (results.parent.parent / "tasks-t4.jsonl").read_text().splitlines())}
    rows = []
    try:
        ready = await server.request({"op": "ping"})
        if not ready.get("ok"):
            raise RuntimeError(ready)
        for path in sorted(results.glob("*.base.0.json")):
            record = json.loads(path.read_text())
            task = tasks[record["task"]]
            # The search receives only the initial task text. The reference lemma is
            # used afterwards to distinguish relevant partial hits from incidental ones.
            opening = await server.request({"op": "search", "goal": task["statement"],
                                            "opens": task["opens"], "limit": 3})
            row = {"task": record["task"], "record": path.name, "key_lemma": task["key_lemma"],
                   "initial_candidates": opening.get("candidates", [])}
            if not opening.get("ok"):
                row["initial_error"] = opening.get("error", "search failed")
            rows.append(row)
            for i, call in enumerate(record["calls"]):
                if call["name"] != "mcp__aquifer__check" or call.get("check", {}).get("passed") is not False:
                    continue
                src = call["input"]["file"]
                start = time.monotonic()
                result = await server.request({"op": "check", "file": src, "suggest": True, "trace_goals": True})
                sites = result.get("suggestions", [])
                candidates = [c for site in sites for c in site["candidates"]]
                row.update(call_index=i, input_sha256=hashlib.sha256(src.encode()).hexdigest(),
                           elapsed_seconds=round(time.monotonic()-start, 3),
                           errors=[m for m in result.get("messages", []) if m["severity"] == "error"],
                           suggestions=sites)
                if not result.get("ok"):
                    row.update(outcome="replay_error", error=result.get("error", "check failed"))
                    break
                row["outcome"] = ("already_passes" if result["passed"] else
                                  "exact" if any(c["proof_checked"] for c in candidates) else
                                  "partial_only" if candidates else
                                  "no_suggestion" if sites else "no_goal_site")
                break
            else:
                row["outcome"] = "no_failed_check"
            print(row["task"], row["outcome"], flush=True)
    finally:
        await server.stop()
    output = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "bench/workstate/results/t4-after-lower-bound.json"
    output.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    asyncio.run(main())
