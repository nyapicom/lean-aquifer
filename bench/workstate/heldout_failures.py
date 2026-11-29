"""Replay the first failed check of each control in the independent miniF2F pair."""
import asyncio
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paired import BINARY, CACHE, PROJECT, RESULT, WORK, LeanServer


async def main():
    out = RESULT.with_name("minif2f-first-failure.json")
    rows = []
    server = LeanServer(PROJECT, BINARY, ["--modules", "Mathlib,Compfiles", "--corpus",
        "compfiles", str(WORK / "serve/compfiles-keys.ndjson"), str(WORK / "exports/compfiles/sources.ndjson")])
    try:
        for task in json.loads(RESULT.read_text())["tasks"]:
            name = task["task"]
            path = CACHE / (name + ".control.json")
            if path.exists():
                calls = json.loads(path.read_text())["calls"]
                row = {"task": name, "outcome": "no_failed_check"}
                for i, call in enumerate(calls):
                    if call["name"].endswith("__check") and call.get("check", {}).get("passed") is False:
                        src = call["input"]["file"]
                        row.update(call_index=i, file=src, sha256=hashlib.sha256(src.encode()).hexdigest())
                        break
            else:
                row = next(r for r in json.loads(out.read_text()) if r["task"] == name)
            if "file" in row:
                result = await server.request({"op": "check", "file": row["file"], "suggest": True,
                                               "trace_goals": True})
                if not result.get("ok"):
                    raise RuntimeError(result)
                sites = result.get("suggestions", [])
                cs = [c for site in sites for c in site["candidates"]]
                row.update(sites=sites, outcome="already_passes" if result["passed"] else
                           "exact" if any(c["proof_checked"] for c in cs) else
                           "partial_only" if cs else "no_suggestion" if sites else "no_goal_site")
            rows.append(row)
            print(name, row["outcome"], flush=True)
    finally:
        await server.stop()
    out.write_text(json.dumps(rows, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    asyncio.run(main())
