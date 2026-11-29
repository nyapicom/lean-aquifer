"""Replay saved failed checks with the natural-language suggestions of `check` (ADR 0014).

Usage: server/.venv/bin/python -I bench/nl/replay_check.py <tasks.jsonl> <run dir> [<run dir> ...]
           [--summaries file.ndjson ...] [--out bench/nl/results/replay-check.json]

For each saved run (T1-style tasks: hidden theorem, denied source), the files of its failed
`check` calls are checked again with `goal_text`, and the natural-language suggestions are built
as the MCP layer does (`goal_query`, proved results only, top 3 per goal, first 3 goals), on the
index as the solver saw it (`hidden_view`). A hit is a statement of the task's own module.
No model is called; this says whether the right lemmas would have been put in front of the solver,
not whether it would have used them.
"""
import argparse
import asyncio
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "server"))
sys.path.insert(0, str(ROOT / "bench/nl"))
from aquifer_mcp.lean import LeanServer  # noqa: E402
from aquifer_mcp.nl import NLIndex, goal_query, load_summaries  # noqa: E402


def hidden_view(docs, task):
    from aquifer_mcp.nl import hide_denied
    return hide_denied([d for d in docs if d["name"] not in task["hidden"]], set(task.get("deny_sources", [])))


async def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tasks")
    ap.add_argument("runs", nargs="+")
    ap.add_argument("--summaries", action="append", default=[])
    ap.add_argument("--out", default=str(ROOT / "bench/nl/results/replay-check.json"))
    a = ap.parse_args()
    tasks = {(t := json.loads(l))["task"]: t for l in open(a.tasks)}
    summaries = load_summaries(a.summaries)
    work = ROOT / "ingest/work"
    s = work / "serve"
    server = LeanServer(str(work / "served"), str(ROOT / "lean/.lake/build/bin/aquifer-serve"), [
        "--modules", "Mathlib,AquiferServed",
        "--corpus", "compfiles", str(s / "compfiles-keys.ndjson"), str(work / "exports/compfiles/sources.ndjson"),
        "--corpus", "formal-conjectures", str(s / "fc-keys.ndjson"), str(work / "exports/fc/sources.ndjson"),
        "--local", str(s / "served-local.ndjson")])
    rows = []
    try:
        docs = await NLIndex().fetch(server)
        for run_dir in a.runs:
            for f in sorted(Path(run_dir).glob("*.json")):
                if f.name.count(".") != 3:
                    continue
                rec = json.load(open(f))
                t = tasks.get(rec.get("task"))
                if not t:
                    continue
                idx = NLIndex(summaries=summaries)
                idx.load(hidden_view(docs, t))
                fails = [c["input"]["file"] for c in rec.get("calls", [])
                         if c["name"].endswith("__check") and c.get("check", {}).get("passed") is False
                         and isinstance(c.get("input"), dict) and "file" in c["input"]]
                row = {"run": f"{Path(run_dir).name}/{f.name}", "task": t["task"], "failed_checks": len(fails),
                       "checks": []}
                for src in fails[:3]:
                    r = await server.request({"op": "check", "file": src, "suggest": False, "goal_text": True})
                    goals = r.get("open_goals", [])
                    found = []
                    for g in goals[:3]:
                        res = await idx.search(None, goal_query(g), 3, proved_only=True)
                        found.append({"line": g["line"], "local_constants": [c["name"] for c in g["local_constants"]],
                                      "results": [(x["name"], x["import"] == t["module"]) for x in res]})
                    row["checks"].append({"goals": len(goals), "found": found})
                row["hit"] = any(same for c in row["checks"] for g in c["found"] for _, same in g["results"])
                rows.append(row)
                print(row["run"], "failed checks", len(fails), "hit", row["hit"], flush=True)
    finally:
        await server.stop()
    with_fail = [r for r in rows if r["failed_checks"]]
    print(f"runs with a failed check: {len(with_fail)}; a same-problem lemma suggested: "
          f"{sum(r['hit'] for r in with_fail)}")
    json.dump({"summaries": len(summaries), "runs": rows}, open(a.out, "w"), ensure_ascii=False, indent=1)


asyncio.run(main())
