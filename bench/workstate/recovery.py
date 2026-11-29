"""Paired repair of the unique T4 first failure with a checked exact candidate."""
import asyncio
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paired import ROOT, WORK, MODEL, TIMEOUT, TURNS, check_config, grade, run_one


async def main():
    results = ROOT / "bench/workstate/results"
    stage = ROOT / "bench/stage2"
    replay = json.loads((results / "t4-after-lower-bound.json").read_text())
    row, = [r for r in replay if r["outcome"] == "exact"]
    archive = json.loads((stage / "results/t4" / row["record"]).read_text())
    src = archive["calls"][row["call_index"]]["input"]["file"]
    if hashlib.sha256(src.encode()).hexdigest() != row["input_sha256"]:
        raise ValueError("Archived proof has changed")
    task = next(t for t in map(json.loads, (stage / "tasks-t4.jsonl").read_text().splitlines())
                if t["task"] == row["task"])
    candidates = [dict(line=s["line"], goal=s["goal"], **c) for s in row["suggestions"]
                  for c in s["candidates"] if c["proof_checked"]]
    task["candidates"] = candidates
    common = "Repair the following failed attempt. You can replace any part of the proof.\n"
    common += src + "\nLean diagnostics:\n" + json.dumps(row["errors"], ensure_ascii=False)
    out = dict(task=row["task"], record=row["record"], input_sha256=row["input_sha256"],
               call_index=row["call_index"], candidates=candidates, model=MODEL,
               max_turns=TURNS, timeout=TIMEOUT, arms=[])
    cache = WORK / "recovery-goodseq-v1"
    cache.mkdir(exist_ok=True)
    for arm in ("retrieved", "control"):
        path = cache / (arm + ".json")
        if path.exists():
            rec = json.loads(path.read_text())
        else:
            task["context"] = common
            if arm == "retrieved":
                task["context"] += "\nKernel-checked local suggestions:\n" + json.dumps(candidates, ensure_ascii=False)
            rec = run_one(task, arm, MODEL, TURNS, TIMEOUT, config=check_config(),
                          allowed_tools=["mcp__aquifer__check"])
            if (rec.get("mcp_status") or {}).get("aquifer") != "connected":
                raise RuntimeError("MCP unavailable")
            if rec["returncode"] != -1 and rec["result"].get("subtype") not in ("success", "error_max_turns"):
                raise RuntimeError("Incomplete model session")
            if rec["result"].get("subtype") == "success" and rec["result"].get("is_error"):
                raise RuntimeError(str(rec["result"].get("result"))[:300])
            path.write_text(json.dumps(rec))
        out["arms"].append(await grade(task, rec, arm, audit_timeout=300))
        print(arm, out["arms"][-1]["passed"], flush=True)
    (results / "t4-recovery.json").write_text(json.dumps(out, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    asyncio.run(main())
