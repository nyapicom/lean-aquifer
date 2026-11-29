"""Two budget-matched Claude runs per held-out task, with optional upfront retrieval."""
import asyncio
import hashlib
import json
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from independent import ROOT, WORK, inputs

sys.path.insert(0, str(ROOT / "bench/stage2"))
from run import run_one

sys.path.insert(0, str(ROOT / "server"))
from aquifer_mcp import main
from aquifer_mcp.lean import LeanServer
from aquifer_mcp.verify import verify_file

BINARY = str(ROOT / "lean/.lake/build/bin/aquifer-serve")
PROJECT = str(WORK / "compfiles")
RESULT = ROOT / "bench/workstate/results/minif2f-paired.json"
CACHE = WORK / "paired-minif2f-v1"
MODEL = "sonnet"
TURNS = 8
TIMEOUT = 300


def check_config():
    server_dir = ROOT / "server"
    args = ["-m", "aquifer_mcp.main", "--project", PROJECT, "--serve-bin", BINARY,
            "--modules", "Mathlib,Compfiles", "--attempts",
            str(Path(tempfile.gettempdir()) / "aquifer-bench-attempts.sqlite")]
    env = {"PYTHONPATH": str(server_dir), "AQUIFER_MCP_TOOLS": "check",
           "AQUIFER_CHECK_SUGGESTIONS": "off", "AQUIFER_MCP_INSTRUCTIONS": "off"}
    return {"mcpServers": {"aquifer": {"command": str(server_dir / ".venv/bin/python"),
                                      "args": args, "env": env}}}


async def prepare():
    files = sorted((WORK / "miniF2F-lean4/MiniF2F/Test").glob("*.lean"),
                   key=lambda p: hashlib.sha256(p.stem.encode()).digest())[6:8]
    if len(files) != 2:
        raise ValueError("expected two held-out tasks")
    args = ["--modules", "Mathlib,Compfiles", "--corpus", "compfiles",
            str(WORK / "serve/compfiles-keys.ndjson"), str(WORK / "exports/compfiles/sources.ndjson")]
    server = LeanServer(PROJECT, BINARY, args)
    main.lean = server
    tasks = []
    try:
        for path in files:
            goal, opens = inputs(path)
            start = time.monotonic()
            result = await main.search(goal=goal, opens=opens, limit=3)
            if not result["ok"] or "lexical_error" in result:
                raise RuntimeError(result)
            candidates = (result["candidates"] + result.get("related", []))[:3]
            fields = ("name", "type", "import", "proof_checked", "hint", "remaining_conditions")
            tasks.append(dict(task=path.stem, statement=goal, opens=opens,
                              source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                              search_seconds=round(time.monotonic() - start, 2),
                              candidates=[{k: c[k] for k in fields if k in c} for c in candidates]))
    finally:
        await server.stop()
    return tasks


async def grade(task, rec, arm, audit_timeout=120):
    result = rec["result"]
    if result.get("is_error") and result.get("subtype") not in ("error_max_turns",):
        raise RuntimeError(str(result.get("result", result.get("subtype")))[:300])
    checks = [c for c in rec["calls"] if c["name"].endswith("__check")]
    mentioned = [c["name"] for c in task["candidates"] if any(
        c["name"] in (check["input"] or {}).get("file", "") for check in checks)]
    row = dict(condition=arm, seconds=rec["wall_seconds"], turns=result.get("num_turns"),
               exit_reason="timeout" if rec["returncode"] == -1 else result.get("subtype"),
               candidates_named_in_checks=mentioned,
               tokens=result.get("usage"), model_usage=result.get("modelUsage"),
               cost_usd=result.get("total_cost_usd"), check_calls=len(checks),
               passed=False, file=rec["final_file"])
    if not row["file"]:
        return row
    scoped = "open " + " ".join(task["opens"]) + " in\n" if task["opens"] else ""
    source = row["file"] + "\n" + scoped + (
        f"theorem _root_.aquifer_verify_task : {task['statement']} := task\n")
    audit = await verify_file(PROJECT, BINARY, source, "aquifer_verify_task", timeout=audit_timeout)
    if not audit["ok"]:
        raise RuntimeError(audit)
    row.update(audit=audit, passed=audit["passed"])
    if arm == "retrieved" and row["passed"]:
        used = []
        for candidate in task["candidates"]:
            name = candidate["name"]
            dep = await verify_file(PROJECT, BINARY, source, "aquifer_verify_task", [name], timeout=audit_timeout)
            if not dep["ok"] or not dep["compiled"] or "uses_forbidden" not in dep:
                raise RuntimeError(dep)
            if dep["uses_forbidden"]:
                used.append(name)
        row["used_candidates"] = used
    return row


async def experiment():
    CACHE.mkdir(exist_ok=True)
    tasks = await prepare()
    for i, task in enumerate(tasks):
        task["arms"] = []
        for arm in (("control", "retrieved") if i == 0 else ("retrieved", "control")):
            path = CACHE / f"{task['task']}.{arm}.json"
            if path.exists():
                rec = json.loads(path.read_text())
            else:
                prompt = dict(task)
                if arm == "retrieved":
                    prompt["context"] = ("Stored theorems retrieved for this goal. Use them if helpful.\n" +
                                         json.dumps(task["candidates"], ensure_ascii=False))
                rec = run_one(prompt, arm, MODEL, TURNS, TIMEOUT, config=check_config(),
                              allowed_tools=["mcp__aquifer__check"])
                if (rec.get("mcp_status") or {}).get("aquifer") != "connected" or (
                    rec["returncode"] != -1 and not rec["result"].get("subtype")):
                    raise RuntimeError(f"Invalid session: {rec['mcp_status']} {rec['stderr'][-300:]}")
                if rec["result"].get("subtype") == "error_during_execution" or (
                    rec["result"].get("subtype") == "success" and rec["result"].get("is_error")):
                    raise RuntimeError(str(rec["result"].get("result"))[:300])
                path.write_text(json.dumps(rec))
            row = await grade(task, rec, arm)
            task["arms"].append(row)
            print(task["task"], arm, row["passed"], row["seconds"], flush=True)
    RESULT.write_text(json.dumps(dict(model=MODEL, max_turns=TURNS, timeout=TIMEOUT, tasks=tasks),
                                 ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    asyncio.run(experiment())
