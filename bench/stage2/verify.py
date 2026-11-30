"""Verify the final files of `run.py` by compiling each standalone answer (ADR 0012).

Usage: server/.venv/bin/python -I bench/stage2/verify.py <tasks.jsonl> <out-dir> [<summary.json>]

For tasks with "hidden" theorems (T1), a proof that uses them (directly or through other
constants) fails. A run succeeds when its final file, followed by
    open <opens> in
    theorem _root_.aquifer_verify_task : <statement> := task
compiles with its declared imports and the compiled target passes the axiom and dependency audit. The
added theorem makes sure the proved statement is the task's statement, whatever the file says.
"""
import asyncio
import json
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
WORK = os.path.join(ROOT, "ingest/work")


sys.path.insert(0, os.path.join(ROOT, "server"))
from aquifer_mcp.lean import LeanServer
from aquifer_mcp.verify import verify_file


async def main() -> None:
    tasks = {(t := json.loads(l))["task"]: t for l in open(sys.argv[1])}
    out_dir = sys.argv[2]
    summary_path = sys.argv[3] if len(sys.argv) > 3 else os.path.join(out_dir, "summary-compiled.json")
    runs = sorted(f for f in os.listdir(out_dir) if f.endswith(".json") and f.count(".") == 3)
    modules = {"base": "Mathlib", "aquifer": "Mathlib,AquiferServed",
               "current": "Mathlib,AquiferServed", "current_nl": "Mathlib,AquiferServed",
               "current_nl_strong": "Mathlib,AquiferServed"}
    runs.sort(key=lambda f: f.split(".")[1])
    binary = os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve")
    project = os.path.join(WORK, "served")
    # Check the condition's import allowlist before compiling. Keep at most one large
    # environment resident, and release it before starting standalone compilations.
    headers = {}
    for condition, module in modules.items():
        files = [f for f in runs if f.split(".")[1] == condition]
        server = LeanServer(project, binary, ["--modules", module])
        try:
            for f in files:
                source = json.load(open(os.path.join(out_dir, f))).get("final_file")
                if source:
                    headers[f] = await server.request({"op": "imports", "file": source})
                    if not headers[f].get("ok") and headers[f].get("error") != "could not parse the file header":
                        raise RuntimeError(f"cannot check import policy: {headers[f]}")
        finally:
            await server.stop()
    rows = []
    for f in runs:
        rec = json.load(open(os.path.join(out_dir, f)))
        t = tasks[rec["task"]]
        res = rec["result"] if isinstance(rec["result"], dict) else {}
        usage = res.get("usage", {})
        row = {"task": rec["task"], "condition": rec["condition"], "file": f,
               "wall_seconds": rec["wall_seconds"],
               # the session's own time; wall time could include waiting for leftover processes
               "seconds": round(res.get("duration_ms", 0) / 1000, 1) if res.get("duration_ms") else rec["wall_seconds"],
               "num_turns": res.get("num_turns"),
               "cost_usd": res.get("total_cost_usd"),
               "input_tokens": usage.get("input_tokens", 0) + usage.get("cache_read_input_tokens", 0)
               + usage.get("cache_creation_input_tokens", 0),
               "output_tokens": usage.get("output_tokens", 0), "passed": False}
        body = rec.get("final_file")
        if body:
            opens = " ".join(t.get("opens", []))
            check = body.rstrip() + "\n\n" + (f"open {opens} in\n" if opens else "") + \
                f"theorem _root_.aquifer_verify_task : {t['statement']} := task\n"
            header = headers[f]
            if not header.get("allowed"):
                row["errors"] = [header.get("error") or f"imports outside condition: {header['outside_environment']}"]
            else:
                target = "aquifer_verify_task"
                audit = await verify_file(project, binary, check, target, t.get("hidden", []),
                                          timeout=float(os.environ.get("AQUIFER_VERIFY_TIMEOUT", "120")))
                if not audit.get("ok"):
                    raise RuntimeError(f"{f}: audit incomplete: {audit}")
                row.update(passed=audit["passed"], compiled=audit["compiled"], trust=audit.get("trust"),
                           axioms=audit.get("axioms"), uses_hidden=audit.get("uses_forbidden", False))
                if not row["passed"]:
                    row["errors"] = [audit.get("diagnostics") or audit.get("error")
                                     or f"trust={row['trust']}, uses_hidden={row['uses_hidden']}"]
        row["verification"] = "compiled_file"
        rows.append(row)
        print(f"{f}: {'PASS' if row['passed'] else 'fail'}", flush=True)
    with open(summary_path, "w", encoding="utf-8") as output:
        json.dump(rows, output, ensure_ascii=False, indent=1)
        output.write("\n")
    by = {}
    for r in rows:
        by.setdefault(r["condition"], []).append(r)
    for c, rs in sorted(by.items()):
        n = len(rs)
        ok = sum(r["passed"] for r in rs)
        tok = sum(r["input_tokens"] + r["output_tokens"] for r in rs) / max(n, 1)
        wall = sum(r["seconds"] for r in rs) / max(n, 1)
        print(f"{c}: {ok}/{n} passed, mean {wall:.0f} s, mean {tok:.0f} tokens")


if __name__ == "__main__":
    asyncio.run(main())
