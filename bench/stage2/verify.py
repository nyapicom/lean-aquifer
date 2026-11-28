"""Verify the final files of `run.py` with one `aquifer-serve` process (ADR 0011).

Usage: python3 -I verify.py <tasks.jsonl> <out-dir> [<summary.json>]

For tasks with "hidden" theorems (T1), a proof that uses them (directly or through other
constants) fails. A run succeeds when its final file, followed by
    open <opens> in
    theorem aquifer_verify_task : <statement> := task
passes `check` and `aquifer_verify_task` has trust level L1 or L2 (no `sorry`, no other axioms). The
added theorem makes sure the proved statement is the task's statement, whatever the file says.
"""
import json
import os
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
WORK = os.path.join(ROOT, "ingest/work")


def main() -> None:
    tasks = {(t := json.loads(l))["task"]: t for l in open(sys.argv[1])}
    out_dir = sys.argv[2]
    summary_path = sys.argv[3] if len(sys.argv) > 3 else os.path.join(out_dir, "summary.json")
    runs = sorted(f for f in os.listdir(out_dir) if f.endswith(".json") and f.count(".") == 3)
    # Each run is verified in the environment its condition checked against (ADR 0011): Mathlib
    # alone without Aquifer, Mathlib and the corpora with it (corpus names can clash with the
    # solver's own declarations, e.g. a top-level `P`). One server at a time (memory).
    modules = {"base": "Mathlib", "aquifer": "Mathlib,AquiferServed"}
    runs.sort(key=lambda f: f.split(".")[1])
    proc, proc_cond = None, None
    rows = []
    for f in runs:
        cond = f.split(".")[1]
        if cond != proc_cond:
            if proc:
                proc.stdin.close()
                proc.wait()
            proc = subprocess.Popen(
                ["lake", "env", os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve"), "--modules", modules[cond]],
                cwd=os.path.join(WORK, "served"), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
            proc_cond = cond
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
                f"theorem aquifer_verify_task : {t['statement']} := task\n"
            # T1: a proof that uses the hidden theorem does not count (ADR 0011 §2)
            proc.stdin.write(json.dumps({"op": "check", "file": check, "forbidden": t.get("hidden", [])},
                                        ensure_ascii=False) + "\n")
            proc.stdin.flush()
            r = json.loads(proc.stdout.readline())
            v = [d for d in r.get("decls", []) if d["name"].endswith("aquifer_verify_task")]
            row["passed"] = bool(r.get("passed") and v and v[0]["trust"] in ("L1", "L2")
                                 and not v[0].get("uses_forbidden", False))
            row["uses_hidden"] = bool(v and v[0].get("uses_forbidden", False))
            row["trust"] = v[0]["trust"] if v else None
            if not row["passed"]:
                row["errors"] = [m["text"][:300] for m in r.get("messages", []) if m["severity"] == "error"][:3] \
                    or r.get("error")
        rows.append(row)
        print(f"{f}: {'PASS' if row['passed'] else 'fail'}", flush=True)
    if proc:
        proc.stdin.close()
        proc.wait()
    json.dump(rows, open(summary_path, "w"), ensure_ascii=False, indent=1)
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
    main()
