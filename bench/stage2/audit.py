"""Post-hoc audit of the solvers' own lemmas (ADR 0011 §6): would `search` have found them?

Usage: python3 -I audit.py <tasks.jsonl> <out-dir> [<audit.json>]

For each final file in <out-dir>, every theorem the solver wrote (except `task`) is searched in the
served index, once as written and once with the file's own definitions unfolded. Candidates from
the task's own module (the hidden problem's auxiliary lemmas) are marked `same_problem`.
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
    out_path = sys.argv[3] if len(sys.argv) > 3 else os.path.join(out_dir, "audit.json")
    serve = os.path.join(WORK, "serve")
    proc = subprocess.Popen(
        ["lake", "env", os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve"),
         "--modules", "Mathlib,AquiferServed",
         "--corpus", "compfiles", f"{serve}/compfiles-keys.ndjson", f"{WORK}/exports/compfiles/sources.ndjson",
         "--corpus", "formal-conjectures", f"{serve}/fc-keys.ndjson", f"{WORK}/exports/fc/sources.ndjson",
         "--local", f"{serve}/served-local.ndjson"],
        cwd=os.path.join(WORK, "served"), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    rows = []
    for f in sorted(os.listdir(out_dir)):
        if not (f.endswith(".json") and f.count(".") == 3):
            continue
        rec = json.load(open(os.path.join(out_dir, f)))
        if not rec.get("final_file"):
            continue
        t = tasks[rec["task"]]
        proc.stdin.write(json.dumps({"op": "audit", "file": rec["final_file"]}, ensure_ascii=False) + "\n")
        proc.stdin.flush()
        r = json.loads(proc.stdout.readline())
        for th in r.get("theorems", []):
            for k in ("candidates", "unfolded_candidates"):
                if isinstance(th.get(k), list):
                    for c in th[k]:
                        c["same_problem"] = c["module"] == t["module"]
            rows.append({"file": f, "task": rec["task"], "condition": rec["condition"], **th})
        print(f, len(r.get("theorems", [])), r.get("error", ""), flush=True)
    proc.stdin.close()
    proc.wait()
    json.dump(rows, open(out_path, "w"), ensure_ascii=False, indent=1)

    def hit(th, k, same=None):
        cs = th.get(k)
        return isinstance(cs, list) and any(same is None or c["same_problem"] == same for c in cs)

    plain = [th for th in rows if not th["file_constants"]]
    local = [th for th in rows if th["file_constants"]]
    print(f"theorems: {len(rows)}")
    print(f"  Mathlib vocabulary only: {len(plain)}; any hit {sum(hit(t, 'candidates') for t in plain)}, "
          f"same-problem hit {sum(hit(t, 'candidates', True) for t in plain)}")
    print(f"  uses the file's own definitions: {len(local)}; hit as written {sum(hit(t, 'candidates') for t in local)}, "
          f"hit unfolded {sum(hit(t, 'unfolded_candidates') for t in local)}, "
          f"same-problem hit unfolded {sum(hit(t, 'unfolded_candidates', True) for t in local)}")


if __name__ == "__main__":
    main()
