"""Build the candidates of task set T5 (ADR 0011 §7): hard Compfiles results, hidden, with the
lemmas they stand on kept.

Usage: python3 -I build_tasks_t5.py <out candidates.jsonl> [--count 40] [--min-deps 10]

Candidates: proved Compfiles theorems (problems or auxiliary lemmas) stated with Mathlib constants
only (elaborating with `import Mathlib` alone, round-tripping through `resolve` at L0), whose
proof uses at least `min-deps` corpus-local theorems (`proof_stats`), one per module (the one with
most dependencies), T1 tasks left out. As in T1, the target is hidden (with everything equal to it
at L0-L2) and its module's source cannot be looked up; every other lemma stays.

The candidates are then screened by running the condition without Aquifer (`run.py --conditions
base`): only tasks it fails or needs at least 300 s for are kept (`select_t5.py`). The measured
runs are fresh runs of both conditions.
"""
import argparse
import json
import os
import subprocess

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
WORK = os.path.join(ROOT, "ingest/work")
HERE = os.path.dirname(os.path.abspath(__file__))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--count", type=int, default=40)
    ap.add_argument("--min-deps", type=int, default=10)
    a = ap.parse_args()
    t1 = {h for l in open(os.path.join(HERE, "tasks-t1.jsonl")) for h in json.loads(l)["hidden"]}
    src = [json.loads(l) for l in open(f"{WORK}/exports/compfiles/sources.ndjson")]
    serve = os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve")
    proc = subprocess.Popen(
        ["lake", "env", serve, "--modules", "Mathlib,AquiferServed",
         "--corpus", "compfiles", f"{WORK}/serve/compfiles-keys.ndjson", f"{WORK}/exports/compfiles/sources.ndjson",
         "--local", f"{WORK}/serve/served-local.ndjson"],
        cwd=f"{WORK}/served", stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    base = subprocess.Popen(["lake", "env", serve, "--modules", "Mathlib"], cwd=f"{WORK}/served",
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)

    def ask(req: dict, p=proc) -> dict:
        p.stdin.write(json.dumps(req, ensure_ascii=False) + "\n")
        p.stdin.flush()
        return json.loads(p.stdout.readline())

    best: dict[str, tuple[int, dict]] = {}
    for s in src:
        name = ".".join(s["n"])
        if name in t1:
            continue
        st = ask({"op": "proof_stats", "name": name})
        if not st.get("ok") or st["uses_sorry"] or st["statement_local_constants"] or st["local_theorems"] < a.min_deps:
            continue
        mod = ".".join(s["mod"])
        if mod not in best or st["local_theorems"] > best[mod][0]:
            best[mod] = (st["local_theorems"], s)
    tasks = []
    for deps, s in sorted(best.values(), key=lambda x: -x[0]):
        if len(tasks) >= a.count:
            break
        name = ".".join(s["n"])
        text = ask({"op": "statement_text", "name": name})
        if not text.get("ok"):
            continue
        r = ask({"op": "resolve", "stmt": text["text"]})
        if not r.get("ok") or not any(m["name"] == name and m["match"] == "L0" for m in r["matches"]):
            continue
        c = ask({"op": "check", "file": f"import Mathlib\n\ntheorem task : {text['text']} := by\n  sorry\n"}, base)
        if not c.get("ok") or any(m["severity"] == "error" for m in c.get("messages", [])):
            continue
        sids = sorted({x["id"] for x in s["sources"]})
        tasks.append({"task": name.replace(".", "_"), "source": sids[0] if sids else None, "opens": [],
                      "statement": text["text"], "module": ".".join(s["mod"]), "role": s["role"],
                      "local_theorems": deps, "hidden": [name], "deny_sources": sids})
    proc.stdin.close()
    base.stdin.close()
    with open(a.out, "w") as f:
        for t in tasks:
            f.write(json.dumps(t, ensure_ascii=False) + "\n")
    print(f"{len(tasks)} candidates")


if __name__ == "__main__":
    main()
