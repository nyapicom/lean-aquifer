"""Build task set T1 (ADR 0011 §2): Compfiles problems whose theorem is hidden, lemmas kept.

Usage: python3 -I build_tasks_t1.py <out tasks-t1.jsonl> [--count 30] [--min-aux 5]

Candidates: Compfiles statements with role "problem", in a module with at least `min-aux`
auxiliary lemmas, stated with Mathlib constants only (and elaborating with `import Mathlib` alone). The statement text is printed by the server
with full names and must `resolve` back to the same theorem at L0. Most auxiliary lemmas first.
"""
import argparse
import collections
import json
import os
import subprocess

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../.."))
WORK = os.path.join(ROOT, "ingest/work")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--count", type=int, default=30)
    ap.add_argument("--min-aux", type=int, default=5)
    a = ap.parse_args()
    src = [json.loads(l) for l in open(f"{WORK}/exports/compfiles/sources.ndjson")]
    aux = collections.Counter(tuple(s["mod"]) for s in src if s["role"] == "auxiliary")
    probs = [s for s in src if s["role"] == "problem" and aux[tuple(s["mod"])] >= a.min_aux]
    probs.sort(key=lambda s: (-aux[tuple(s["mod"])], ".".join(s["n"])))
    proc = subprocess.Popen(
        ["lake", "env", os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve"), "--modules", "Mathlib,AquiferServed",
         "--corpus", "compfiles", f"{WORK}/serve/compfiles-keys.ndjson", f"{WORK}/exports/compfiles/sources.ndjson",
         "--local", f"{WORK}/serve/served-local.ndjson"],
        cwd=f"{WORK}/served", stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    # the condition without Aquifer has Mathlib only: the statement must elaborate there too
    base = subprocess.Popen(
        ["lake", "env", os.path.join(ROOT, "lean/.lake/build/bin/aquifer-serve"), "--modules", "Mathlib"],
        cwd=f"{WORK}/served", stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def ask(req: dict, p=proc) -> dict:
        p.stdin.write(json.dumps(req, ensure_ascii=False) + "\n")
        p.stdin.flush()
        return json.loads(p.stdout.readline())

    tasks, skipped = [], collections.Counter()
    for s in probs:
        if len(tasks) >= a.count:
            break
        name = ".".join(s["n"])
        st = ask({"op": "statement_text", "name": name})
        if not st.get("ok"):
            skipped["no text"] += 1
            continue
        if st["local_constants"]:
            skipped["uses Compfiles definitions"] += 1
            continue
        r = ask({"op": "resolve", "stmt": st["text"]})
        if not r.get("ok") or not any(m["name"] == name and m["match"] == "L0" for m in r["matches"]):
            skipped["does not round-trip"] += 1
            continue
        if not any(m["name"] == name and m.get("status") == "proved" for m in r["matches"]):
            skipped["not proved"] += 1
            continue
        c = ask({"op": "check", "file": f"import Mathlib\n\ntheorem task : {st['text']} := by\n  sorry\n"}, base)
        if not c.get("ok") or any(m["severity"] == "error" for m in c.get("messages", [])):
            skipped["not stated with Mathlib alone"] += 1
            continue
        sid = next((x["id"] for x in s["sources"] if x["via"] == "name"), None)
        tasks.append({"task": name.replace(".", "_"), "source": sid, "opens": [], "statement": st["text"],
                      "module": ".".join(s["mod"]), "aux_lemmas": aux[tuple(s["mod"])],
                      # the theorem is hidden and its source cannot be looked up; the lemmas stay
                      # (ADR 0011 §2): the solver has to find them by its own subgoals
                      "hidden": [name], "deny_sources": [sid] if sid else []})
    proc.stdin.close()
    base.stdin.close()
    with open(a.out, "w") as f:
        for t in tasks:
            f.write(json.dumps(t, ensure_ascii=False) + "\n")
    print(f"{len(tasks)} tasks; skipped: {dict(skipped)}")


if __name__ == "__main__":
    main()
