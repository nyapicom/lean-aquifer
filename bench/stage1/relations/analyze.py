"""Summarize relation attempts: which theorems elaborated without error.

Usage: python3 -I analyze.py <rel-dir>
"""
import json
import os
import re
import sys

rel = sys.argv[1]
index = json.load(open(os.path.join(rel, "index.json")))
summary = {"pairs": 0, "mf_def_failed": 0, "cf_to_mf": 0, "mf_to_cf": 0, "iff": 0, "alone_mf": 0, "alone_cf": 0, "timeout": 0}
rows = []
for e in index:
    summary["pairs"] += 1
    src = open(e["file"]).read().splitlines()
    log = open(e["file"] + ".log").read()
    timed_out = "exit=124" in log
    err_lines = {int(m.group(1)) for m in re.finditer(r":(\d+):\d+: error", log)}
    # line ranges of each declaration
    starts = [(i + 1, l) for i, l in enumerate(src) if l.startswith(("def ", "theorem "))]
    def decl_failed(prefix):
        for k, (ln, l) in enumerate(starts):
            if l.split()[1] == prefix:
                end = starts[k + 1][0] if k + 1 < len(starts) else len(src) + 1
                return any(ln <= x < end for x in err_lines)
        return True
    y, p = e["pair"]
    mfdef_ok = not decl_failed(f"mf_imo_{y}_p{p}")
    got = {"cf_to_mf": False, "mf_to_cf": False, "alone_mf": False, "alone_cf": False}
    if mfdef_ok and not timed_out:
        for a in e["attempts"]:
            if not decl_failed(a["thm"]):
                got[a["direction"]] = True
    summary["mf_def_failed"] += (not mfdef_ok)
    summary["timeout"] += timed_out
    for d in got:
        summary[d] += got[d]
    summary["iff"] += got["cf_to_mf"] and got["mf_to_cf"]
    rows.append((y, p, mfdef_ok, timed_out, got))
print(json.dumps(summary))
for y, p, ok, to, got in rows:
    flags = [k for k, v in got.items() if v]
    print(f"  {y} P{p}: {'mf-def-failed ' if not ok else ''}{'TIMEOUT ' if to else ''}{' '.join(flags) or '-'}")
