"""Select the statements of a corpus from the probe's modules.ndjson (spike/adr0003 probe output).

Usage: python3 -I select_statements.py <modules.ndjson> <root-module-component> <out names.ndjson>

Keeps theorems whose module starts with the given root component, and drops internal names
(components starting with `_` or numeric), equation lemmas (`eq_N`, `eq_def`, `eq_unfold`) and the
congruence lemmas Lean generates on demand (`congr_simp`, `hcongr_N`; not replayed, ADR 0009).
This is a provisional rule (open question Q-ID-4).
"""
import json
import re
import sys

src, root, dst = sys.argv[1], sys.argv[2], sys.argv[3]
kept = 0
skipped = {}
with open(dst, "w") as out:
    for line in open(src):
        d = json.loads(line)
        if d.get("k") != "thm" or not d["mod"] or d["mod"][0] != root:
            continue
        n = d["n"]
        reason = None
        if any(isinstance(c, int) or c.startswith("_") for c in n):
            reason = "internal"
        elif re.fullmatch(r"eq_\d+|eq_def|eq_unfold", n[-1]):
            reason = "equation lemma"
        elif n[-1] == "congr_simp" or re.fullmatch(r"hcongr_\d+", n[-1]):
            reason = "generated congruence lemma"
        if reason:
            skipped[reason] = skipped.get(reason, 0) + 1
            continue
        out.write(json.dumps({"n": n, "mod": d["mod"]}, ensure_ascii=False) + "\n")
        kept += 1
print(f"kept {kept}, skipped {skipped}", file=sys.stderr)
