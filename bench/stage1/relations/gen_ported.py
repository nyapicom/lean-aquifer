"""Generate one Lean module that restates the miniF2F IMO statements in the Compfiles environment
and imports the matching Compfiles problems, so that both can be keyed in one environment
(same Mathlib). Also writes the names and local-constant lists for aquifer-keys.

Usage: python3 -I gen_ported.py <work-dir> <out.lean> <names.ndjson> <local.ndjson>
"""
import importlib.util
import json
import os
import re
import sys

work, out_lean, names_out, local_out = sys.argv[1:5]
spec = importlib.util.spec_from_file_location("gen", os.path.join(os.path.dirname(__file__), "gen_imo.py"))
pairs = json.load(open(os.path.join(work, "exports/imo-pairs.json")))
# reuse the statement extraction of gen_imo.py without running it
src = open(os.path.join(os.path.dirname(__file__), "gen_imo.py")).read()
ns = {}
exec(src.split("index = []")[0].replace("work, out = sys.argv[1], sys.argv[2]", f"work, out = {work!r}, '/dev/null'")
     .replace("os.makedirs(out, exist_ok=True)", ""), ns)
mf_prop, cf_info = ns["mf_prop"], ns["cf_info"]

imports, lines, names, local = set(), [], [], []
for y, p, mfpath, cffile in pairs:
    module, cns, probs, _ = cf_info(cffile)
    imports.add(module)
    thm = f"mf_imo_{y}_p{p}"
    lines.append(f"theorem {thm} : {mf_prop(mfpath)} := sorry")
    names.append({"n": ["AquiferPorted", thm], "mod": ["AquiferPorted"], "pair": [y, p], "side": "minif2f"})
    for prob in probs:
        names.append({"n": cns.split(".") + [prob], "mod": module.split("."), "pair": [y, p], "side": "compfiles"})
with open(out_lean, "w") as f:
    f.write("\n".join(f"import {m}" for m in sorted(imports)) + "\nimport Mathlib\n\n")
    f.write("namespace AquiferPorted\nopen Real Nat Topology Rat\n\n" + "\n\n".join(lines) + "\n\nend AquiferPorted\n")
with open(names_out, "w") as f:
    for n in names:
        f.write(json.dumps(n) + "\n")
# local constants: everything defined in the Compfiles problem files we import, plus the restatements
mods = json.load(open(os.path.join(work, "exports/compfiles/modules.ndjson.cache"))) if False else None
with open(local_out, "w") as f:
    for line in open(os.path.join(work, "exports/compfiles/modules.ndjson")):
        d = json.loads(line)
        if d["mod"] and d["mod"][0] == "Compfiles":
            f.write(json.dumps(d["n"]) + "\n")
    for n in names:
        if n["side"] == "minif2f":
            f.write(json.dumps(n["n"]) + "\n")
print(f"{len(lines)} restatements, {len(names)} names, {len(imports)} imports")
