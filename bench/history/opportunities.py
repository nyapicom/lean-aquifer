"""Measure ADR 0013's endpoint cohort on two prebuilt historical Mathlib snapshots."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1] / "ingest/work"
SCOPE = "Mathlib/Topology/MetricSpace"
START = "9d581dfff2e41de989072ea63abf3daf69311520"
END = "8e75168d2df9d5894bf63b317dd540ceeb67a6fe"

COLLECT = """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless `Mathlib.Topology.MetricSpace |>.isPrefixOf mod do continue
    if n.isInternal || isPrivateName n then continue
    let .thmInfo thm := ci | continue
    let deps := thm.value.getUsedConstants
    let refs := deps.filter fun d => (env.find? d).any fun c => c matches .thmInfo _
    let row := Json.mkObj [("name", toJson (toString n)), ("module", toJson (toString mod)),
      ("type_hash", toJson (toString thm.type.hash)), ("refs", toJson (refs.map toString)), ("sorry", toJson (deps.contains ``sorryAx))]
    IO.println ("ROW " ++ row.compress)
"""


def catalog(project, scope):
    modules = [".".join(p.relative_to(project).with_suffix("").parts)
               for p in sorted((project / scope).rglob("*.lean"))]
    if not modules:
        raise ValueError(f"no modules in {project / scope}")
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Collect.lean"
        src.write_text("import Lean\n" + "".join(f"import {m}\n" for m in modules) + COLLECT.replace("Mathlib.Topology.MetricSpace", scope.replace("/", ".")))
        result = subprocess.run(["lake", "env", "lean", str(src)], cwd=project, text=True,
                                stdout=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(result.stdout[-2000:])
    rows = [json.loads(line[4:]) for line in result.stdout.splitlines() if line.startswith("ROW ")]
    if not rows or any(r["sorry"] for r in rows):
        raise ValueError("missing proofs or sorry in catalog")
    return {r["name"]: r for r in rows}, modules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--topology", action="store_true")
    topology = parser.parse_args().topology
    scope = "Mathlib/Topology" if topology else SCOPE
    old, old_modules = catalog(WORK / "reuse-start", scope)
    end, end_modules = catalog(WORK / "history-snapshot", scope)
    for catalog_ in (old, end):
        assert "Dilation.ratio_ne_zero" in catalog_["Dilation.ratio_pos"]["refs"], "missing known proof dependency"
    prior_types = {r["type_hash"] for r in old.values()}
    rows = []
    for name in sorted(end.keys() - old.keys()):
        row = end[name]
        hits = sorted(set(row["refs"]) & old.keys() & end.keys())
        rows.append({"name": name, "module": row["module"], "prior_theorems": hits,
                     "type_hash_seen_at_start": row["type_hash"] in prior_types,
                     "same_module_prior": [h for h in hits if old[h]["module"] == row["module"]]})
    hit_count = sum(bool(r["prior_theorems"]) for r in rows)
    output = dict(scope=scope, start=START, end=END, start_modules=len(old_modules), end_modules=len(end_modules),
                  start_theorems=len(old), end_theorems=len(end), new_names=len(rows),
                  with_direct_prior_theorem=hit_count,
                  with_same_module_prior=sum(bool(r["same_module_prior"]) for r in rows), rows=rows)
    (HERE / ("topology-opportunities.json" if topology else "opportunities.json")).write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
    print({k:v for k,v in output.items() if k != "rows"})


if __name__ == "__main__":
    main()
