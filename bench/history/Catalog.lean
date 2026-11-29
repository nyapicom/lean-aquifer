import Mathlib.Topology.Bornology.Absorbs
import Mathlib.GroupTheory.GroupAction.Hom
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := [`Mathlib.Topology.Bornology.Absorbs, `Mathlib.GroupTheory.GroupAction.Hom]
  for (name, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      if modules.contains mod && !name.isInternal && ci matches .thmInfo _ then
        IO.println (Json.mkObj [("n", toJson ((toString name).splitOn ".")),
          ("mod", toJson ((toString mod).splitOn "."))]).compress
