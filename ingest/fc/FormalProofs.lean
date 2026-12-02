/-
Write formal-conjectures' `@[formal_proof using <kind> at "<link>"]` annotations as NDJSON
(one {"n", "kind", "link", "conditions"} per line), from the extension of the built corpus.
Run inside the served project (Aquifer dev plan, fix candidate seen 3 times):
  (cd ingest/work/served && lake env lean --run ../../fc/FormalProofs.lean > ../serve/fc-formal-proofs.ndjson)
-/
import AquiferServed
/-! Dump of formal-conjectures' `formal_proof` annotations. -/

open Lean ProblemAttributes

def kindName : FormalProofKind → String
  | .formalConjecturesProof => "formal_conjectures"
  | .lean4 => "lean4"
  | .otherSystem => "other_system"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `AquiferServed }] {} (loadExts := true)
  let tags := (formalProofExt.getState env).toArray.qsort fun a b => a.declName.lt b.declName
  for t in tags do
    IO.println <| (Json.mkObj [("n", toString t.declName), ("kind", kindName t.proofKind),
      ("link", t.proofLink), ("conditions", toJson (t.conditions.map toString))]).compress
