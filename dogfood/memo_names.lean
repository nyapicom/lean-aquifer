/-
List the constants of the memo modules (dogfood/memo_sync.py). Run in the served project:
  lake env lean --run dogfood/memo_names.lean <names.ndjson> <local.ndjson>
names.ndjson: the memo theorems (not internal), one {"n": [...], "mod": [...]} per line.
local.ndjson: every constant of the memo modules (corpus-local constants for the hybrid keys).
-/
import Lean
open Lean

def nameJson (n : Name) : Json :=
  Json.arr (n.components.toArray.map fun c => match c with
    | .num _ i => toJson i
    | c => toJson c.toString)

unsafe def main (args : List String) : IO UInt32 := do
  let [namesOut, localOut] := args | IO.eprintln "usage: <names.ndjson> <local.ndjson>"; return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `AquiferMemo }] {}
  let mut names := #[]
  let mut locals := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`AquiferMemo).isPrefixOf mod do continue
    locals := locals.push (nameJson n).compress
    if ci matches .thmInfo _ && !n.isInternal && (`AquiferMemo).isPrefixOf n then
      names := names.push (Json.mkObj [("n", nameJson n), ("mod", nameJson mod)]).compress
  IO.FS.writeFile namesOut (String.intercalate "\n" names.qsort.toList ++ "\n")
  IO.FS.writeFile localOut (String.intercalate "\n" locals.qsort.toList ++ "\n")
  IO.println s!"{names.size} theorems, {locals.size} constants"
  return 0
