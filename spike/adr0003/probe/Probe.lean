/-
ADR 0003 spike: run inside a corpus environment (`lake env <probe> ...`).

Usage: probe <Module>... [--sidecar out.ndjson] [--modules out.ndjson] [--normcheck names.txt out.ndjson]
-/
import Spike.NormCheck

open Lean Aquifer.Spike

def writeLines (path : String) (lines : Array Json) : IO Unit :=
  IO.FS.withFile path .write fun h => lines.forM fun j => h.putStrLn j.compress

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let rec go : List String → Array String → Option String → Option String → Option (String × String) →
      Array String × Option String × Option String × Option (String × String)
    | "--sidecar" :: p :: r, ms, _, mo, nc => go r ms (some p) mo nc
    | "--modules" :: p :: r, ms, sc, _, nc => go r ms sc (some p) nc
    | "--normcheck" :: i :: o :: r, ms, sc, mo, _ => go r ms sc mo (some (i, o))
    | m :: r, ms, sc, mo, nc => go r (ms.push m) sc mo nc
    | [], ms, sc, mo, nc => (ms, sc, mo, nc)
  let (mods, sidecar?, modules?, normcheck?) := go args #[] none none none
  -- `loadExts := true` is required: without it, scoped extension states (instances, classes) stay
  -- empty. Running imported initializers is needed for extensions declared outside core.
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := (Syntax.decodeNameLit ("`" ++ m)).get! }) {} (loadExts := true)
  let names := env.constants.toList.map (·.1) |>.toArray.qsort Name.lt
  if let some p := sidecar? then
    let order := instanceOrder env
    writeLines p (names.filterMap (probeConst env order))
    IO.println s!"sidecar: {p}"
  if let some p := modules? then
    writeLines p (names.map fun n => Json.mkObj [("n", nameToJson n), ("mod", moduleOf env n), ("k", constKind env n)])
    IO.println s!"modules: {p}"
  if let some (i, o) := normcheck? then
    let targets := (← IO.FS.lines i).filter (!·.isEmpty) |>.map Aquifer.Spike.parseNameLine
    let act : MetaM (Array Json) := targets.mapM normCheck
    let (out, _) ← (act.run' {} {}).toIO { fileName := "<probe>", fileMap := default, maxHeartbeats := 0 } { env }
    writeLines o out
    IO.println s!"normcheck: {o} ({out.size} names)"
  return 0
