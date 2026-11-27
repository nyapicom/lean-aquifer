/-
aquifer-keys: compute `a0` statement keys for constants of an environment rebuilt by the replay
step (ADR 0003), or of any module on the search path.

Usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson>

`names.ndjson` has one JSON line per constant: either a name as a component array, or an object
with an `"n"` field holding one (other fields are copied to the output). Each output line is the
input object plus `"key"` (or `"err"`).
-/
import Aquifer.Core.Key

open Lean Aquifer

def nameOfJson? (j : Json) : Option Name := do
  let .arr cs := j | none
  cs.foldlM (init := Name.anonymous) fun n c =>
    match c with
    | .str s => some (.str n s)
    | .num i => if i.exponent == 0 && i.mantissa ≥ 0 then some (.num n i.mantissa.toNat) else none
    | _ => none

def main (args : List String) : IO UInt32 := do
  let [dir, mod, namesPath, outPath] := args
    | IO.eprintln "usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson>"; return 1
  let t0 ← IO.monoMsNow
  searchPathRef.set [System.FilePath.mk dir]
  -- Only kernel constants are needed for L0: no environment extensions.
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := false)
  IO.eprintln s!"imported {mod} in {(← IO.monoMsNow) - t0} ms"
  let t1 ← IO.monoMsNow
  IO.FS.withFile outPath .write fun h => do
    for line in (← IO.FS.lines namesPath) do
      if line.isEmpty then continue
      let some j := (Json.parse line).toOption | IO.eprintln s!"bad line: {line}"; continue
      let (obj, nameJson) := match j with
        | .arr _ => (Json.mkObj [("n", j)], j)
        | _ => (j, (j.getObjVal? "n").toOption.getD Json.null)
      let result : Json ← match nameOfJson? nameJson >>= env.find? with
        | none => pure (Json.str "constant not found")
        | some ci => pure <| match Key.a0Stmt ci.type with
          | .ok k => Json.str k
          | .error e => Json.str s!"error: {e}"
      let out := match result with
        | .str s => if s.startsWith "a0:" then obj.setObjVal! "key" result else obj.setObjVal! "err" result
        | _ => obj
      h.putStrLn out.compress
  IO.eprintln s!"keys written to {outPath} in {(← IO.monoMsNow) - t1} ms"
  return 0
