/-
aquifer-keys: compute statement keys for constants of an environment rebuilt by the replay step
(ADR 0003), or of any module on the search path.

Usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson> [--l1] [--heartbeats N]

`names.ndjson` has one JSON line per constant: either a name as a component array, or an object
with an `"n"` field holding one (other fields are copied to the output). Each output line is the
input object plus `"key"` (the `a0` key) or `"err"`. With `--l1`, also `"a1"` and `"l1"` (stats),
or `"a1err"` when L1 was skipped (the statement then only has its `a0` key).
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

/-- L1 key of one statement, with a fresh heartbeat budget. -/
def a1Of (env : Environment) (heartbeats : Nat) (type : Expr) : IO (Json × Json) := do
  let ctx : Core.Context := {
    fileName := "<aquifer-keys>", fileMap := default,
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats }
  try
    let ((res, stats), _) ← ((Key.a1Stmt type).run' {} {}).toIO ctx { env }
    match res with
    | .ok k => return (Json.mkObj [("a1", k)], match stats with | some s => s.toJson | none => Json.null)
    | .error e => return (Json.mkObj [("a1err", e)], Json.null)
  catch e =>
    return (Json.mkObj [("a1err", s!"exception: {e}")], Json.null)

unsafe def main (args : List String) : IO UInt32 := do
  let l1 := args.contains "--l1"
  let rec hb : List String → Nat
    | "--heartbeats" :: n :: _ => n.toNat?.getD 200000
    | _ :: r => hb r
    | [] => 200000
  let heartbeats := hb args
  let positional := args.filter (!·.startsWith "--") |>.filter (·.toNat?.isNone)
  let [dir, mod, namesPath, outPath] := positional
    | IO.eprintln "usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson> [--l1] [--heartbeats N]"
      return 1
  let t0 ← IO.monoMsNow
  searchPathRef.set [System.FilePath.mk dir]
  -- L0 needs only kernel constants. L1 needs the elaborator's environment extensions
  -- (instances, reducibility, …), restored by the replay step.
  if l1 then enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := l1)
  IO.eprintln s!"imported {mod} in {(← IO.monoMsNow) - t0} ms"
  let t1 ← IO.monoMsNow
  let mut count := 0
  let mut a1ok := 0
  let h ← IO.FS.Handle.mk outPath .write
  for line in (← IO.FS.lines namesPath) do
    if line.isEmpty then continue
    let some j := (Json.parse line).toOption | IO.eprintln s!"bad line: {line}"; continue
    let (obj, nameJson) := match j with
      | .arr _ => (Json.mkObj [("n", j)], j)
      | _ => (j, (j.getObjVal? "n").toOption.getD Json.null)
    let mut out := obj
    match nameOfJson? nameJson >>= env.find? with
    | none => out := out.setObjVal! "err" "constant not found"
    | some ci =>
      match Key.a0Stmt ci.type with
      | .ok k => out := out.setObjVal! "key" k
      | .error e => out := out.setObjVal! "err" e
      if l1 then
        let (res, stats) ← a1Of env heartbeats ci.type
        if let .ok k := res.getObjVal? "a1" then
          out := out.setObjVal! "a1" k
          out := out.setObjVal! "l1" stats
          a1ok := a1ok + 1
        if let .ok e := res.getObjVal? "a1err" then
          out := out.setObjVal! "a1err" e
    h.putStrLn out.compress
    count := count + 1
    if l1 && count % 1000 == 0 then
      IO.eprintln s!"  {count} statements, {a1ok} with L1 ({(← IO.monoMsNow) - t1} ms)"
  IO.eprintln s!"{count} statements written to {outPath} in {(← IO.monoMsNow) - t1} ms \
    {if l1 then s!"({a1ok} with an L1 key)" else ""}"
  return 0
