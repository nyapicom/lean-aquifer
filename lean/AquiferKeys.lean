/-
aquifer-keys: compute statement keys for constants of an environment rebuilt by the replay step
(ADR 0003), or of any module on the search path.

Usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson> [--l1] [--heartbeats N]
                    [--local <local-names.ndjson>]

`names.ndjson` has one JSON line per constant: either a name as a component array, or an object
with an `"n"` field holding one (other fields are copied to the output). Each output line is the
input object plus `"key"` (the `a0` key) or `"err"`. With `--l1`, also `"a1"` and `"l1"` (stats),
or `"a1err"` when L1 was skipped (the statement then only has its `a0` key).
With `--local`, also the hybrid keys `"h0"` (and `"h1"` with `--l1`; ADR 0006): the file lists the
corpus-local constants (one JSON component array per line); all others are library constants.
With `--l2` (implies `--l1`, needs `--local`), also `"h2"` (ADR 0009), or `"h2err"`.

With `--collect` (needs `--local`), <names.ndjson> and the `--local` file are first written from the
imported modules under <Module> (the memo: dogfood/memo_sync.py): the theorems named under <Module>
(not internal, not equation lemmas), one `{"n": [...], "mod": [...]}` per line, and every constant
of those modules. One import instead of two: the import is most of the time (fix cycle 21).

If <olean-dir> is `-`, the search path is taken from `LEAN_PATH` (run under `lake env` to use a
project's own build, when it uses the normalizer's Lean version).
-/
import Aquifer.Core.Key
import Aquifer.Core.Hybrid
import Aquifer.Core.L2

open Lean Aquifer

def nameOfJson? (j : Json) : Option Name := do
  let .arr cs := j | none
  cs.foldlM (init := Name.anonymous) fun n c =>
    match c with
    | .str s => some (.str n s)
    | .num i => if i.exponent == 0 && i.mantissa ≥ 0 then some (.num n i.mantissa.toNat) else none
    | _ => none

/-- L1 form of one statement, with a fresh heartbeat budget: the normal form and its stats, or
the reason L1 was skipped. -/
def l1Of (env : Environment) (heartbeats : Nat) (type : Expr) : IO (Except String (Expr × L1.Stats)) := do
  let ctx : Core.Context := {
    fileName := "<aquifer-keys>", fileMap := default,
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats }
  try
    let (outcome, _) ← ((L1.normalize type).run' {} {}).toIO ctx { env }
    match outcome with
    | .ok e stats => return .ok (e, stats)
    | .skipped r => return .error s!"L1 skipped: {r}"
  catch e =>
    return .error s!"exception: {e}"

/-- L2 form of an L1-normalized statement, with a fresh heartbeat budget. -/
def l2Of (env : Environment) (heartbeats : Nat) (isLocal : Name → Bool) (t : Expr) :
    IO (Except String Expr) := do
  let ctx : Core.Context := {
    fileName := "<aquifer-keys>", fileMap := default,
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats }
  try
    let (outcome, _) ← ((L2.normalize isLocal t).run' {} {}).toIO ctx { env }
    match outcome with
    | .ok e => return .ok e
    | .skipped r => return .error s!"L2 skipped: {r}"
  catch e =>
    return .error s!"exception: {e}"

/-- The constants of the modules under `pre` (dogfood/memo_sync.py, was dogfood/memo_names.lean):
the theorems to key (`{"n", "mod"}` lines) and all constants (the corpus-local set), each sorted. -/
def collectModule (env : Environment) (pre : Name) : Array String × Array String := Id.run do
  let mut names := #[]
  let mut locals := #[]
  -- only the modules' own constants, not all of `env.constants` (2026-12-16-erdos83-ak.md friction 12)
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless pre.isPrefixOf mod do continue
    for n in data.constNames, ci in data.constants do
      locals := locals.push (Json.arr (nameComponents n)).compress
      -- not the equation lemmas Lean generates for a definition (`sidonWindow.eq_1`, `eq_def`):
      -- they restate the definition and showed up in `search` with the section's docstring
      let eqn := match n with
        | .str _ s => s == "eq_def" || s == "eq_unfold" ||
            (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
        | _ => false
      if ci matches .thmInfo _ && !n.isInternal && !eqn && pre.isPrefixOf n then
        names := names.push (Json.mkObj [("n", Json.arr (nameComponents n)),
          ("mod", Json.arr (nameComponents mod))]).compress
  return (names.qsort, locals.qsort)
where
  nameComponents (n : Name) : Array Json :=
    n.components.toArray.map fun c => match c with
      | .num _ i => toJson i
      | c => toJson c.toString

def a1Key (e : Expr) : Except String String := do
  let bytes ← Serialize.canonicalBytes "a1" Serialize.constRefByName (L0.normalize e)
  return s!"a1:stmt:{Base32.encode (Sha256.hash bytes)}"

unsafe def main (args : List String) : IO UInt32 := do
  let l2 := args.contains "--l2"
  let l1 := args.contains "--l1" || l2
  let collect := args.contains "--collect"
  let rec hb : List String → Nat
    | "--heartbeats" :: n :: _ => n.toNat?.getD 200000
    | _ :: r => hb r
    | [] => 200000
  let heartbeats := hb args
  let rec localFile : List String → Option String
    | "--local" :: p :: _ => some p
    | _ :: r => localFile r
    | [] => none
  let local? := localFile args
  let positional := args.filter (!·.startsWith "--") |>.filter (·.toNat?.isNone)
    |>.filter (some · != local?)
  let [dir, mod, namesPath, outPath] := positional
    | IO.eprintln "usage: aquifer-keys <olean-dir> <Module> <names.ndjson> <out.ndjson> [--l1] [--heartbeats N]"
      return 1
  let t0 ← IO.monoMsNow
  if dir == "-" then initSearchPath (← findSysroot) else searchPathRef.set [System.FilePath.mk dir]
  -- L0 needs only kernel constants. L1 needs the elaborator's environment extensions
  -- (instances, reducibility, …), restored by the replay step.
  if l1 then enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := l1)
  IO.eprintln s!"imported {mod} in {(← IO.monoMsNow) - t0} ms"
  if collect then
    let some localPath := local? | IO.eprintln "--collect needs --local"; return 1
    let (names, locals) := collectModule env mod.toName
    IO.FS.writeFile namesPath (String.intercalate "\n" names.toList ++ "\n")
    IO.FS.writeFile localPath (String.intercalate "\n" locals.toList ++ "\n")
    IO.eprintln s!"{names.size} theorems, {locals.size} constants"
  let localSet ← match local? with
    | none => pure (none : Option NameSet)
    | some p => do
      let mut s : NameSet := {}
      for line in (← IO.FS.lines p) do
        if let some n := (Json.parse line).toOption >>= nameOfJson? then s := s.insert n
      IO.eprintln s!"{s.size} corpus-local constants"
      pure (some s)
  let hctx? := localSet.map fun s => ({ env, isLocal := s.contains } : Hybrid.Ctx)
  let mut hcache : Hybrid.Cache := {}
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
      if let some hctx := hctx? then
        match ((Hybrid.stmtKey "h0" ci.type).run hctx).run hcache with
        | .ok (k, c) => out := out.setObjVal! "h0" k; hcache := c
        | .error e => out := out.setObjVal! "h0err" e
      if l1 then
        match ← l1Of env heartbeats ci.type with
        | .ok (e, stats) =>
          match a1Key e with
          | .ok k => out := out.setObjVal! "a1" k; a1ok := a1ok + 1
          | .error err => out := out.setObjVal! "a1err" err
          out := out.setObjVal! "l1" stats.toJson
          if let some hctx := hctx? then
            match ((Hybrid.stmtKey "h1" e).run hctx).run hcache with
            | .ok (k, c) => out := out.setObjVal! "h1" k; hcache := c
            | .error err => out := out.setObjVal! "h1err" err
            if l2 then
              match ← l2Of env heartbeats hctx.isLocal e with
              | .ok e2 =>
                match ((Hybrid.stmtKey "h2" e2).run hctx).run hcache with
                | .ok (k, c) => out := out.setObjVal! "h2" k; hcache := c
                | .error err => out := out.setObjVal! "h2err" err
              | .error err => out := out.setObjVal! "h2err" err
        | .error err => out := out.setObjVal! "a1err" err
    h.putStrLn out.compress
    count := count + 1
    if l1 && count % 1000 == 0 then
      IO.eprintln s!"  {count} statements, {a1ok} with L1 ({(← IO.monoMsNow) - t1} ms)"
  IO.eprintln s!"{count} statements written to {outPath} in {(← IO.monoMsNow) - t1} ms \
    {if l1 then s!"({a1ok} with an L1 key)" else ""}"
  return 0
