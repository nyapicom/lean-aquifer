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
With `--mod-locals <path>` (with `--collect`), also writes `{"mod": [...], "n": [...]}` lines for
incremental per-module caching.

With `--compile <src.lean> <ModName> <Prefix> <olean-out> <names-out> <local-out> <keys-out>
  [--ilean <ilean-out>] [--l1] [--l2] [--heartbeats N] [-D<opt>=<val> ...]`,
elaborates <src.lean> as <ModName>, writes <olean-out> (and optional <ilean-out>), and in the same
process collects <ModName>'s theorems/constants under <Prefix> and computes their statement keys
(one Mathlib import instead of build + umbrella + keys; fix cycle 23).

With `--umbrella <olean-out> <ModName> [<Imp1> ...]`, writes an empty umbrella `.olean` importing
`Init` and the listed modules without importing them (fix cycle 23).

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

def nameComponents (n : Name) : Array Json :=
  n.components.toArray.map fun c => match c with
    | .num _ i => toJson i
    | c => toJson c.toString

/-- Equation lemmas Lean generates for a definition (`sidonWindow.eq_1`, `eq_def`):
they restate the definition and showed up in `search` with the section's docstring. -/
def isEqnLemma (n : Name) : Bool :=
  match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
  | _ => false

/-- Collect theorems (`{"n", "mod"}` lines) and all constants (corpus-local JSON arrays) from one
module's declarations under namespace prefix `pre`. -/
def collectDecls (pre mod : Name) (decls : Array (Name × ConstantInfo)) :
    Array String × Array String := Id.run do
  let mut names := #[]
  let mut locals := #[]
  for (n, ci) in decls do
    locals := locals.push (Json.arr (nameComponents n)).compress
    if ci matches .thmInfo _ && !n.isInternal && !isEqnLemma n && pre.isPrefixOf n then
      names := names.push (Json.mkObj [("n", Json.arr (nameComponents n)),
        ("mod", Json.arr (nameComponents mod))]).compress
  return (names.qsort, locals.qsort)

/-- The constants of the modules under `pre` (dogfood/memo_sync.py, was dogfood/memo_names.lean):
the theorems to key (`{"n", "mod"}` lines), all constants (the corpus-local set), and
module-tagged constants (`{"mod", "n"}`), each sorted. -/
def collectModule (env : Environment) (pre : Name) :
    Array String × Array String × Array String := Id.run do
  let mut names := #[]
  let mut locals := #[]
  let mut modLocals := #[]
  -- only the modules' own constants, not all of `env.constants` (2026-12-16-erdos83-ak.md friction 12)
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless pre.isPrefixOf mod do continue
    for n in data.constNames, ci in data.constants do
      let nc := Json.arr (nameComponents n)
      locals := locals.push nc.compress
      modLocals := modLocals.push (Json.mkObj [("mod", Json.arr (nameComponents mod)), ("n", nc)]).compress
      if ci matches .thmInfo _ && !n.isInternal && !isEqnLemma n && pre.isPrefixOf n then
        names := names.push (Json.mkObj [("n", nc),
          ("mod", Json.arr (nameComponents mod))]).compress
  return (names.qsort, locals.qsort, modLocals.qsort)

def a1Key (e : Expr) : Except String String := do
  let bytes ← Serialize.canonicalBytes "a1" Serialize.constRefByName (L0.normalize e)
  return s!"a1:stmt:{Base32.encode (Sha256.hash bytes)}"

def writeLines (path : String) (lines : Array String) : IO Unit :=
  IO.FS.writeFile path (if lines.isEmpty then "" else String.intercalate "\n" lines.toList ++ "\n")

def keyStatements (env : Environment) (lines : Array String) (outPath : String)
    (l1 l2 : Bool) (heartbeats : Nat) (localSet : Option NameSet) : IO (Nat × Nat) := do
  let hctx? := localSet.map fun s => ({ env, isLocal := s.contains } : Hybrid.Ctx)
  let mut hcache : Hybrid.Cache := {}
  let t1 ← IO.monoMsNow
  let mut count := 0
  let mut a1ok := 0
  let h ← IO.FS.Handle.mk outPath .write
  for line in lines do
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
  return (count, a1ok)

def parseOpt (opts : Options) (kv : String) : Options :=
  match kv.splitOn "=" with
  | [k, "true"] => opts.set k.toName true
  | [k, "false"] => opts.set k.toName false
  | [k, v] =>
    match v.toNat? with
    | some n => opts.set k.toName n
    | none => opts.set k.toName v
  | _ => opts

def ensureParentDir (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent

def runUmbrella (rest : List String) : IO UInt32 := do
  let oleanPath :: modStr :: imps := rest
    | IO.eprintln "usage: aquifer-keys --umbrella <olean-out> <ModName> [<Imp1> ...]"
      return 1
  let out := System.FilePath.mk oleanPath
  ensureParentDir out
  let tmp := System.FilePath.mk (oleanPath ++ ".tmp")
  let imports : Array Import := #[{ module := `Init }] ++ imps.toArray.map fun m => { module := m.toName }
  let md : ModuleData := {
    isModule := false
    imports := imports
    constNames := #[]
    constants := #[]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData tmp modStr.toName md
  IO.FS.rename tmp out
  return 0

unsafe def runCompile (rest : List String) : IO UInt32 := do
  let mut l1 := false
  let mut l2 := false
  let mut heartbeats := 200000
  let mut ilean? : Option String := none
  let mut opts : Options := {}
  let mut pos : List String := []
  let mut it := rest
  while !it.isEmpty do
    match it with
    | "--l1" :: r => l1 := true; it := r
    | "--l2" :: r => l2 := true; l1 := true; it := r
    | "--heartbeats" :: n :: r => heartbeats := n.toNat?.getD 200000; it := r
    | "--ilean" :: p :: r => ilean? := some p; it := r
    | a :: r =>
      if a.startsWith "-D" then
        opts := parseOpt opts (a.drop 2).toString
      else
        pos := pos ++ [a]
      it := r
    | [] => break
  let [srcPath, modStr, preStr, oleanPath, namesPath, localPath, keysPath] := pos
    | IO.eprintln "usage: aquifer-keys --compile <src.lean> <ModName> <Prefix> <olean-out> <names-out> <local-out> <keys-out> [--ilean <path>] [--l1] [--l2] [--heartbeats N] [-Dk=v ...]"
      return 1
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile srcPath
  let modName := modStr.toName
  let preName := preStr.toName
  let oleanOut := System.FilePath.mk oleanPath
  ensureParentDir oleanOut
  let oleanTmp := System.FilePath.mk (oleanPath ++ ".tmp")
  let ileanTmp? ← match ilean? with
    | none => pure none
    | some p => do
      ensureParentDir (System.FilePath.mk p)
      pure (some (System.FilePath.mk (p ++ ".tmp")))
  let env? ← Elab.runFrontend input opts srcPath modName
    (oleanFileName? := some oleanTmp) (ileanFileName? := ileanTmp?)
  let some env := env? | return 1
  IO.FS.rename oleanTmp oleanOut
  if let (some tmp, some p) := (ileanTmp?, ilean?) then
    IO.FS.rename tmp (System.FilePath.mk p)
  IO.eprintln s!"compiled {modStr} in {(← IO.monoMsNow) - t0} ms"
  let kenv := env.toKernelEnv
  let decls : Array (Name × ConstantInfo) :=
    kenv.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) #[]
  let (names, locals) := collectDecls preName modName decls
  writeLines namesPath names
  writeLines localPath locals
  IO.eprintln s!"{names.size} theorems, {locals.size} constants"
  let mut localSet : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if preName.isPrefixOf mod then
      for n in data.constNames do
        localSet := localSet.insert n
  for (n, _) in decls do
    localSet := localSet.insert n
  let _ ← keyStatements env names keysPath l1 l2 heartbeats (some localSet)
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "--umbrella" :: rest => return ← runUmbrella rest
  | "--compile" :: rest => return ← runCompile rest
  | _ => pure ()
  let mut l1 := false
  let mut l2 := false
  let mut collect := false
  let mut heartbeats := 200000
  let mut local? : Option String := none
  let mut modLocals? : Option String := none
  let mut pos : List String := []
  let mut it := args
  while !it.isEmpty do
    match it with
    | "--l1" :: r => l1 := true; it := r
    | "--l2" :: r => l2 := true; l1 := true; it := r
    | "--collect" :: r => collect := true; it := r
    | "--heartbeats" :: n :: r => heartbeats := n.toNat?.getD 200000; it := r
    | "--local" :: p :: r => local? := some p; it := r
    | "--mod-locals" :: p :: r => modLocals? := some p; it := r
    | a :: r => pos := pos ++ [a]; it := r
    | [] => break
  let [dir, mod, namesPath, outPath] := pos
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
    let (names, locals, modLocals) := collectModule env mod.toName
    writeLines namesPath names
    writeLines localPath locals
    if let some mp := modLocals? then
      writeLines mp modLocals
    IO.eprintln s!"{names.size} theorems, {locals.size} constants"
  let localSet ← match local? with
    | none => pure (none : Option NameSet)
    | some p => do
      let mut s : NameSet := {}
      for line in (← IO.FS.lines p) do
        if let some n := (Json.parse line).toOption >>= nameOfJson? then s := s.insert n
      IO.eprintln s!"{s.size} corpus-local constants"
      pure (some s)
  let _ ← keyStatements env (← IO.FS.lines namesPath) outPath l1 l2 heartbeats localSet
  return 0
