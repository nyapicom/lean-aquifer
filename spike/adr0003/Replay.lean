/-
ADR 0003 spike: rebuild an Environment in the latest Lean from a lean4export NDJSON 3.1.0 file
produced under an older toolchain, then persist it as an .olean so that later runs only import it.

  replay build <export.ndjson> <out-dir> [--sidecar <sidecar.ndjson>] [--check <Const>]...
      Streams the export: each declaration is added to the kernel environment as soon as its line
      is read (no constant table is kept). Names, levels and expressions are kept in arrays indexed
      by their (dense) export index. Declarations are added without kernel checking (they were
      checked when the corpus was built). Theorems exported without a value (`--omit-proofs`) are
      added as axioms: Meta never unfolds theorem values, and proofs are irrelevant to statement IDs.
      Writes <out-dir>/AquiferReplay.olean.

  replay load <out-dir> [--normcheck <names> <out.ndjson>] [--check <Const>]...
      Imports <out-dir>/AquiferReplay.olean and runs the checks.
-/
import Lean
import Spike.NormCheck
import Spike.Restore

open Lean

namespace Aquifer.Spike.Replay

def timeMs (start : Nat) : IO Nat := return ((← IO.monoNanosNow) - start) / 1000000

def natAt (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def arrAt (j : Json) (k : String) : Except String (Array Json) := j.getObjValAs? (Array Json) k

structure Tables where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]

def Tables.name (t : Tables) (i : Nat) : Except String Name :=
  match t.names[i]? with | some n => .ok n | none => .error s!"name index {i} out of range"
def Tables.level (t : Tables) (i : Nat) : Except String Level :=
  match t.levels[i]? with | some l => .ok l | none => .error s!"level index {i} out of range"
def Tables.expr (t : Tables) (i : Nat) : Except String Expr :=
  match t.exprs[i]? with | some e => .ok e | none => .error s!"expr index {i} out of range"
def Tables.nameList (t : Tables) (js : Array Json) : Except String (List Name) :=
  js.toList.mapM fun j => do t.name (← j.getNat?)

def binderInfoOf : String → Except String BinderInfo
  | "default" => .ok .default | "implicit" => .ok .implicit
  | "strictImplicit" => .ok .strictImplicit | "instImplicit" => .ok .instImplicit
  | s => .error s!"bad binder info {s}"

def parseName (t : Tables) (j : Json) : Except String Name := do
  if let .ok d := j.getObjVal? "str" then
    return .str (← t.name (← natAt d "pre")) (← d.getObjValAs? String "str")
  let d ← j.getObjVal? "num"
  return .num (← t.name (← natAt d "pre")) (← natAt d "i")

def parseLevel (t : Tables) (j : Json) : Except String Level := do
  if let .ok d := j.getObjVal? "succ" then return .succ (← t.level (← d.getNat?))
  if let .ok d := j.getObjVal? "param" then return .param (← t.name (← d.getNat?))
  let (isMax, d) ← match j.getObjVal? "max" with
    | .ok d => pure (true, d)
    | .error _ => do pure (false, ← j.getObjVal? "imax")
  let #[a, b] ← d.getArr? | throw "bad max/imax"
  let a ← t.level (← a.getNat?)
  let b ← t.level (← b.getNat?)
  return if isMax then .max a b else .imax a b

/-- The (key, payload) of a line object, skipping the index key. -/
def payload (j : Json) (skip : String) : Option (String × Json) :=
  match j with
  | .obj kvs => kvs.toArray.find? (·.1 != skip)
  | _ => none

def parseExpr (t : Tables) (j : Json) : Except String Expr := do
  let some (k, d) := payload j "ie" | throw "bad expr line"
  match k with
  | "bvar" => return .bvar (← d.getNat?)
  | "sort" => return .sort (← t.level (← d.getNat?))
  | "const" =>
    let us ← (← arrAt d "us").toList.mapM fun u => do t.level (← u.getNat?)
    return .const (← t.name (← natAt d "name")) us
  | "app" => return .app (← t.expr (← natAt d "fn")) (← t.expr (← natAt d "arg"))
  | "lam" | "forallE" =>
    let n ← t.name (← natAt d "name")
    let ty ← t.expr (← natAt d "type")
    let b ← t.expr (← natAt d "body")
    let bi ← binderInfoOf (← d.getObjValAs? String "binderInfo")
    return if k == "lam" then .lam n ty b bi else .forallE n ty b bi
  | "letE" =>
    return .letE (← t.name (← natAt d "name")) (← t.expr (← natAt d "type"))
      (← t.expr (← natAt d "value")) (← t.expr (← natAt d "body")) (← d.getObjValAs? Bool "nondep")
  | "proj" =>
    return .proj (← t.name (← natAt d "typeName")) (← natAt d "idx") (← t.expr (← natAt d "struct"))
  | "natVal" =>
    let some n := (← d.getStr?).toNat? | throw "bad natVal"
    return .lit (.natVal n)
  | "strVal" => return .lit (.strVal (← d.getStr?))
  | "mdata" => return .mdata {} (← t.expr (← natAt d "expr"))
  | _ => throw s!"unknown expr kind {k}"

def hintsOf : Json → Except String ReducibilityHints
  | .str "opaque" => .ok .opaque
  | .str "abbrev" => .ok .abbrev
  | j => do return .regular (← natAt j "regular").toUInt32

def safetyOf : String → Except String DefinitionSafety
  | "unsafe" => .ok .unsafe | "safe" => .ok .safe | "partial" => .ok .partial
  | s => .error s!"bad safety {s}"

/-- The kernel declaration for one declaration line, if it introduces one. -/
def parseDecl (t : Tables) (k : String) (d : Json) : Except String (Option Declaration) := do
  let cval : Except String ConstantVal := do
    return { name := ← t.name (← natAt d "name"),
             levelParams := ← t.nameList (← arrAt d "levelParams"),
             type := ← t.expr (← natAt d "type") }
  match k with
  | "axiom" => return some (.axiomDecl { (← cval) with isUnsafe := ← d.getObjValAs? Bool "isUnsafe" })
  | "def" =>
    return some (.defnDecl { (← cval) with
      value := ← t.expr (← natAt d "value"), hints := ← hintsOf (← d.getObjVal? "hints"),
      safety := ← safetyOf (← d.getObjValAs? String "safety"), all := ← t.nameList (← arrAt d "all") })
  | "thm" =>
    match d.getObjVal? "value" with
    | .ok .null => return some (.axiomDecl { (← cval) with isUnsafe := false })
    | _ => return some (.thmDecl { (← cval) with
        value := ← t.expr (← natAt d "value"), all := ← t.nameList (← arrAt d "all") })
  | "opaque" =>
    return some (.opaqueDecl { (← cval) with
      value := ← t.expr (← natAt d "value"),
      isUnsafe := (d.getObjValAs? Bool "isUnsafe").toOption.getD false,
      all := ← t.nameList (← arrAt d "all") })
  | "quot" =>
    return if (← d.getObjValAs? String "kind") == "type" then some .quotDecl else none
  | "inductive" =>
    let types ← arrAt d "types"
    let ctors ← arrAt d "ctors"
    let some t0 := types[0]? | throw "inductive without types"
    let lparams ← t.nameList (← arrAt t0 "levelParams")
    let nparams ← natAt t0 "numParams"
    let isUnsafe ← t0.getObjValAs? Bool "isUnsafe"
    let ctorTable ← ctors.toList.mapM fun c => do
      return (← t.name (← natAt c "name"), ← t.expr (← natAt c "type"))
    let itypes ← types.toList.mapM fun ty => do
      let ctorNames ← t.nameList (← arrAt ty "ctors")
      let cs ← ctorNames.mapM fun cn => do
        let some (_, cty) := ctorTable.find? (·.1 == cn) | throw s!"missing constructor {cn}"
        pure ({ name := cn, type := cty } : Constructor)
      pure ({ name := ← t.name (← natAt ty "name"), type := ← t.expr (← natAt ty "type"),
              ctors := cs } : InductiveType)
    return some (.inductDecl lparams nparams itypes isUnsafe)
  | _ => throw s!"unknown declaration kind {k}"

/-- Auxiliary theorems that Lean creates on demand under reserved names (`f.congr_simp`,
`f.hcongr_N`) together with an environment-extension entry. Replaying the theorem without the entry
makes `simp` panic (`mkCongrSimpForConst?`), so they are skipped and Lean regenerates them. -/
def isRegeneratedAux : Name → Bool
  | .str _ s => s == "congr_simp" || s.startsWith "hcongr_"
  | _ => false

structure Stats where
  lines : Nat := 0
  decls : Nat := 0
  thmsAsAxioms : Nat := 0
  regenerated : Nat := 0
  failures : Array String := #[]

/-- Stream an export file into a kernel environment. -/
def streamExport (path : String) : IO (Kernel.Environment × Stats) := do
  let h ← IO.FS.Handle.mk path .read
  let _meta ← h.getLine
  let mut t : Tables := {}
  let mut kenv := (← mkEmptyEnvironment).toKernelEnv
  let mut st : Stats := {}
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    st := { st with lines := st.lines + 1 }
    let lineNo := st.lines
    let j ← match Json.parse line with
      | .ok j => pure j
      | .error e => throw <| IO.userError s!"line {lineNo}: {e}"
    if (j.getObjVal? "in").isOk then
      match parseName t j with
      | .ok n => t := { t with names := t.names.push n }
      | .error e => throw <| IO.userError s!"line {lineNo}: {e}"
    else if (j.getObjVal? "il").isOk then
      match parseLevel t j with
      | .ok l => t := { t with levels := t.levels.push l }
      | .error e => throw <| IO.userError s!"line {lineNo}: {e}"
    else if (j.getObjVal? "ie").isOk then
      match parseExpr t j with
      | .ok e => t := { t with exprs := t.exprs.push e }
      | .error e => throw <| IO.userError s!"line {lineNo}: {e}"
    else
      let some (k, d) := payload j "" | throw <| IO.userError s!"line {lineNo}: empty object"
      match parseDecl t k d with
      | .error e => st := { st with failures := st.failures.push s!"line {lineNo} ({k}): {e}" }
      | .ok none => pure ()
      | .ok (some decl) =>
        if decl.getNames.any isRegeneratedAux then
          -- regenerated on demand by Lean (with their side tables); a replayed copy lacks them
          st := { st with regenerated := st.regenerated + 1 }
          continue
        if k == "thm" && decl matches .axiomDecl _ then
          st := { st with thmsAsAxioms := st.thmsAsAxioms + 1 }
        match Kernel.Environment.addDeclWithoutChecking kenv decl with
        | .ok kenv' =>
          kenv := kenv'
          st := { st with decls := st.decls + 1 }
        | .error e =>
          let msg ← (e.toMessageData {}).toString
          st := { st with failures := st.failures.push s!"line {lineNo} ({k}): {msg}" }
  return (kenv, st)

def ctx : Core.Context := { fileName := "<replay>", fileMap := default, maxHeartbeats := 0 }

/-- Debug: print the elaborator-level information restored for a constant. -/
def dump (env : Environment) (n : Name) : IO Unit := do
  IO.println s!"== {n}"
  IO.println s!"  struct fields: {(getStructureInfo? env n).map (·.fieldNames)}"
  IO.println s!"  struct fieldInfo order: {(getStructureInfo? env n).map (·.fieldInfo.map (·.fieldName))}"
  IO.println s!"  proj: {(env.getProjectionFnInfo? n).map fun p => (p.ctorName, p.numParams, p.i, p.fromClass)}"
  IO.println s!"  matcher: {repr (Meta.Match.Extension.getMatcherInfo? env n)}"
  IO.println s!"  reducibility: {repr (getReducibilityStatusCore env n)}"
  if let some ci := env.find? n then
    IO.println s!"  type: {ci.type}"
    if let some v := ci.value? then IO.println s!"  value: {v}"
  let act : MetaM Unit := do
    let some ci := (← getEnv).find? n | return
    if let some v := ci.value? then
      let r ← Meta.withReducible <| Meta.reduce v (explicitOnly := false) (skipTypes := false) (skipProofs := true)
      IO.println s!"  reduce(value) at reducible: {r}"
  try
    let _ ← (act.run' {} {}).toIO ctx { env }
  catch e => IO.println s!"  reduce failed: {e}"

def runChecks (env : Environment) (checks : Array Name) : IO Unit := do
  for c in checks do
    let act : MetaM Unit := do
      let some ci := (← getEnv).find? c | throwError "not found: {c}"
      let _ ← Meta.inferType ci.type
      let w ← Meta.withReducible <| Meta.whnf ci.type
      IO.println s!"check {c}: inferType ok, whnfR head = {w.getAppFn.constName?}"
    try
      let _ ← (act.run' {} {}).toIO ctx { env }
    catch e => IO.println s!"check {c}: FAILED {e}"

def build (path outDir : String) (sidecar? : Option String) (checks : Array Name) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let (kenv, st) ← streamExport path
  IO.println s!"streamed {st.lines} lines, added {st.decls} declarations ({st.thmsAsAxioms} theorems as axioms, {st.regenerated} on-demand auxiliary theorems skipped) in {← timeMs t0} ms"
  IO.println s!"failures: {st.failures.size}"
  for f in st.failures[:20] do IO.println s!"  {f}"
  let mut env := Environment.ofKernelEnv kenv
  if let some p := sidecar? then
    let t1 ← IO.monoNanosNow
    let records := (← IO.FS.lines p).filter (!·.isEmpty) |>.filterMap fun l => (Json.parse l).toOption
    let act : MetaM ((Nat × Array String) × Environment) := do
      let r ← Aquifer.Spike.restore records
      return (r, ← getEnv)
    let (((ninst, errs), env'), _) ← (act.run' {} {}).toIO ctx { env }
    env := env'
    IO.println s!"sidecar: {records.size} records, {ninst} instances restored, {errs.size} errors in {← timeMs t1} ms"
    for e in errs[:10] do IO.println s!"  {e}"
    IO.FS.createDirAll outDir
    IO.FS.writeFile (System.FilePath.mk outDir / "sidecar-errors.txt") ("\n".intercalate errs.toList ++ "\n")
  runChecks env checks
  let t2 ← IO.monoNanosNow
  IO.FS.createDirAll outDir
  let out := System.FilePath.mk outDir / "AquiferReplay.olean"
  writeModule (env.setMainModule `AquiferReplay) out
  IO.println s!"wrote {out} in {← timeMs t2} ms"
  return 0

unsafe def load (outDir : String) (normcheck? : Option (String × String)) (checks : Array Name) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  searchPathRef.set [System.FilePath.mk outDir]
  -- needed for `loadExts := true`, without which instance/class/reducibility state stays empty
  enableInitializersExecution
  let env ← importModules #[{ module := `AquiferReplay }] {} (loadExts := true)
  IO.println s!"imported in {← timeMs t0} ms"
  for c in checks do dump env c
  if let some (i, o) := normcheck? then
    let t1 ← IO.monoNanosNow
    let targets := (← IO.FS.lines i).filter (!·.isEmpty) |>.map Aquifer.Spike.parseNameLine
    let act : MetaM (Array Json) := targets.mapM Aquifer.Spike.normCheck
    let (out, _) ← (act.run' {} {}).toIO ctx { env }
    IO.FS.withFile o .write fun h => out.forM fun j => h.putStrLn j.compress
    IO.println s!"normcheck: {o} ({out.size} names) in {← timeMs t1} ms"
  return 0

end Aquifer.Spike.Replay

open Aquifer.Spike.Replay in
unsafe def main (args : List String) : IO UInt32 := do
  let rec opts : List String → Option String → Option (String × String) → Array Name →
      Option String × Option (String × String) × Array Name
    | "--sidecar" :: p :: r, _, nc, cs => opts r (some p) nc cs
    | "--normcheck" :: i :: o :: r, sc, _, cs => opts r sc (some (i, o)) cs
    | "--check" :: c :: r, sc, nc, cs => opts r sc nc (cs.push c.toName)
    | _ :: r, sc, nc, cs => opts r sc nc cs
    | [], sc, nc, cs => (sc, nc, cs)
  match args with
  | "build" :: path :: outDir :: rest =>
    let (sc, _, cs) := opts rest none none #[]
    build path outDir sc cs
  | "load" :: outDir :: rest =>
    let (_, nc, cs) := opts rest none none #[]
    load outDir nc cs
  | _ =>
    IO.eprintln "usage: replay build <export.ndjson> <out-dir> [--sidecar f] [--check C]...\n       replay load <out-dir> [--normcheck names out] [--check C]..."
    return 1
