/-
`check` (ADR 0010 §4): elaborate a Lean file on top of the environment already loaded by the
server, and report the messages and the axioms of each new declaration.

The file's imports must be modules of the loaded environment; they are not loaded again, and the
file sees the whole loaded environment (so a file that forgets an import may pass here). This keeps
the answer within seconds.
-/
import Lean

open Lean Elab

namespace Aquifer.Serve

/-- An axiom with the shape used by `native_decide` / `bv_decide` (Lean ≥ 4.2x): its name
has a `_native` component and its type is `e = true` for a `Bool` term `e`. The name and shape
alone do not prove that `e` evaluates to `true` (a file can declare such an axiom itself); before
accepting it, `e` and its origin must be checked (Q-TRUST-5, ADR 0012). -/
def isNativeAxiom (env : Environment) (n : Name) : Bool :=
  n.components.contains `_native &&
  match env.find? n with
  | some (.axiomInfo v) =>
    v.type.isAppOfArity ``Eq 3 && v.type.appFn!.appFn!.appArg! == mkConst ``Bool &&
      v.type.appArg! == mkConst ``Bool.true
  | _ => false

/-- Native-shaped axioms are not authenticated by their name or type. Keep their original
names in responses and withhold acceptance until their computation has been checked. -/
def axiomTrust (env : Environment) (axs : Array Name) : String := Id.run do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let legacyNative := #[`Lean.ofReduceBool, `Lean.trustCompiler]
  if axs.all standard.contains then return "L1"
  if axs.all (fun a => standard.contains a || legacyNative.contains a || isNativeAxiom env a) then
    return "unverified"
  return "rejected"

/-- Collection failures are errors, never evidence that a declaration uses no axioms. -/
def auditAxioms (collect : IO (Array Name)) : IO (Except String (Array Name)) := do
  try return .ok (← collect)
  catch e => return .error s!"axiom collection failed: {e}"

/-- An open goal in a checked file: its type (possibly with metavariables of `ctx.mctx`) in the
local context `lctx`. -/
structure GoalSite where
  ctx : ContextInfo
  lctx : LocalContext
  type : Expr
  line : Nat
  column : Nat := 0
  errorPos : Option String.Pos.Raw := none
  /-- "sorry" or "error". -/
  kind : String

/-- The open goals of a file, from its info trees: `sorry` terms with their expected type, and for
each error position the goal before the innermost tactic containing it. -/
def goalSites (trees : Array InfoTree) (fileMap : FileMap) (errorPos : Array String.Pos.Raw) :
    Array GoalSite := Id.run do
  let mut sorries : Array GoalSite := #[]
  -- tactic nodes with their source range, to find the innermost one at each error
  let mut tactics : Array (String.Pos.Raw × String.Pos.Raw × GoalSite) := #[]
  for t in trees do
    (sorries, tactics) := t.foldInfo (init := (sorries, tactics)) fun ctx info (ss, ts) =>
      match info with
      | .ofTermInfo ti =>
        if ti.stx.getKind == ``Lean.Parser.Term.sorry then
          match ti.expectedType?, ti.stx.getPos? with
          | some ty, some pos =>
            let site : GoalSite := { ctx, lctx := ti.lctx, type := ty, line := (fileMap.toPosition pos).line, kind := "sorry" }
            (ss.push site, ts)
          | _, _ => (ss, ts)
        else (ss, ts)
      | .ofTacticInfo ti =>
        match ti.goalsBefore, ti.stx.getPos?, ti.stx.getTailPos? with
        | g :: _, some a, some b =>
          match ti.mctxBefore.findDecl? g with
          | some d =>
            let pos := fileMap.toPosition a
            let site : GoalSite := {
              ctx := { ctx with mctx := ti.mctxBefore }, lctx := d.lctx
              type := d.type, line := pos.line, column := pos.column, kind := "error" }
            (ss, ts.push (a, b, site))
          | none => (ss, ts)
        | _, _, _ => (ss, ts)
      | _ => (ss, ts)
  let mut errs : Array GoalSite := #[]
  for p in errorPos do
    let inside := tactics.filter fun (a, b, _) => a ≤ p && p ≤ b
    if let some (_, _, site) := inside.foldl (init := none) fun best (a, b, s) =>
        match best with
        | some (a', b', _) => if b.byteIdx - a.byteIdx < b'.byteIdx - a'.byteIdx then some (a, b, s) else best
        | none => some (a, b, s) then
      errs := errs.push { site with errorPos := some p }
  return sorries ++ errs

structure CheckResult where
  ok : Bool
  messages : Array Json
  /-- New theorems and definitions with their axioms. -/
  decls : Array Json
  /-- The environment after the file (for `audit`). -/
  env : Environment
  /-- Places where the file leaves a goal open: each `sorry` (also the `sorry` tactic) and the
  innermost tactic at each error. Used to suggest stored results (ADR 0012). -/
  sites : Array GoalSite := #[]

/-- Columns of identifiers Lean resolved to locals on lines with errors. The same spelling
can also denote an open constant, so keep the source position of each occurrence. -/
private def localUseColumns (trees : Array InfoTree) (fileMap : FileMap)
    (errorLines : Std.HashSet Nat) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut columns : Std.HashMap Nat (Array Nat) := {}
  if errorLines.isEmpty then return columns
  for tree in trees do
    columns := tree.foldInfo (init := columns) fun _ info acc => Id.run do
      let .ofTermInfo ti := info | return acc
      unless ti.expr.isFVar && ti.stx.isIdent do return acc
      let some raw := ti.stx.getPos? (canonicalOnly := true) | return acc
      let pos := fileMap.toPosition raw
      unless errorLines.contains pos.line do return acc
      return acc.alter pos.line fun prev =>
        let cols := prev.getD #[]
        some (if cols.contains pos.column then cols else cols.push pos.column)
  return columns

/-- Names bound earlier in the same command as an error. Even if a tactic removes the
binder, it is still a better explanation of its spelling than a global name match. -/
private def earlierBinders (trees : Array InfoTree) (errors : Array String.Pos.Raw) :
    Std.HashMap String.Pos.Raw (Array String) := Id.run do
  let mut result := {}
  if errors.isEmpty then return result
  for tree in trees do
    let initial : Array (String.Pos.Raw × String.Pos.Raw) × Array (String.Pos.Raw × String) :=
      (#[], #[])
    let (commands, binders) := tree.foldInfo (init := initial) fun _ info (commands, binders) => Id.run do
      match info with
      | .ofCommandInfo ci =>
        let some start := ci.stx.getPos? | return (commands, binders)
        let some stop := ci.stx.getTailPos? | return (commands, binders)
        return (commands.push (start, stop), binders)
      | .ofTermInfo ti =>
        unless ti.isBinder && ti.expr.isFVar && ti.stx.isIdent do return (commands, binders)
        let some pos := ti.stx.getPos? (canonicalOnly := true) | return (commands, binders)
        return (commands, binders.push (pos, ti.stx.getId.eraseMacroScopes.toString))
      | _ => return (commands, binders)
    unless binders.isEmpty do
      for p in errors do
        if commands.any (fun (start, stop) => start ≤ p && p < stop) then
          let names := binders.foldl (fun names (pos, name) =>
            if pos < p && !names.contains name then names.push name else names) #[]
          unless names.isEmpty do
            result := result.insert p names
  return result

/-- Does `n` use one of `forbidden`, directly or through other constants? Library constants (from
modules whose root is in `libraryRoots`) are not traversed: they cannot depend on corpus
theorems. -/
partial def usesForbidden (env : Environment) (forbidden : NameSet) (n : Name) : Bool :=
  (go n).run' {} |>.run
where
  libraryRoots : List Name := [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible,
    `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]
  isLibrary (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => libraryRoots.contains (env.header.moduleNames[i.toNat]!).getRoot
    | none => false
  go (c : Name) : StateT NameSet Id Bool := do
    if forbidden.contains c then return true
    if (← get).contains c || isLibrary c then return false
    modify (·.insert c)
    let some ci := env.find? c | return false
    for d in ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[]) do
      if ← go d then return true
    return false

/-- Read profiler nodes without rendering their potentially large syntax messages. -/
private partial def profileNodes : MessageData → Array TraceData
  | .withContext _ msg | .withNamingContext _ msg | .tagged _ msg => profileNodes msg
  | .trace data _ children => children.foldl (fun acc child => acc ++ profileNodes child) #[data]
  | _ => #[]

private def rawHeartbeats (data : TraceData) : Nat :=
  (data.stopTime - data.startTime).toUInt64.toNat

def checkFile (env : Environment) (src : String) (opts : Options := {})
    (forbidden : NameSet := {}) (profileTimeouts := false) : IO (Except String CheckResult) := do
  let inputCtx := Parser.mkInputContext src "<check>"
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    return .error "could not parse the file header"
  let missing := Elab.HeaderSyntax.imports header (includeInit := false) |>.filter fun i =>
    (env.getModuleIdx? i.module).isNone
  unless missing.isEmpty do
    return .error s!"imports outside the served environment: {missing.map (·.module) |>.toList}"
  let s ← IO.processCommands inputCtx parserState (Command.mkState env {} opts)
  let cmd := s.commandState
  let errorPos := cmd.messages.toList.toArray.filterMap fun m =>
    if m.severity == .error then some (inputCtx.fileMap.ofPosition m.pos) else none
  let sites := goalSites cmd.infoState.trees.toArray inputCtx.fileMap errorPos
  let errorLines := cmd.messages.toList.foldl (init := ({} : Std.HashSet Nat)) fun lines m =>
    if m.severity == .error then lines.insert m.pos.line else lines
  let localUses := localUseColumns cmd.infoState.trees.toArray inputCtx.fileMap errorLines
  -- Only unknown identifiers can trigger a lookup for a binder that went out of scope.
  let diagnostics ← cmd.messages.toList.mapM fun m => do
    return (m, ← m.data.toString)
  -- Keep profiling out of the original elaboration: its overhead counts toward the budget.
  let profile ← if profileTimeouts && diagnostics.any (fun (m, text) =>
      m.severity == .error && text.contains "maxHeartbeats") then do
    let opts := trace.profiler.set opts true
    let opts := trace.profiler.useHeartbeats.set opts true
    let opts := trace.profiler.threshold.set opts 1000
    let profiled ← IO.processCommands inputCtx parserState (Command.mkState env {} opts)
    pure <| profiled.commandState.messages.toList.filter (·.data.isTrace)
  else pure []
  let unknownPositions := diagnostics.toArray.filterMap fun (m, text) =>
    if m.severity == .error && text.startsWith "Unknown identifier " then
      some (inputCtx.fileMap.ofPosition m.pos)
    else none
  let binders := earlierBinders cmd.infoState.trees.toArray unknownPositions
  let mut messages := #[]
  let mut ok := true
  for (m, text) in diagnostics do
    if m.severity == .error then ok := false
    let pos := m.pos
    let mut message := Json.mkObj [
      ("severity", match m.severity with | .error => "error" | .warning => "warning" | .information => "info"),
      ("line", pos.line), ("column", pos.column), ("text", text)]
    if m.severity == .error then
      if let some cols := localUses[pos.line]? then
        message := message.setObjVal! "local_use_columns" (toJson cols)
      if text.startsWith "Unknown identifier " then
        if let some name := (text.splitOn "`")[1]? then
          if (binders[inputCtx.fileMap.ofPosition pos]?.getD #[]).contains name then
            message := message.setObjVal! "earlier_local" (toJson name)
    if m.severity == .error && text.contains "maxHeartbeats" then
      let enclosing := profile.filter fun trace =>
        let offset := inputCtx.fileMap.ofPosition pos
        inputCtx.fileMap.ofPosition trace.pos ≤ offset &&
          trace.endPos.any (fun stop => offset ≤ inputCtx.fileMap.ofPosition stop)
      for trace in enclosing.reverse do
        let nodes := profileNodes trace.data
        if let some command := nodes.find? (·.cls == `Elab.command) then
          let ranked := nodes.filter fun node =>
            node.cls == `Elab.step && !node.tag.startsWith "Lean.Parser.Tactic.tacticSeq"
          let ranked := ranked.toList.mergeSort (fun a b => rawHeartbeats a ≥ rawHeartbeats b)
          message := message.setObjVal! "heartbeat_profile" (Json.mkObj [
            ("command_line", toJson trace.pos.line),
            ("command_raw_heartbeats", toJson (rawHeartbeats command)),
            ("tactics", toJson ((ranked.take 5).map fun step => Json.mkObj [
              ("kind", toJson step.tag), ("inclusive_raw_heartbeats", toJson (rawHeartbeats step))]))])
          break
    if m.severity == .error && (text.contains "maximum recursion depth" || text.contains "maxHeartbeats") then
      let raw := inputCtx.fileMap.ofPosition pos
      if let some site := sites.find? (·.errorPos == some raw) then
        message := message.setObjVal! "tactic" (Json.mkObj [("line", toJson site.line),
          ("column", toJson site.column)])
        try
          let goal ← site.ctx.runMetaM site.lctx do
            return toString (← Meta.ppExpr (← instantiateMVars site.type))
          message := message.setObjVal! "goal" (toJson (goal.take 600).toString)
        catch _ => pure ()
    messages := messages.push message
  let mut decls := #[]
  for (n, ci) in cmd.env.constants.map₂.toList do
    -- a private declaration is listed by its user name: `check(only)` reported the file's private
    -- structure as not elaborated, and its axioms went unaudited (Erdős 65 friction 10, 25, …)
    let user := (privateToUserName? n).getD n
    if user.isInternal then continue
    unless ci matches .thmInfo _ || ci matches .defnInfo _ ||
        ci matches .opaqueInfo _ || ci matches .axiomInfo _ || ci matches .inductInfo _ do continue
    let ctx : Core.Context := { fileName := "<check>", fileMap := default }
    let axs ← match ← auditAxioms (do
        let (a, _) ← (collectAxioms (m := CoreM) n).toIO ctx { env := cmd.env }
        pure a) with
      | .ok a => pure a
      | .error e => return .error s!"{n}: {e}"
    let trust := axiomTrust cmd.env axs
    unless trust == "L1" || trust == "L2" do ok := false
    let extra : List (String × Json) := if forbidden.isEmpty then [] else
      [("uses_forbidden", Json.bool (usesForbidden cmd.env forbidden n))]
    let base : List (String × Json) := [
      ("name", Json.str (toString user)),
      ("kind", Json.str (if ci matches .thmInfo _ then "theorem" else if ci matches .axiomInfo _ then "axiom"
        else if ci matches .inductInfo _ then "inductive" else "def")),
      ("trust", Json.str trust),
      ("axioms", toJson (axs.map toString))]
    -- the line of the name, where "declaration uses `sorry`" is reported: tells a declaration
    -- with its own `sorry` from one that only uses a `sorry` lemma (Python's `sorry_dependents`)
    let line : List (String × Json) := match declRangeExt.find? cmd.env n with
      | some r => [("line", toJson r.selectionRange.pos.line)]
      | none => []
    decls := decls.push <| Json.mkObj (extra ++ base ++ line)
  return .ok { ok, messages, decls, env := cmd.env, sites }

end Aquifer.Serve
