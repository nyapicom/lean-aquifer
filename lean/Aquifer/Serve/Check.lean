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

/-- An axiom added by `native_decide` / `bv_decide` (Lean ≥ 4.2x, `Lean.Meta.nativeEqTrue`): its name
has a `_native` component and its type is `e = true` for a `Bool` term `e`. The name and shape
alone do not prove that `e` evaluates to `true` (a file can declare such an axiom itself); before
registration (stage 3) `e` must be evaluated again (Q-TRUST-5). -/
def isNativeAxiom (env : Environment) (n : Name) : Bool :=
  n.components.contains `_native &&
  match env.find? n with
  | some (.axiomInfo v) =>
    v.type.isAppOfArity ``Eq 3 && v.type.appFn!.appFn!.appArg! == mkConst ``Bool &&
      v.type.appArg! == mkConst ``Bool.true
  | _ => false

structure CheckResult where
  ok : Bool
  messages : Array Json
  /-- New theorems and definitions with their axioms. -/
  decls : Array Json
  /-- The environment after the file (for `audit`). -/
  env : Environment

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

def checkFile (env : Environment) (src : String) (opts : Options := {})
    (forbidden : NameSet := {}) : IO (Except String CheckResult) := do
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
  let mut messages := #[]
  let mut ok := true
  for m in cmd.messages.toList do
    if m.severity == .error then ok := false
    let pos := m.pos
    messages := messages.push <| Json.mkObj [
      ("severity", match m.severity with | .error => "error" | .warning => "warning" | .information => "info"),
      ("line", pos.line), ("column", pos.column), ("text", ← m.data.toString)]
  let mut decls := #[]
  for (n, ci) in cmd.env.constants.map₂.toList do
    if n.isInternal then continue
    unless ci matches .thmInfo _ || ci matches .defnInfo _ do continue
    let ctx : Core.Context := { fileName := "<check>", fileMap := default }
    let axs ← try
        let (a, _) ← (collectAxioms (m := CoreM) n).toIO ctx { env := cmd.env }
        pure a
      catch _ => pure #[]
    if axs.contains ``sorryAx then ok := false
    -- report `native_decide` axioms under one name, like `Lean.ofReduceBool` before
    let axs := axs.map fun a => if isNativeAxiom cmd.env a then `Lean.Meta.nativeEqTrue else a
    let axs := axs.foldl (fun acc a => if acc.contains a then acc else acc.push a) #[]
    let extra : List (String × Json) := if forbidden.isEmpty then [] else
      [("uses_forbidden", Json.bool (usesForbidden cmd.env forbidden n))]
    let base : List (String × Json) := [
      ("name", Json.str (toString n)),
      ("kind", Json.str (if ci matches .thmInfo _ then "theorem" else "def")),
      ("axioms", toJson (axs.map toString))]
    decls := decls.push <| Json.mkObj (extra ++ base)
  return .ok { ok, messages, decls, env := cmd.env }

end Aquifer.Serve
