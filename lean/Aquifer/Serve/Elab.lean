/-
Elaborate a statement given as Lean source text, in the served environment (ADR 0010 §4).
-/
import Lean

open Lean Meta Elab

namespace Aquifer.Serve

/-- Elaborate `src` (a Lean term of type `Prop`, e.g. `∀ n : ℕ, n + 0 = n`) with the namespaces
`opens` opened. Universe metavariables become parameters `u_1`, `u_2`, …. Errors are returned
as text. -/
def elabStatement (env : Environment) (src : String) (opens : List Name)
    (heartbeats : Nat := 200000) : IO (Except String Expr) := do
  let stx ← match Parser.runParserCategory env `term src "<statement>" with
    | .ok s => pure s
    | .error e => return .error s!"parse error: {e}"
  let ctx : Core.Context := {
    fileName := "<statement>", fileMap := FileMap.ofString src,
    maxHeartbeats := heartbeats * 1000, initHeartbeats := ← IO.getNumHeartbeats,
    openDecls := opens.map (OpenDecl.simple · []),
    options := ({} : Options).setBool `autoImplicit false }
  let act : TermElabM Expr := do
    let t ← Term.withoutErrToSorry do
      let t ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars t
    let t ← Term.levelMVarToParam t
    let t ← instantiateMVars t
    if t.hasMVar then throwError "the statement has unresolved metavariables (add type ascriptions)"
    if t.hasFVar then throwError "the statement is not closed"
    unless ← isProp t do throwError "not a proposition: {t}"
    return t
  try
    let (t, st) ← ((act.run' {} {}).run' {} {}).toIO ctx { env }
    if st.messages.hasErrors then
      let msgs ← st.messages.toList.filterMapM fun m =>
        if m.severity == .error then some <$> m.toString else pure none
      return .error (String.intercalate "\n" msgs)
    return .ok t
  catch e =>
    return .error (toString e)

end Aquifer.Serve
