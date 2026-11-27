/-
`search` by goal (ADR 0010 §4): a discrimination tree over the conclusions of the served
statements, as in Mathlib's `exact?`. A candidate is kept when its conclusion unifies with the goal's
conclusion; instance arguments are synthesized and the remaining hypotheses are closed from the
goal's hypotheses when possible. What is left are the new goals of `apply`.
-/
import Aquifer.Serve.Index

open Lean Meta

namespace Aquifer.Serve

/-- `x`, or `h` if `x` throws, including runtime exceptions (recursion depth, heartbeats). -/
def catchAll (x : MetaM α) (h : MetaM α) : MetaM α :=
  tryCatchRuntimeEx x fun _ => h

/-- Number of keys of a path that constrain the match (not a wildcard or an opaque term). A
conclusion such as `?a = ?b` or `?a ≤ ?b` has specificity 2 (the relation and the type). -/
def specificity (keys : Array DiscrTree.Key) : Nat :=
  keys.foldl (fun n k => match k with | .star | .other => n | _ => n + 1) 0

/-- Candidates that leave goals are kept only when their conclusion is at least this specific;
otherwise every `a ≤ b` lemma with hypotheses would match every inequality. -/
def minSpecificity : Nat := 3

/-- Index the conclusions of `entries` (indices into the array). Conclusions that are a bare
metavariable (`∀ p : Prop, p → …`) would match every goal and are left out. -/
def buildTree (env : Environment) (entries : Array Entry) :
    MetaM (DiscrTree Nat × Std.HashMap Nat Nat) := do
  let mut d : DiscrTree Nat := {}
  let mut spec : Std.HashMap Nat Nat := {}
  for i in [:entries.size] do
    let some ci := env.find? entries[i]!.name | continue
    -- `tryCatchRuntimeEx`: also skip entries that hit the recursion or heartbeat limit
    let keys ← catchAll
      (withNewMCtxDepth do
        let (_, _, concl) ← forallMetaTelescopeReducing ci.type
        withReducible <| DiscrTree.mkPath concl)
      (pure #[])
    if keys.isEmpty || keys == #[.star] then continue
    d := d.insertCore keys i
    spec := spec.insert i (specificity keys)
  return (d, spec)

structure Candidate where
  idx : Nat
  /-- Hypotheses left for `apply` (0: `exact` works). -/
  newGoals : Nat
  specificity : Nat
  deriving Inhabited

/-- Try one candidate against `target` under the local hypotheses `hyps`. -/
def tryCandidate (name : Name) (hyps : Array Expr) (target : Expr) : MetaM (Option Nat) := do
  let s ← saveState
  catchAll (do
    let ci ← getConstInfo name
    let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
    let (args, binfos, concl) ← forallMetaTelescopeReducing (ci.type.instantiateLevelParams ci.levelParams us)
    unless ← isDefEq concl target do
      s.restore; return none
    let mut left := 0
    for a in args, bi in binfos do
      if ← a.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType a)
      if bi.isInstImplicit then
        match ← trySynthInstance ty with
        | .some inst => if ← isDefEq a inst then continue
        | _ => pure ()
      if ← isProp ty then
        if let some h ← hyps.findM? fun h => do isDefEq (← inferType h) ty then
          if ← isDefEq a h then continue
      left := left + 1
    s.restore
    return some left)
    (do s.restore; return none)

/-- Candidates for the closed statement `goal` (its leading `∀`/`→` become hypotheses). -/
def searchGoal (tree : DiscrTree Nat) (spec : Std.HashMap Nat Nat) (entries : Array Entry) (goal : Expr) (limit : Nat) :
    MetaM (Array Candidate) := do
  forallTelescopeReducing goal fun hyps target => do
    let cands ← withReducible <| tree.getMatch target
    let mut out : Array Candidate := #[]
    for i in cands do
      -- each candidate gets its own heartbeat budget
      let sp := spec.getD i 0
      if let some n ← withCurrHeartbeats (tryCandidate entries[i]!.name hyps target) then
        if n == 0 || sp ≥ minSpecificity then
          out := out.push { idx := i, newGoals := n, specificity := sp }
    -- `exact` first, then more specific conclusions, then fewer new goals
    let rank (c : Candidate) : List Nat :=
      [if c.newGoals == 0 then 0 else 1, 1000 - c.specificity, c.newGoals, c.idx]
    let sorted := out.qsort fun a b => rank a < rank b
    return sorted.extract 0 limit

end Aquifer.Serve
