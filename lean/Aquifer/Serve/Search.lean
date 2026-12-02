/-
`search` by goal (ADR 0010 §4): a discrimination tree over the conclusions of the served
statements, as in Mathlib's `exact?`. A candidate is kept when its conclusion unifies with the goal's
conclusion; instance arguments are synthesized and the remaining hypotheses are closed from the
goal's hypotheses when possible. What is left are the new goals of `apply`.
-/
import Aquifer.Serve.Index
import Aquifer.Serve.Check
import Aquifer.Core.KernelCheck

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

/-- The arguments and conclusion of a statement's type. Binders hidden behind a definition are
exposed only when the definition is reducible: unfolding `IsSidon A` or `IsSmooth y 0` into their
`∀` bodies made every `Or` or `≤` goal match them, with conditions such as `k ∈ primeFactors 0`
left over (dogfood friction seen twice, 2026-12-02). -/
def conclusionTelescope (type : Expr) : MetaM (Array Expr × Array BinderInfo × Expr) :=
  withReducible <| forallMetaTelescopeReducing type

/-- Index the conclusions of `entries` (indices into the array). Conclusions that are a bare
metavariable (`∀ p : Prop, p → …`) would match every goal and are left out. -/
def buildTree (env : Environment) (entries : Array Entry) :
    MetaM (DiscrTree Nat × Std.HashMap Nat Nat) := do
  let mut d : DiscrTree Nat := {}
  let mut spec : Std.HashMap Nat Nat := {}
  for i in [:entries.size] do
    let some ci := env.find? entries[i]!.name | continue
    let trust ← catchAll (do return axiomTrust env (← collectAxioms entries[i]!.name))
      (pure "unknown")
    unless trust == "L1" || trust == "L2" do continue
    -- `tryCatchRuntimeEx`: also skip entries that hit the recursion or heartbeat limit
    -- Only reducible definitions are unfolded to expose binders (`conclusionTelescope`).
    let keys ← catchAll
      (withNewMCtxDepth do
        let (_, _, concl) ← conclusionTelescope ci.type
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
  remaining : Array String := #[]
  /-- A kernel-checked proof term in the query's local context, when it closes the goal. -/
  proof? : Option String := none
  deriving Inhabited

/-- Weaken a local lower bound on a natural number using transitivity. Only the closed
gap between two literal thresholds is computed. The term under the bounds can be
arbitrary. Unsolved argument metavariables are left to the ordinary matching algorithm. -/
private def weakerLowerBound? (ty : Expr) (hyps : Array Expr) : MetaM (Option Expr) := do
  let_expr LE.le α _ lo x := ty | return none
  unless α.isConstOf ``Nat && !ty.hasMVar do return none
  let some required ← getNatValue? lo | return none
  for h in hyps do
    let hTy ← instantiateMVars (← inferType h)
    let_expr LE.le β _ hi y := hTy | continue
    unless β.isConstOf ``Nat && x == y do continue
    let some available ← getNatValue? hi | continue
    if required < available then
      -- Explicit operands survive printing and re-elaboration inside Nat.le_trans.
      let step ← mkAppM ``Nat.le_add_right #[lo, mkNatLit (available - required)]
      return some (← mkAppM ``Nat.le_trans #[step, h])
  return none

/-- Try one candidate against `target` under the local hypotheses `hyps`. -/
def tryCandidate (name : Name) (hyps : Array Expr) (target : Expr) (abstractProof : Array Expr := #[]) :
    MetaM (Option (Array String × Option String)) := do
  let s ← saveState
  -- `approxDefEq`: as in the elaborator (`exact`, `apply`), so that a conclusion such as
  -- `120 ≤ ↑(?f 1998)` unifies with `120 ≤ ↑(f 1998)` (`?f` applied to a non-variable is not
  -- a higher-order pattern; the first-order approximation assigns `?f := f`)
  catchAll (approxDefEq do
    let ci ← getConstInfo name
    let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
    let (args, binfos, concl) ← conclusionTelescope (ci.type.instantiateLevelParams ci.levelParams us)
    unless ← isDefEq concl target do
      s.restore; return none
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
        if let some h ← catchAll (weakerLowerBound? ty hyps) (pure none) then
          if ← isDefEq a h then continue
    let mut remaining := #[]
    for a in args do
      unless ← a.mvarId!.isAssigned do
        remaining := remaining.push (toString (← ppExpr (← instantiateMVars (← inferType a))))
    let mut proof? := none
    if remaining.isEmpty then
      let proof ← instantiateMVars (mkAppN (mkConst name us) args)
      unless proof.hasMVar do
        let closedType ← instantiateMVars (← mkForallFVars hyps target
          (usedLetOnly := false) (generalizeNondepLet := false))
        let closedProof ← instantiateMVars (← mkLambdaFVars hyps proof
          (usedLetOnly := false) (generalizeNondepLet := false))
        if let .ok () ← KernelCheck.check closedType closedProof then
          let rendered ← instantiateMVars (← mkLambdaFVars abstractProof proof)
          proof? := some (toString (← ppExpr rendered))
      -- A syntactic match alone must not be advertised as a checked exact proof.
      if proof?.isNone then
        s.restore; return none
    s.restore
    return some (remaining, proof?))
    (do s.restore; return none)

/-- Candidates for a target in the current local context. -/
def searchTarget (tree : DiscrTree Nat) (spec : Std.HashMap Nat Nat) (entries : Array Entry)
    (hyps : Array Expr) (target : Expr) (limit : Nat) (abstractProof : Array Expr := #[]) :
    MetaM (Array Candidate) := do
    let cands ← withReducible <| tree.getMatch target
    let mut out : Array Candidate := #[]
    for i in cands do
      -- each candidate gets its own heartbeat budget
      let sp := spec.getD i 0
      if let some (remaining, proof?) ← withCurrHeartbeats (tryCandidate entries[i]!.name hyps target abstractProof) then
        let n := remaining.size
        if n == 0 || sp ≥ minSpecificity then
          out := out.push { idx := i, newGoals := n, specificity := sp, remaining, proof? }
    -- `exact` first, then more specific conclusions, then fewer new goals
    let rank (c : Candidate) : List Nat :=
      [if c.newGoals == 0 then 0 else 1, 1000 - c.specificity, c.newGoals, c.idx]
    let sorted := out.qsort fun a b => rank a < rank b
    return sorted.extract 0 limit

/-- Candidates in the current context. Leading binders become hypotheses for matching and
are reintroduced in the returned proof, while existing local variables remain free. -/
def searchGoal (tree : DiscrTree Nat) (spec : Std.HashMap Nat Nat) (entries : Array Entry)
    (goal : Expr) (limit : Nat) : MetaM (Array Candidate) := do
  let outer := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.toExpr
  -- As for stored statements: a goal `IsSidon S` stays `IsSidon S`, not its unfolded body.
  withReducible <| forallTelescopeReducing goal fun hyps target => withDefault <|
    searchTarget tree spec entries (outer ++ hyps) target limit hyps

end Aquifer.Serve
