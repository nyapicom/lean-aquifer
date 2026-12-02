import Aquifer.Serve.Search
import Aquifer.Serve.Keys

open Lean Meta Aquifer.Serve

-- A matching untrusted statement must not crowd out proved results. Returned exact terms
-- must work with explicit arguments, local hypotheses and local definitions, not just match.
#guard_msgs in
#eval show CoreM Unit from do
  let .ok fixture ← checkFile (← getEnv) "
theorem stored (n : Nat) : n + 0 = n := Nat.add_zero n
theorem storedNeeds (n : Nat) (h : 3 ≤ n) : 2 ≤ n := Nat.le_trans (by decide) h
axiom invented : ∀ n : Nat, n + 0 = n
" | throwError "fixture elaboration failed"
  let entries : Array Entry := #[`invented, `stored, `storedNeeds].map fun name =>
    { name, module := `Fixture, corpus := "test", h0 := none, h1 := none, h2 := none }
  let .ok (tree, spec) ← runMeta fixture.env 200000 (buildTree fixture.env entries)
    | throwError "index failed"
  for (before, after, wanted) in [
      ("theorem checked (n : Nat) : n + 0 = n := by\n  ", "", `stored),
      ("theorem checked : ∀ n : Nat, n + 0 = n := by\n  ", "", `stored),
      ("theorem checked (n : Nat) (h : 3 ≤ n) : 2 ≤ n := by\n  ", "", `storedNeeds),
      ("theorem checked (n : Nat) (h : 4 ≤ n) : 2 ≤ n := by\n  ", "", `storedNeeds),
      ("theorem checked (n : Nat) : (n + 1) + 0 = n + 1 := by\n  let m := n + 1\n  change m + 0 = m\n  ", "", `stored)] do
    let .ok r ← checkFile fixture.env (before ++ "sorry" ++ after)
      | throwError "goal elaboration failed"
    let some site := r.sites.find? (·.kind == "sorry") | throwError "missing sorry goal"
    let cs ← site.ctx.runMetaM site.lctx do
      let target ← instantiateMVars site.type
      let cs ← searchGoal tree spec entries target 3
      return cs
    if cs.any (fun c => entries[c.idx]!.name == `invented) then
      throwError "untrusted result entered the index"
    let some c := cs.find? (fun c => entries[c.idx]!.name == wanted)
      | throwError "missing candidate for {before}"
    let some proof := c.proof? | throwError "missing checked proof"
    let .ok checked ← checkFile fixture.env (before ++ "exact " ++ proof ++ after)
      | throwError "rendered proof did not elaborate: {proof}"
    -- The fixture contains an unused rejected axiom, so inspect this theorem's trust.
    let some d := checked.decls.find? (fun d => (d.getObjValAs? String "name").toOption == some "checked")
      | throwError "missing checked theorem"
    unless (d.getObjValAs? String "trust").toOption == some "L1" do
      throwError "rendered proof failed: {proof}; {checked.messages}"
  let .ok partialGoal ← checkFile fixture.env "theorem partialGoal (n : Nat) : 2 ≤ n := by sorry"
    | throwError "could not elaborate partial match"
  let some site := partialGoal.sites.find? (·.kind == "sorry") | throwError "missing partial goal"
  site.ctx.runMetaM site.lctx do
    let some (remaining, proof?) ← tryCandidate `storedNeeds #[] (← instantiateMVars site.type)
      | throwError "missing partial candidate"
    unless remaining == #["3 ≤ n"] && proof?.isNone do
      throwError "incorrect partial match conditions: {remaining}"

-- The server searches in a plain `MetaM` (`runMeta`), not in the elaborator. A stored conclusion
-- that applies a function variable to a non-variable (`?f 7`, as in functional equations) must
-- still unify with the goal (first-order approximation, as `exact` / `apply` do).
#guard_msgs in
#eval show CoreM Unit from do
  let .ok fixture ← checkFile (← getEnv) "
theorem storedFun (f : Nat → Nat) (h : ∀ n, f n = n + 0) : f 7 = 7 + 0 := h 7
" | throwError "fixture elaboration failed"
  let entries : Array Entry := #[{ name := `storedFun, module := `Fixture, corpus := "test", h0 := none, h1 := none, h2 := none }]
  let .ok (tree, spec) ← runMeta fixture.env 200000 (buildTree fixture.env entries)
    | throwError "index failed"
  let goal := (← ofExceptKernelException (fixture.env.find? `storedFun |>.map (·.type) |>.elim (.error (.other "missing")) .ok))
  let .ok cs ← runMeta fixture.env 200000 (searchGoal tree spec entries goal 3)
    | throwError "search failed"
  unless cs.any (fun c => c.newGoals == 0 && c.proof?.isSome) do
    throwError "no checked candidate for a function applied to a literal: {cs.size}"

-- A stored statement whose conclusion is a definition (`AllLe y []`) is matched as that
-- definition, not as its unfolded body: an unrelated `k * 2 ≤ y` goal must not get it with the
-- condition `k ∈ []` left over (dogfood: `Green59.isSmooth_zero`, `IsSidon` examples).
#guard_msgs in
#eval show CoreM Unit from do
  let .ok fixture ← checkFile (← getEnv) "
def AllLe (y : Nat) (s : List Nat) : Prop := ∀ p ∈ s, p * 2 ≤ y
theorem allLe_nil (y : Nat) : AllLe y [] := fun _ h => nomatch h
" | throwError "fixture elaboration failed"
  let entries : Array Entry := #[{ name := `allLe_nil, module := `Fixture, corpus := "test", h0 := none, h1 := none, h2 := none }]
  let .ok (tree, spec) ← runMeta fixture.env 200000 (buildTree fixture.env entries)
    | throwError "index failed"
  for (src, expected) in [("theorem t (k y : Nat) : k * 2 ≤ y := by sorry", false),
      ("theorem t : AllLe 3 [] := by sorry", true)] do
    let .ok r ← checkFile fixture.env src | throwError "goal elaboration failed"
    let some site := r.sites.find? (·.kind == "sorry") | throwError "missing sorry goal"
    let cs ← site.ctx.runMetaM site.lctx do
      searchGoal tree spec entries (← instantiateMVars site.type) 3
    unless cs.any (fun c => c.proof?.isSome) == expected && (expected || cs.isEmpty) do
      throwError "{src}: unexpected candidates {cs.map (·.remaining)}"
