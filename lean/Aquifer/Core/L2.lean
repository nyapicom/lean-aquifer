/-
L2 normalization, minimal version (docs/spec.md §5, ADR 0009). Runs after L1.

1. Unfold corpus-local, non-recursive definitions that are not unknowns (e.g. answers given by a
   definition: `solution_set := {…}`, predicates such as `IsGood`). Definitional, checked by the
   kernel.
2. `simp only` with a fixed, explicit lemma set: push negations inward, curry hypotheses,
   right-associate `∧` / `∨`, unfold set-builder membership. Each lemma is looked up by name in the
   environment (Mathlib names first, core names as fallback); missing ones are skipped. The proof
   `T = T'` produced by `simp` is checked by the kernel.

The lemma set is part of the normalizer's version: changing it changes `h2` keys (equivalence
classes are derived data and are recomputed, AGENTS.md §2 invariant 5).
-/
import Lean
import Aquifer.Core.L1

open Lean Meta

namespace Aquifer.L2

/-- Version tag of the L2 lemma set. Bump it whenever `rules` changes. -/
def rulesVersion : String := "l2-2026-11-27"

/-- Each rule: alternative names of the same lemma (the first one present is used). -/
def rules : List (List Name) := [
  -- negation inward (classical)
  [`not_not, `Classical.not_not],
  [`not_forall, `Classical.not_forall],
  [`not_exists],
  [`not_and],
  [`not_or],
  [`not_le],
  [`not_lt],
  [`ne_eq],
  -- currying and existential hypotheses
  [`and_imp],
  [`forall_exists_index],
  [`exists_prop],
  -- association
  [`and_assoc],
  [`or_assoc],
  -- set-builder and finite-set membership, pairs
  [`Set.mem_setOf_eq],
  [`Set.mem_insert_iff],
  [`Set.mem_singleton_iff],
  [`Prod.mk.injEq]]

/-- Definitions whose unfolding could blow up or loop: skip anything recursive. -/
def isRecursiveValue (v : Expr) : Bool :=
  v.getUsedConstants.any fun c =>
    match c with
    | .str _ s => s == "rec" || s == "brecOn" || s == "binductionOn" || (s.startsWith "match_")
    | _ => false
  || v.getUsedConstants.contains ``WellFounded.fix

/-- Unfold local, non-recursive, non-unknown definitions (up to `rounds` passes). -/
def unfoldLocal (isLocal : Name → Bool) (e : Expr) (rounds : Nat := 3) : MetaM Expr := do
  let env ← getEnv
  let ok (n : Name) : Bool :=
    isLocal n && !L1.isUnknown env n &&
    match env.find? n with
    | some (.defnInfo v) => !isRecursiveValue v.value
    | _ => false
  let mut e := e
  for _ in [:rounds] do
    let e' ← deltaExpand e ok
    let e' := e'.headBeta
    if e' == e then break
    e := e'
  return e

/-- The simp lemma set, from the names present in the environment. -/
def simpTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let mut s : SimpTheorems := {}
  for alts in rules do
    if let some n := alts.find? env.contains then
      s ← s.addConst n
  return s

inductive Outcome where
  | ok (e : Expr)
  | skipped (reason : String)

/-- L2 normal form of an L1-normalized closed statement. -/
def normalize (isLocal : Name → Bool) (t : Expr) : MetaM Outcome := do
  try
    let t1 ← unfoldLocal isLocal t
    if let .error e ← KernelCheck.defEq t t1 then
      return .skipped s!"kernel (unfolding): {e}"
    let config : Simp.Config := { zeta := false, proj := false, decide := false }
    let ctx ← Simp.mkContext config (simpTheorems := #[← simpTheorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simp t1 ctx
    let t2 ← instantiateMVars r.expr
    if t2.hasMVar || t2.hasFVar then return .skipped "result is not closed"
    -- `simp` may add auxiliary lemmas to the environment; `KernelCheck` uses the updated one.
    let res ← match r.proof? with
      | none => KernelCheck.defEq t1 t2
      | some p => do KernelCheck.check (← mkEq t1 t2) (← instantiateMVars p)
    match res with
    | .ok () => return .ok t2
    | .error e => return .skipped s!"kernel (simp): {e}"
  catch e =>
    return .skipped s!"exception: {← e.toMessageData.toString}"

end Aquifer.L2
