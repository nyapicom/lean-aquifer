import Aquifer.Serve.Names

open Lean Aquifer.Serve

-- Candidates for unknown identifiers (ADR 0018 addendum 4): the namespace words outrank an equal
-- last component, a missing namespace still finds the root lemma, and one missing word is allowed.
#guard nameTokens `Nat.Coprime.mul_right == #["nat", "coprime", "mul", "right"]

#guard
  let table := #[`Nat.mul, `Nat.Coprime.mul_right, `Nat.coprime_mul_iff_left, `PNat.Coprime.mul,
    `sq_sum_le_card_mul_sum_sq, `Multiset.sq_sum_le_card_mul_sum_sq, `Nat.ordCompl_mul,
    `Nat.ordCompl_self_pow_mul, `Nat.ordCompl_le].map fun n => (n, nameTokens n)
  (nameCandidates table `Nat.Coprime.mul 2 == #[`Nat.Coprime.mul_right, `Nat.coprime_mul_iff_left]) &&
  (nameCandidates table `Finset.sq_sum_le_card_mul_sum_sq 1 == #[`sq_sum_le_card_mul_sum_sq]) &&
  ((nameCandidates table `Nat.ordCompl_mul_self 5).contains `Nat.ordCompl_mul) &&
  !((nameCandidates table `Nat.ordCompl_mul_self 5).contains `Nat.ordCompl_le) &&
  -- the constant named exactly by the query comes first
  (nameCandidates table `PNat.Coprime.mul 2 == #[`PNat.Coprime.mul, `Nat.Coprime.mul_right])


-- With nothing at one missing word, one more may be missing (`search(name="IsEquivalent
-- tendsto_div")` found nothing; Erdős 43, 2026-12-02).
#guard
  let table := #[`Asymptotics.isEquivalent_iff_tendsto_one, `Nat.mul].map fun n => (n, nameTokens n)
  nameCandidates table `IsEquivalent_tendsto_div 3 == #[`Asymptotics.isEquivalent_iff_tendsto_one]

-- An instance of a module the file does not import: the instances with the same conclusion that
-- the imports offer (Erdős 78 friction 4).
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let r := instancesLike env (fun _ => true) #[`Alternative.toApplicative, `instAddNat]
  unless r.size == 2 && r[0]!.2.contains `Monad.toApplicative && r[1]!.2.isEmpty do
    throwError "wrong instances with the same conclusion: {r}"
  unless (instancesLike env (fun _ => false) #[`Alternative.toApplicative])[0]!.2.isEmpty do
    throwError "instances outside the reachable modules were listed"

-- `defValue?` returns kind and pretty-printed body for `def` and `abbrev`, skipping theorems,
-- inductives, and structure projections, and truncating long bodies (Erdős 90 Finish 15, 329 Work 2-2).
private def sampleDef (n : Nat) : Nat := n + 1
private abbrev sampleAbbrev (n : Nat) : Prop := n < n + 1
private theorem sampleThm (n : Nat) : n = n := rfl
private structure SampleStruct where
  field : Nat

#guard_msgs in
#eval show MetaM Unit from do
  let some ("def", v) ← defValue? ``sampleDef | throwError "expected def value"
  unless v == "fun n => n + 1" do throwError "unexpected def value: {v}"
  let some ("abbrev", va) ← defValue? ``sampleAbbrev | throwError "expected abbrev value"
  unless va == "fun n => n < n + 1" do throwError "unexpected abbrev value: {va}"
  let some ("def", vt) ← defValue? ``sampleDef 5 | throwError "expected truncated def value"
  unless vt == "fun n …" do throwError "unexpected truncated def value: {vt}"
  if (← defValue? ``sampleThm).isSome then throwError "theorem should not have a def value"
  if (← defValue? ``SampleStruct).isSome then throwError "structure should not have a def value"
  if (← defValue? ``SampleStruct.field).isSome then throwError "projection should not have a def value"
