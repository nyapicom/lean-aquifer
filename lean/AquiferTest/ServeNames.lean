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

-- CamelCase splitting + contiguous substring bonus + zero-hit guard (Erdős 91 Work 2-3):
-- `decidableForall` matches `Fintype.decidableForallFintype` / `Nat.decidableForallFin` ahead of
-- `Decidable.not_forall`, and an unmatched query returns empty instead of 1-letter unrelated names.
#guard nameTokens `Fintype.decidableForallFintype == #["fintype", "decidable", "forall"]
#guard nameTokens `Nat.decidableForallFin == #["nat", "decidable", "forall", "fin"]
#guard nameTokens `PNat.Coprime.mul == #["pnat", "coprime", "mul"]

#guard
  let table := #[`Compfiles.Usa1980P3.f, `Init.Core.Ne, `Decidable.not_forall,
    `Fintype.decidableForallFintype, `Nat.decidableForallFin,
    `Bool.instDecidableForall].map fun n => (n, nameTokens n)
  let hits := nameCandidates table `decidableForall 5
  (hits.extract 0 3 == #[`Fintype.decidableForallFintype, `Nat.decidableForallFin, `Bool.instDecidableForall]) &&
  !(hits.contains `Compfiles.Usa1980P3.f) &&
  !(hits.contains `Init.Core.Ne) &&
  (nameCandidates table `totallyUnmatchedXyz 5 == #[]) &&
  -- Substring fallback catches partial single-word prefixes
  ((nameCandidates table `decidabl 5).contains `Fintype.decidableForallFintype)

-- `searchableName` includes typeclass instances (while `listable` still hides them for module listings).
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  unless searchableName env `instAddNat && !listable env `instAddNat do
    throwError "expected searchableName to include instances and listable to exclude them"

-- `defValue?` returns kind and pretty-printed body for `def`, `abbrev`, and `instance`, skipping
-- theorems, inductives, and structure projections, and truncating long bodies (Erdős 90 Finish 15,
-- 329 Work 2-2, 91 Work 2-3).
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
  let some ("instance", _) ← defValue? `instAddNat | throwError "expected instance kind"
  let some ("def", vt) ← defValue? ``sampleDef 5 | throwError "expected truncated def value"
  unless vt == "fun n …" do throwError "unexpected truncated def value: {vt}"
  if (← defValue? ``sampleThm).isSome then throwError "theorem should not have a def value"
  if (← defValue? ``SampleStruct).isSome then throwError "structure should not have a def value"
  if (← defValue? ``SampleStruct.field).isSome then throwError "projection should not have a def value"

-- `ppTypeExpr` includes binder types on existential quantifiers (`∃ (x : Nat), ...` instead of
-- `∃ x, ...`; dogfood/log/2026-12-17-erdos91-eight.md §3 #3).
private theorem sampleExists : ∃ f : Nat → Nat, ∀ n : Nat, f n = n := ⟨id, fun _ => rfl⟩

#guard_msgs in
#eval show MetaM Unit from do
  let some ci := (← getEnv).find? ``sampleExists | throwError "missing sampleExists"
  let t ← ppTypeExpr ci.type
  unless t == "∃ (f : Nat → Nat), ∀ (n : Nat), f n = n" do
    throwError "expected binder type on existential, got: {t}"
  let some eci := (← getEnv).find? ``Exists.elim | throwError "missing Exists.elim"
  let et ← ppTypeExpr eci.type
  unless (et.splitOn "∃ (x : α)").length > 1 do
    throwError "expected binder type on Exists.elim, got: {et}"
