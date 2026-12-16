/-
Memo entries on sums of two squares and the multiplicative functions around them (Aquifer
dogfooding, 2026-12). From the Erdős 89 grid proof (dogfood/Erdos89Grid.lean). Apache-2.0.
-/
import Mathlib

/-! Sums of two squares: the indicator is multiplicative, `1_S * 1_S = (ζ * χ₄) * h`, Leibniz partial
sums, Chebyshev-type sums over prime powers, and Landau's upper bound `#{m ≤ x : m = a² + b²} ≪
x / √(log x)`. Also Dirichlet products at prime powers and `n ↦ a(n)/n`. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace AquiferMemo

/-- Indicator `1_S` of the positive integers that are sums of two squares, as an arithmetic
function over `ℤ`. Use it to count sums of two squares with Dirichlet series / convolution tools. -/
noncomputable def sumTwoSqInd : ArithmeticFunction ℤ :=
  ⟨fun n => by classical exact if 0 < n ∧ ∃ a b, n = a ^ 2 + b ^ 2 then 1 else 0, by simp⟩

/-- The non-principal Dirichlet character `χ₄` mod 4, as an arithmetic function over `ℤ` (it agrees
with Mathlib's `ZMod.χ₄`, see `chi4_eq_χ₄`). Use it for `r₂(n)/4 = (ζ * χ₄)(n)` and Leibniz sums. -/
def chi4 : ArithmeticFunction ℤ :=
  ⟨fun n => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0, by decide⟩

/-- Indicator of `2^a * b^2` with `b > 0` and every prime factor of `b` congruent to 3 mod 4: the
correction factor in `1_S * 1_S = (ζ * χ₄) * landauAuxInd` (Landau's bound for sums of two squares). -/
noncomputable def landauAuxInd : ArithmeticFunction ℤ :=
  ⟨fun n => by
    classical
    exact if 0 < n ∧ ∃ a b, n = 2 ^ a * b ^ 2 ∧ ∀ p ∈ b.primeFactors, p % 4 = 3 then 1 else 0,
    by simp⟩

lemma sumTwoSqInd_apply {n : ℕ} : sumTwoSqInd n = if 0 < n ∧ ∃ a b, n = a ^ 2 + b ^ 2 then 1 else 0 := by
  classical
  simp only [sumTwoSqInd, ArithmeticFunction.coe_mk]

/-- An arithmetic function with values in `{0, 1}` that is the indicator of
`n ≠ 0 ∧ ∀ p, P p (n.factorization p)`, where `P p 0` holds for all `p`, is multiplicative.
Use it to show that the indicator of a set defined by conditions on prime exponents (sums of two
squares, squarefree numbers, `k`-free numbers) is multiplicative. -/
lemma isMultiplicative_of_indicator_factorization {R : Type*} [CommSemiring R] [Nontrivial R]
    (g : ArithmeticFunction R)
    (P : ℕ → ℕ → Prop) (hP : ∀ p, P p 0) (h01 : ∀ n, g n = 0 ∨ g n = 1)
    (hg : ∀ n, g n = 1 ↔ n ≠ 0 ∧ ∀ p, P p (n.factorization p)) : g.IsMultiplicative := by
  refine ⟨(hg 1).2 ⟨one_ne_zero, fun p => by simpa using hP p⟩, fun {m n} hmn => ?_⟩
  have key : g (m * n) = 1 ↔ g m = 1 ∧ g n = 1 := by
    rw [hg, hg, hg]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have disj : ∀ p, m.factorization p = 0 ∨ n.factorization p = 0 := by
      intro p
      by_contra H
      push_neg at H
      have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 H.1)
      have h1 := Nat.dvd_gcd (Nat.dvd_of_factorization_pos H.1) (Nat.dvd_of_factorization_pos H.2)
      rw [Nat.Coprime.gcd_eq_one hmn] at h1
      exact hp.not_dvd_one h1
    simp only [ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and,
      Nat.factorization_mul hm hn, Finsupp.add_apply]
    constructor
    · intro H
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rcases disj p with h0 | h0
        · rw [h0]; exact hP p
        · simpa [h0] using H p
      · rcases disj p with h0 | h0
        · simpa [h0] using H p
        · rw [h0]; exact hP p
    · rintro ⟨Hm, Hn⟩ p
      rcases disj p with h0 | h0
      · rw [h0, zero_add]; exact Hn p
      · rw [h0, add_zero]; exact Hm p
  rcases h01 m with hm | hm <;> rcases h01 n with hn | hn
  · rw [hm, hn, mul_zero]
    rcases h01 (m * n) with h0 | h0
    · exact h0
    · exact absurd (key.1 h0).1 (by rw [hm]; exact zero_ne_one)
  · rw [hm, hn, zero_mul]
    rcases h01 (m * n) with h0 | h0
    · exact h0
    · exact absurd (key.1 h0).1 (by rw [hm]; exact zero_ne_one)
  · rw [hm, hn, mul_zero]
    rcases h01 (m * n) with h0 | h0
    · exact h0
    · exact absurd (key.1 h0).2 (by rw [hn]; exact zero_ne_one)
  · rw [hm, hn, mul_one]
    exact key.2 ⟨hm, hn⟩

/-- `sumTwoSqInd` takes the values `0` and `1`. -/
lemma sumTwoSqInd_zero_or_one (n : ℕ) : sumTwoSqInd n = 0 ∨ sumTwoSqInd n = 1 := by
  rw [sumTwoSqInd_apply]; split_ifs <;> simp

/-- `sumTwoSqInd n = 1` iff `n ≠ 0` and every prime `≡ 3 mod 4` occurs in `n` to an even power. -/
lemma sumTwoSqInd_eq_one_iff (n : ℕ) : sumTwoSqInd n = 1 ↔ n ≠ 0 ∧ ∀ p, p % 4 = 3 → Even (n.factorization p) := by
  rw [sumTwoSqInd_apply]
  split_ifs with H
  · simp only [true_iff]
    obtain ⟨hn, hsq⟩ := H
    refine ⟨hn.ne', fun p hp => ?_⟩
    by_cases hpf : p ∈ n.primeFactors
    · rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hpf), ← Nat.padicValNat_def]
      exact Nat.eq_sq_add_sq_iff.1 hsq p hpf hp
    · rw [← Nat.support_factorization] at hpf
      rw [Finsupp.notMem_support_iff.1 hpf]
      exact Even.zero
  · simp only [zero_ne_one, false_iff]
    rintro ⟨hn, H2⟩
    apply H
    refine ⟨Nat.pos_of_ne_zero hn, Nat.eq_sq_add_sq_iff.2 fun q hq hq4 => ?_⟩
    rw [Nat.padicValNat_def, ← Nat.factorization_def n (Nat.prime_of_mem_primeFactors hq)]
    exact H2 q hq4

/-- `landauAuxInd` takes the values `0` and `1`. -/
lemma landauAuxInd_zero_or_one (n : ℕ) : landauAuxInd n = 0 ∨ landauAuxInd n = 1 := by
  simp only [landauAuxInd, ArithmeticFunction.coe_mk]; split_ifs <;> simp

/-- `landauAuxInd n = 1` iff `n ≠ 0` and every odd prime of `n` is `≡ 3 mod 4` with an even exponent. -/
lemma landauAuxInd_eq_one_iff (n : ℕ) : landauAuxInd n = 1 ↔
    n ≠ 0 ∧ ∀ p, p ≠ 2 → n.factorization p = 0 ∨ (p % 4 = 3 ∧ Even (n.factorization p)) := by
  have key : (0 < n ∧ ∃ a b, n = 2 ^ a * b ^ 2 ∧ ∀ p ∈ b.primeFactors, p % 4 = 3) ↔
      n ≠ 0 ∧ ∀ p, p ≠ 2 → n.factorization p = 0 ∨ (p % 4 = 3 ∧ Even (n.factorization p)) := by
    constructor
    · rintro ⟨hn, a, b, rfl, hb⟩
      have hb0 : b ≠ 0 := by rintro rfl; simp at hn
      refine ⟨hn.ne', fun p hp2 => ?_⟩
      have hfp : (2 ^ a * b ^ 2).factorization p = 2 * b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (pow_ne_zero 2 hb0), Nat.factorization_pow,
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2)]
        simp
      rw [hfp]
      by_cases h0 : b.factorization p = 0
      · left; simp [h0]
      · right
        refine ⟨hb p ?_, even_two_mul _⟩
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h0
    · rintro ⟨hn, H⟩
      set m := n / 2 ^ n.factorization 2 with hm
      have hmn : 2 ^ n.factorization 2 * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
      have hmf : m.factorization = n.factorization.erase 2 := Nat.factorization_ordCompl n 2
      have hsq : IsSquare m := by
        rw [Nat.isSquare_iff_even_factorization]
        intro q _
        rw [hmf, Finsupp.erase_apply]
        split_ifs with hq2
        · exact Even.zero
        · rcases H q hq2 with h0 | ⟨-, he⟩
          · rw [h0]; exact Even.zero
          · exact he
      obtain ⟨b, hb⟩ := hsq
      have hm0 : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmn; exact hn hmn.symm
      have hb0 : b ≠ 0 := by rintro rfl; exact hm0 (by simpa using hb)
      refine ⟨Nat.pos_of_ne_zero hn, n.factorization 2, b, by rw [sq, ← hb]; exact hmn.symm, fun q hq => ?_⟩
      have hqb : b.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq
      have hqm : m.factorization q ≠ 0 := by
        rw [hb, Nat.factorization_mul hb0 hb0, Finsupp.add_apply]; omega
      rw [hmf, Finsupp.erase_apply] at hqm
      split_ifs at hqm with hq2
      · exact absurd rfl hqm
      · rcases H q hq2 with h0 | ⟨h3, -⟩
        · exact absurd h0 hqm
        · exact h3
  simp only [landauAuxInd, ArithmeticFunction.coe_mk]
  split_ifs with H
  · simpa using key.1 H
  · simp only [zero_ne_one, false_iff]; exact fun H' => H (key.2 H')

/-- The indicator of sums of two squares is multiplicative. -/
lemma sumTwoSqInd_isMultiplicative : sumTwoSqInd.IsMultiplicative :=
  isMultiplicative_of_indicator_factorization sumTwoSqInd (fun p k => p % 4 = 3 → Even k)
    (fun _ _ => Even.zero) sumTwoSqInd_zero_or_one sumTwoSqInd_eq_one_iff

/-- `landauAuxInd` is multiplicative. -/
lemma landauAuxInd_isMultiplicative : landauAuxInd.IsMultiplicative :=
  isMultiplicative_of_indicator_factorization landauAuxInd
    (fun p k => p ≠ 2 → k = 0 ∨ (p % 4 = 3 ∧ Even k)) (fun _ _ => Or.inl rfl)
    landauAuxInd_zero_or_one landauAuxInd_eq_one_iff

lemma chi4_apply (n : ℕ) : chi4 n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := rfl

/-- `χ₄` is completely multiplicative. -/
lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  simp only [chi4_apply]
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  interval_cases m % 4 <;> interval_cases n % 4 <;> simp

/-- `chi4` is Mathlib's `ZMod.χ₄` on naturals. -/
lemma chi4_eq_χ₄ (n : ℕ) : chi4 n = ZMod.χ₄ (n : ZMod 4) := by
  rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four]
  have := Nat.mod_lt n (show 4 > 0 by norm_num)
  split_ifs <;> omega

lemma chi4_isMultiplicative : chi4.IsMultiplicative :=
  ⟨by simp [chi4_apply], fun {m n} _ => chi4_mul m n⟩

lemma chi4_pow (p i : ℕ) : chi4 (p ^ i) = chi4 p ^ i := by
  induction i with
  | zero => simp [chi4_apply]
  | succ i ih => rw [pow_succ, chi4_mul, ih, pow_succ]

lemma chi4_cases (n : ℕ) : chi4 n = 0 ∨ chi4 n = 1 ∨ chi4 n = -1 := by
  rw [chi4_apply]; split_ifs <;> simp

lemma zeta_mul_chi4_isMultiplicative : ((ζ : ArithmeticFunction ℤ) * chi4).IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul chi4_isMultiplicative

/-- `(ζ * χ₄)(p^k) = ∑_{i ≤ k} χ₄(p)^i`. -/
lemma zeta_mul_chi4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((ζ : ArithmeticFunction ℤ) * chi4) (p ^ k) = ∑ i ∈ range (k + 1), chi4 p ^ i := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp [chi4_pow]

/-- `∑_{i ≤ k} (-1)^i` is `1` for even `k` and `0` for odd `k`. -/
lemma sum_range_neg_one_pow (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with he | ho
    · rw [if_pos he, if_neg (Nat.not_even_iff_odd.2 he.add_one), he.add_one.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 ho), if_pos ho.add_one, ho.add_one.neg_one_pow]; ring

/-- Dirichlet convolution at a prime power: `(F * G)(p^k) = ∑_{i ≤ k} F(p^i) G(p^(k-i))`. Use it to
compare Euler factors when proving an identity of multiplicative functions on prime powers. -/
lemma arithmeticFunction_mul_apply_prime_pow {R : Type*} [Semiring R] (F G : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ i ∈ range (k + 1), F (p ^ i) * G (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

lemma sumTwoSqInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : sumTwoSqInd (p ^ k) = 1 ↔ (p % 4 = 3 → Even k) := by
  rw [sumTwoSqInd_eq_one_iff, hp.factorization_pow]
  constructor
  · rintro ⟨-, H⟩ h3; simpa using H p h3
  · intro H
    refine ⟨pow_ne_zero _ hp.ne_zero, fun q hq => ?_⟩
    rw [Finsupp.single_apply]
    split_ifs with hpq
    · subst hpq; exact H hq
    · exact Even.zero

lemma landauAuxInd_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    landauAuxInd (p ^ k) = 1 ↔ (p ≠ 2 → k = 0 ∨ (p % 4 = 3 ∧ Even k)) := by
  rw [landauAuxInd_eq_one_iff, hp.factorization_pow]
  constructor
  · rintro ⟨-, H⟩ h2; simpa using H p h2
  · intro H
    refine ⟨pow_ne_zero _ hp.ne_zero, fun q hq => ?_⟩
    rw [Finsupp.single_apply]
    split_ifs with hpq
    · subst hpq; exact H hq
    · exact Or.inl rfl

/-- `1_S * 1_S = (ζ * χ₄) * landauAuxInd` for the indicator `1_S` of sums of two squares (compare the
Euler factors at `2`, `p ≡ 1` and `p ≡ 3` mod 4): the identity behind Landau's bound. -/
lemma sumTwoSqInd_mul_self : sumTwoSqInd * sumTwoSqInd = ((ζ : ArithmeticFunction ℤ) * chi4) * landauAuxInd := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (sumTwoSqInd_isMultiplicative.mul sumTwoSqInd_isMultiplicative)
    _ (zeta_mul_chi4_isMultiplicative.mul landauAuxInd_isMultiplicative)).2 fun p k hp => ?_
  rw [arithmeticFunction_mul_apply_prime_pow _ _ hp, arithmeticFunction_mul_apply_prime_pow _ _ hp]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hf : ∀ i, sumTwoSqInd (2 ^ i) = 1 := fun i => (sumTwoSqInd_prime_pow Nat.prime_two i).2 (by norm_num)
    have hh : ∀ i, landauAuxInd (2 ^ i) = 1 := fun i => (landauAuxInd_prime_pow Nat.prime_two i).2 (by simp)
    have hz : ∀ i, ((ζ : ArithmeticFunction ℤ) * chi4) (2 ^ i) = 1 := by
      intro i
      rw [zeta_mul_chi4_prime_pow Nat.prime_two, sum_range_succ', show chi4 2 = 0 by simp [chi4_apply]]
      simp
    simp [hf, hh, hz]
  · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · have hf : ∀ i, sumTwoSqInd (p ^ i) = 1 := fun i => (sumTwoSqInd_prime_pow hp i).2 (by omega)
      have hh : ∀ i, landauAuxInd (p ^ i) = if i = 0 then 1 else 0 := by
        intro i
        split_ifs with hi
        · exact (landauAuxInd_prime_pow hp i).2 fun _ => Or.inl hi
        · rcases landauAuxInd_zero_or_one (p ^ i) with h0 | h0
          · exact h0
          · rcases (landauAuxInd_prime_pow hp i).1 h0 (by omega) with h0' | ⟨h3, -⟩
            · exact absurd h0' hi
            · omega
      have hchi : chi4 p = 1 := by rw [chi4_apply, if_pos h1]
      have hz : ∀ i : ℕ, ((ζ : ArithmeticFunction ℤ) * chi4) (p ^ i) = (i : ℤ) + 1 := by
        intro i; rw [zeta_mul_chi4_prime_pow hp, hchi]; simp
      simp only [hf, hh, hz, mul_one]
      rw [sum_const, card_range, sum_eq_single k]
      · simp
      · intro i hi hik
        rw [if_neg (by simp at hi; omega), mul_zero]
      · simp
    · have hf : ∀ i, sumTwoSqInd (p ^ i) = if Even i then 1 else 0 := by
        intro i
        split_ifs with he
        · exact (sumTwoSqInd_prime_pow hp i).2 fun _ => he
        · rcases sumTwoSqInd_zero_or_one (p ^ i) with h0 | h0
          · exact h0
          · exact absurd ((sumTwoSqInd_prime_pow hp i).1 h0 h3) he
      have hh : ∀ i, landauAuxInd (p ^ i) = if Even i then 1 else 0 := by
        intro i
        split_ifs with he
        · exact (landauAuxInd_prime_pow hp i).2 fun _ => Or.inr ⟨h3, he⟩
        · rcases landauAuxInd_zero_or_one (p ^ i) with h0 | h0
          · exact h0
          · rcases (landauAuxInd_prime_pow hp i).1 h0 (by omega) with h0' | ⟨-, he'⟩
            · exact absurd (h0' ▸ Even.zero) he
            · exact absurd he' he
      have hchi : chi4 p = -1 := by rw [chi4_apply, if_neg (by omega), if_pos h3]
      have hz : ∀ i, ((ζ : ArithmeticFunction ℤ) * chi4) (p ^ i) = if Even i then 1 else 0 := by
        intro i; rw [zeta_mul_chi4_prime_pow hp, hchi, sum_range_neg_one_pow]
      simp only [hf, hh, hz]

/-- `ζ * χ₄` (a quarter of the number of representations as a sum of two squares) is `≥ 0`. -/
lemma zeta_mul_chi4_nonneg (n : ℕ) : 0 ≤ ((ζ : ArithmeticFunction ℤ) * chi4) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsMultiplicative.multiplicative_factorization _ zeta_mul_chi4_isMultiplicative hn,
    Finsupp.prod]
  refine prod_nonneg fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
  rw [zeta_mul_chi4_prime_pow hp']
  rcases chi4_cases p with h0 | h0 | h0
  · exact sum_nonneg fun i _ => by rw [h0]; exact pow_nonneg le_rfl _
  · exact sum_nonneg fun i _ => by rw [h0]; exact pow_nonneg zero_le_one _
  · rw [h0, sum_range_neg_one_pow]; split_ifs <;> norm_num

lemma sumTwoSqInd_nonneg (n : ℕ) : 0 ≤ sumTwoSqInd n := by
  rcases sumTwoSqInd_zero_or_one n with h0 | h0 <;> rw [h0] <;> norm_num

lemma landauAuxInd_nonneg (n : ℕ) : 0 ≤ landauAuxInd n := by
  rcases landauAuxInd_zero_or_one n with h0 | h0 <;> rw [h0] <;> norm_num

/- ### Landau's upper bound -/

/-- Adding the last term to a sum over `Icc 1 (y + 1)`. -/
lemma sum_Icc_one_succ (u : ℕ → ℝ) (y : ℕ) :
    ∑ d ∈ Icc 1 (y + 1), u d = ∑ d ∈ Icc 1 y, u d + u (y + 1) :=
  Finset.sum_Icc_succ_top (by omega) u

/-- The values of `χ₄` at `4k + 1, …, 4k + 4`, as reals. -/
lemma chi4_four_mul_add (k : ℕ) :
    (chi4 (4 * k + 1) : ℝ) = 1 ∧ (chi4 (4 * k + 2) : ℝ) = 0 ∧ (chi4 (4 * k + 3) : ℝ) = -1 ∧
      (chi4 (4 * k + 4) : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [chi4_apply] <;> split_ifs <;> first | omega | norm_num

/-- The partial sums `S y = ∑_{d ≤ y} χ₄(d)/d` over one period `4k + 1, …, 4k + 4`. -/
lemma sum_chi4_div_steps (k : ℕ) :
    ∑ d ∈ Icc 1 (4 * k + 1), (chi4 d : ℝ) / d =
        ∑ d ∈ Icc 1 (4 * k), (chi4 d : ℝ) / d + 1 / (4 * k + 1) ∧
      ∑ d ∈ Icc 1 (4 * k + 2), (chi4 d : ℝ) / d = ∑ d ∈ Icc 1 (4 * k + 1), (chi4 d : ℝ) / d ∧
      ∑ d ∈ Icc 1 (4 * k + 3), (chi4 d : ℝ) / d =
        ∑ d ∈ Icc 1 (4 * k + 2), (chi4 d : ℝ) / d - 1 / (4 * k + 3) ∧
      ∑ d ∈ Icc 1 (4 * k + 4), (chi4 d : ℝ) / d = ∑ d ∈ Icc 1 (4 * k + 3), (chi4 d : ℝ) / d := by
  obtain ⟨h1, h2, h3, h4⟩ := chi4_four_mul_add k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_Icc_one_succ (fun d => (chi4 d : ℝ) / d) (4 * k), h1]; push_cast; rfl
  · rw [sum_Icc_one_succ (fun d => (chi4 d : ℝ) / d) (4 * k + 1), h2]; simp
  · rw [sum_Icc_one_succ (fun d => (chi4 d : ℝ) / d) (4 * k + 2), h3]; push_cast; ring
  · rw [sum_Icc_one_succ (fun d => (chi4 d : ℝ) / d) (4 * k + 3), h4]; simp

/-- Leibniz partial sums at multiples of 4: `0 ≤ S (4k)` and `S (4k) + 1/(4k+1) ≤ 1`. -/
lemma sum_chi4_div_four_mul (k : ℕ) :
    0 ≤ ∑ d ∈ Icc 1 (4 * k), (chi4 d : ℝ) / d ∧
      ∑ d ∈ Icc 1 (4 * k), (chi4 d : ℝ) / d + 1 / (4 * k + 1) ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨e1, e2, e3, e4⟩ := sum_chi4_div_steps k
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, e4, e3, e2, e1]
    have a1 : 1 / (4 * (k : ℝ) + 3) ≤ 1 / (4 * k + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have a2 : 1 / (4 * (k : ℝ) + 5) ≤ 1 / (4 * k + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    push_cast
    constructor
    · linarith [ih.1]
    · have : 4 * ((k : ℝ) + 1) + 1 = 4 * k + 5 := by ring
      rw [this]; linarith [ih.2]

/-- The partial sums of the Leibniz series `∑_{d ≤ y} χ₄(d)/d` lie in `[0, 1]`. Use it to bound
`∑_{n ≤ y} r₂(n)/n` or other sums of `(ζ * χ₄)(n)/n` by a harmonic sum. -/
lemma sum_chi4_div_mem (y : ℕ) :
    0 ≤ ∑ d ∈ Icc 1 y, (chi4 d : ℝ) / d ∧ ∑ d ∈ Icc 1 y, (chi4 d : ℝ) / d ≤ 1 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ y = 4 * k + r :=
    ⟨y / 4, y % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 4).symm⟩
  obtain ⟨e1, e2, e3, -⟩ := sum_chi4_div_steps k
  obtain ⟨b0, b1⟩ := sum_chi4_div_four_mul k
  have p1 : 0 ≤ 1 / (4 * (k : ℝ) + 1) := by positivity
  have a1 : 1 / (4 * (k : ℝ) + 3) ≤ 1 / (4 * k + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have p3 : 0 ≤ 1 / (4 * (k : ℝ) + 3) := by positivity
  interval_cases r
  · rw [add_zero]; exact ⟨b0, by linarith⟩
  · rw [e1]; exact ⟨by linarith, b1⟩
  · rw [e2, e1]; exact ⟨by linarith, b1⟩
  · rw [e3, e2, e1]; exact ⟨by linarith, by linarith⟩

/-- `n ↦ a(n)/n` as a real arithmetic function (multiplicative in the Dirichlet product, `divId_mul`). -/
noncomputable def divId (a : ArithmeticFunction ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n => (a n : ℝ) / n, by simp⟩

lemma divId_apply (a : ArithmeticFunction ℤ) (n : ℕ) : divId a n = (a n : ℝ) / n := rfl

/-- Dividing by `n` commutes with Dirichlet convolution: `(a * b)(n)/n = ∑_{de = n} (a d/d)(b e/e)`. -/
lemma divId_mul (a b : ArithmeticFunction ℤ) : divId (a * b) = divId a * divId b := by
  ext n
  rw [divId_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Int.cast_sum,
    sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [divId_apply, divId_apply, ← hx.1, div_mul_div_comm]
  push_cast
  rfl

/-- Partial sums of `(a * b)(n)/n`: `∑_{n ≤ N} (a * b)(n)/n = ∑_{e ≤ N} (a(e)/e) ∑_{d ≤ N/e} b(d)/d`.
Use it to bound a logarithmic sum of a Dirichlet product by the two factors' sums (hyperbola-type). -/
lemma sum_mul_div_eq (a b : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (((a * b) n : ℤ) : ℝ) / n =
      ∑ e ∈ Icc 1 N, (a e : ℝ) / e * ∑ d ∈ Icc 1 (N / e), (b d : ℝ) / d := by
  have H := sum_Ioc_mul_eq_sum_sum (divId a) (divId b) N
  rw [← divId_mul] at H
  have e : ∀ M : ℕ, Icc 1 M = Ioc 0 M := fun M => by ext; simp; omega
  simp only [e]
  simpa only [divId_apply] using H

/-- `∑_{n ≤ y} (ζ * χ₄)(n)/n ≤ log y + 1`. -/
lemma sum_zeta_mul_chi4_div_le (y : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Icc 1 y, ((((ζ : ArithmeticFunction ℤ) * chi4) n : ℤ) : ℝ) / n ≤ Real.log y + 1 := by
  have H := harmonic_le_one_add_log y
  rw [harmonic_eq_sum_Icc] at H
  push_cast at H
  rw [sum_mul_div_eq]
  calc _ ≤ ∑ e ∈ Icc 1 y, ((e : ℕ) : ℝ)⁻¹ := by
        refine sum_le_sum fun e he => ?_
        have he1 : e ≠ 0 := by simp only [mem_Icc] at he; omega
        simp only [natCoe_apply, zeta_apply, if_neg he1, Nat.cast_one, Int.cast_one, one_div]
        exact mul_le_of_le_one_right (by positivity) (sum_chi4_div_mem _).2
    _ ≤ _ := by linarith

/-- `∑_{n ≤ y} landauAuxInd(n)/n ≤ 4` (at most `2 ζ(2)`). -/
lemma sum_landauAuxInd_div_le (y : ℕ) : ∑ n ∈ Icc 1 y, (landauAuxInd n : ℝ) / n ≤ 4 := by
  classical
  set T := (range (y + 1) ×ˢ Icc 1 y).image (fun p : ℕ × ℕ => 2 ^ p.1 * p.2 ^ 2) with hT
  have hle : ∀ n ∈ Icc 1 y, (landauAuxInd n : ℝ) / n ≤ if n ∈ T then ((n : ℕ) : ℝ)⁻¹ else 0 := by
    intro n hn
    rcases landauAuxInd_zero_or_one n with h0 | h0
    · rw [h0]; split_ifs <;> simp
    rw [h0, Int.cast_one, one_div]
    have hnT : n ∈ T := by
      simp only [landauAuxInd, ArithmeticFunction.coe_mk] at h0
      split_ifs at h0 with H
      · obtain ⟨hpos, a, b, hab, -⟩ := H
        have hb : b ≠ 0 := by rintro rfl; simp at hab; omega
        have h1 : 2 ^ a ≤ n := by rw [hab]; exact Nat.le_mul_of_pos_right _ (by positivity)
        have h2 : b ^ 2 ≤ n := by rw [hab]; exact Nat.le_mul_of_pos_left _ (by positivity)
        have h3 : a < 2 ^ a := Nat.lt_two_pow_self
        have h4 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
        simp only [mem_Icc] at hn
        exact mem_image.2 ⟨(a, b), by simp only [mem_product, mem_range, mem_Icc]; omega,
          hab.symm⟩
      · exact absurd h0 (by norm_num)
    rw [if_pos hnT]
  have hb2 : ∑ b ∈ Icc 1 y, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (y + 1)
    have e : Icc 1 y = Ioo 0 (y + 1) := by ext; simp; omega
    rw [e]; simpa using this
  calc _ ≤ ∑ n ∈ Icc 1 y, if n ∈ T then ((n : ℕ) : ℝ)⁻¹ else 0 := sum_le_sum hle
    _ = ∑ n ∈ Icc 1 y ∩ T, ((n : ℕ) : ℝ)⁻¹ := sum_ite_mem _ _ _
    _ ≤ ∑ n ∈ T, ((n : ℕ) : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ range (y + 1) ×ˢ Icc 1 y, (((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℕ) : ℝ)⁻¹ :=
        sum_image_le_of_nonneg fun _ _ => by positivity
    _ = (∑ a ∈ range (y + 1), (1 / 2 : ℝ) ^ a) * ∑ b ∈ Icc 1 y, ((b : ℝ) ^ 2)⁻¹ := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        push_cast
        rw [mul_inv, one_div, inv_pow]
    _ ≤ 2 * 2 := mul_le_mul (sum_geometric_two_le _) hb2 (sum_nonneg fun _ _ => by positivity)
        (by norm_num)
    _ = 4 := by norm_num

/-- `(∑_{m ≤ x} 1_S(m)/m)² ≤ 4 (2 log x + 1)` for the indicator `1_S` of sums of two squares. -/
lemma sum_sumTwoSqInd_div_sq_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m) ^ 2 ≤ 4 * (2 * Real.log x + 1) := by
  have fnn : ∀ m : ℕ, 0 ≤ (sumTwoSqInd m : ℝ) / m :=
    fun m => div_nonneg (Int.cast_nonneg (sumTwoSqInd_nonneg m)) (Nat.cast_nonneg _)
  have hxN : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  have step1 : (∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m) ^ 2 ≤
      ∑ n ∈ Icc 1 (x ^ 2), (((sumTwoSqInd * sumTwoSqInd) n : ℤ) : ℝ) / n := by
    rw [sum_mul_div_eq]
    calc (∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m) ^ 2
        = ∑ e ∈ Icc 1 x, (sumTwoSqInd e : ℝ) / e * ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m := by rw [sq, sum_mul]
      _ ≤ ∑ e ∈ Icc 1 x, (sumTwoSqInd e : ℝ) / e * ∑ d ∈ Icc 1 (x ^ 2 / e), (sumTwoSqInd d : ℝ) / d := by
          refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (fnn e)
          refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl ?_) fun d _ _ => fnn d
          simp only [mem_Icc] at he
          rw [Nat.le_div_iff_mul_le (by omega), sq]
          exact Nat.mul_le_mul_left x he.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hxN)
          fun e _ _ => mul_nonneg (fnn e) (sum_nonneg fun d _ => fnn d)
  have step2 : ∑ n ∈ Icc 1 (x ^ 2), (((sumTwoSqInd * sumTwoSqInd) n : ℤ) : ℝ) / n ≤
      4 * (Real.log ((x ^ 2 : ℕ) : ℝ) + 1) := by
    rw [sumTwoSqInd_mul_self, sum_mul_div_eq]
    calc _ ≤ ∑ e ∈ Icc 1 (x ^ 2), ((((ζ : ArithmeticFunction ℤ) * chi4) e : ℤ) : ℝ) / e * 4 := by
          refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_landauAuxInd_div_le _) ?_
          exact div_nonneg (Int.cast_nonneg (zeta_mul_chi4_nonneg e)) (Nat.cast_nonneg _)
      _ = 4 * ∑ e ∈ Icc 1 (x ^ 2), ((((ζ : ArithmeticFunction ℤ) * chi4) e : ℤ) : ℝ) / e := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_zeta_mul_chi4_div_le _ (le_trans hx hxN))
          (by norm_num)
  have hlog : Real.log ((x ^ 2 : ℕ) : ℝ) = 2 * Real.log x := by
    push_cast; rw [Real.log_pow]; norm_num
  rw [hlog] at step2
  linarith

/-- `(log y)² ≤ 16 √y` for `y ≥ 1`: an explicit bound to absorb powers of `log` into `√y`. -/
lemma log_sq_le_sixteen_mul_sqrt (y : ℝ) (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 16 * √y := by
  have hy0 : 0 ≤ y := by linarith
  have h1 := Real.log_le_rpow_div hy0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have h0 := Real.log_nonneg hy
  have e : (y ^ (1 / 4 : ℝ)) ^ 2 = √y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0, Real.sqrt_eq_rpow]; norm_num
  calc Real.log y ^ 2 ≤ (y ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 16 * √y := by rw [← e]; ring

/-- For a prime power `q = p^k ≤ y`: `log q ≤ Λ q + (log y / log 2) Λ q`, the second term only
when `q` is not prime (then `k ≤ log y / log 2`). -/
lemma log_primePow_le {q y : ℕ} (hq : IsPrimePow q) (hqy : q ≤ y) :
    Real.log q ≤ vonMangoldt q +
      Real.log y / Real.log 2 * (if ¬ q.Prime then vonMangoldt q else 0) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hq
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow]
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  by_cases hk1 : k = 1
  · subst hk1; simp [hp]
  · have hnp : ¬ (p ^ k).Prime := Nat.Prime.not_prime_pow (by omega)
    rw [if_pos hnp]
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpk : ((2 : ℕ) : ℝ) ^ k ≤ (y : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_left hp.two_le k).trans hqy
    have hky : k * Real.log 2 ≤ Real.log y := by
      have := Real.log_le_log (by positivity) hpk
      rw [Real.log_pow] at this; simpa using this
    have hk' : (k : ℝ) ≤ Real.log y / Real.log 2 := (le_div_iff₀ hl2).2 hky
    nlinarith

/-- Chebyshev-type bound over prime powers: `∑_{q ≤ y, q prime power} log q ≤ (log 4 + 4 + 32/log 2) y`,
from Chebyshev's bounds on `ψ` and `ψ - θ`. Use it when `log n = ∑_{p^k ∥ n} log p^k` is summed
over `n ≤ x` (e.g. to bound `∑_{n ≤ x} a(n) log n` for a multiplicative `a`). -/
lemma sum_primePow_log_le (y : ℕ) :
    ∑ q ∈ Icc 1 y with IsPrimePow q, Real.log q ≤ (Real.log 4 + 4 + 32 / Real.log 2) * y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  set c := Real.log y / Real.log 2 with hc_def
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ c := div_nonneg (Real.log_natCast_nonneg y) hl2.le
  have e : Icc 1 y = Ioc 0 y := by ext; simp; omega
  have hpsi : ∑ q ∈ Icc 1 y, vonMangoldt q = Chebyshev.psi y := by
    rw [Chebyshev.psi, Nat.floor_natCast, e]
  have hdiff : ∑ q ∈ Icc 1 y, (if ¬ q.Prime then vonMangoldt q else 0) =
      Chebyshev.psi y - Chebyshev.theta y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter, e]
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  calc ∑ q ∈ Icc 1 y with IsPrimePow q, Real.log q
      ≤ ∑ q ∈ Icc 1 y with IsPrimePow q,
          (vonMangoldt q + c * (if ¬ q.Prime then vonMangoldt q else 0)) := by
        refine sum_le_sum fun q hq => ?_
        simp only [mem_filter, mem_Icc] at hq
        exact log_primePow_le hq.2 hq.1.2
    _ ≤ ∑ q ∈ Icc 1 y, (vonMangoldt q + c * (if ¬ q.Prime then vonMangoldt q else 0)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
          add_nonneg vonMangoldt_nonneg
            (mul_nonneg hc (by split_ifs <;> first | exact vonMangoldt_nonneg | exact le_rfl))
    _ = Chebyshev.psi y + c * (Chebyshev.psi y - Chebyshev.theta y) := by
        rw [sum_add_distrib, ← mul_sum, hpsi, hdiff]
    _ ≤ (Real.log 4 + 4) * y + c * (2 * √y * Real.log y) :=
        add_le_add (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hy1)) hc)
    _ ≤ _ := by
        have hl := log_sq_le_sixteen_mul_sqrt (y : ℝ) hy1
        have hs : √(y : ℝ) * √y = y := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have h1 : Real.log y ^ 2 * √y ≤ 16 * y :=
          calc Real.log y ^ 2 * √y ≤ 16 * √y * √y :=
                mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)
            _ = 16 * y := by rw [mul_assoc, hs]
        have h2 : c * (2 * √y * Real.log y) = 2 / Real.log 2 * (Real.log y ^ 2 * √y) := by
          rw [hc_def]; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.log 2)
        have h4 : 2 / Real.log 2 * (16 * y) = 32 / Real.log 2 * y := by ring
        rw [h2]; nlinarith

/-- `∑_{n ≤ x} 1_S(n) log n ≤ C x ∑_{m ≤ x} 1_S(m)/m` for the indicator `1_S` of sums of two
squares, from `log n = ∑_{p^k ∥ n} log p^k` and `n / p^k ∈ S` for `n ∈ S`. -/
lemma sum_sumTwoSqInd_mul_log_le : ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ∑ n ∈ Icc 1 x, (sumTwoSqInd n : ℝ) * Real.log n ≤ C * x * ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m := by
  classical
  set C := Real.log 4 + 4 + 32 / Real.log 2 with hCdef
  have hC : 0 ≤ C := by
    have := Real.log_pos one_lt_two
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C, fun x hx => ?_⟩
  have fR : ∀ n, 0 ≤ (sumTwoSqInd n : ℝ) := fun n => Int.cast_nonneg (sumTwoSqInd_nonneg n)
  have fle : ∀ n p, p.Prime → n ≠ 0 → (sumTwoSqInd n : ℝ) ≤ sumTwoSqInd (n / p ^ n.factorization p) := by
    intro n p hp hn
    have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
      (Nat.coprime_ordCompl hp hn).pow_left _
    have hmul : sumTwoSqInd n = sumTwoSqInd (p ^ n.factorization p) * sumTwoSqInd (n / p ^ n.factorization p) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
      exact sumTwoSqInd_isMultiplicative.map_mul_of_coprime hcop
    rw [hmul]; push_cast
    rcases sumTwoSqInd_zero_or_one (p ^ n.factorization p) with h0 | h0 <;> rw [h0] <;> simp [fR]
  set S := (Icc 1 x ×ˢ Icc 1 x).filter (fun np : ℕ × ℕ => np.2 ∈ np.1.primeFactors) with hS
  set T := (Icc 1 x ×ˢ Icc 1 x).filter
    (fun mq : ℕ × ℕ => mq.2 ∈ (Icc 1 (x / mq.1)).filter IsPrimePow) with hT
  set φ : ℕ × ℕ → ℕ × ℕ := fun np =>
    (np.1 / np.2 ^ np.1.factorization np.2, np.2 ^ np.1.factorization np.2) with hφ
  have hL : ∑ n ∈ Icc 1 x, (sumTwoSqInd n : ℝ) * Real.log n =
      ∑ np ∈ S, (sumTwoSqInd np.1 : ℝ) * Real.log ((np.2 ^ np.1.factorization np.2 : ℕ) : ℝ) := by
    rw [Finset.sum_finset_product S (Icc 1 x) (fun n => n.primeFactors)]
    · refine sum_congr rfl fun n _ => ?_
      dsimp only
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      push_cast; rw [Real.log_pow]
    · rintro ⟨n, p⟩
      simp only [hS, mem_filter, mem_product, mem_Icc]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        have hp := (Nat.prime_of_mem_primeFactors h2).one_le
        have := Nat.le_of_mem_primeFactors h2
        exact ⟨⟨h1, hp, by omega⟩, h2⟩
  have hR : ∑ mq ∈ T, (sumTwoSqInd mq.1 : ℝ) * Real.log mq.2 =
      ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) * ∑ q ∈ Icc 1 (x / m) with IsPrimePow q, Real.log q := by
    rw [Finset.sum_finset_product T (Icc 1 x) (fun m => (Icc 1 (x / m)).filter IsPrimePow)]
    · exact sum_congr rfl fun m _ => by dsimp only; exact (mul_sum _ _ _).symm
    · rintro ⟨m, q⟩
      simp only [hT, mem_filter, mem_product, mem_Icc]
      constructor
      · tauto
      · rintro ⟨h1, h2, h3⟩
        have := Nat.div_le_self x m
        exact ⟨⟨h1, h2.1, by omega⟩, h2, h3⟩
  have hinj : Set.InjOn φ S := by
    rintro ⟨n, p⟩ hnp ⟨n', p'⟩ hnp' he
    simp only [hS, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hnp hnp'
    simp only [hφ, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have hp := Nat.prime_of_mem_primeFactors hnp.2
    have hp' := Nat.prime_of_mem_primeFactors hnp'.2
    have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hnp.2)
    have hpp : p = p' := by
      have : p ∣ p' ^ n'.factorization p' := h2 ▸ dvd_pow_self p hk.ne'
      exact (Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow this)
    subst hpp
    have : n = n' := by
      calc n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
            (Nat.ordProj_mul_ordCompl_eq_self n p).symm
        _ = p ^ n'.factorization p * (n' / p ^ n'.factorization p) := by rw [h1, h2]
        _ = n' := Nat.ordProj_mul_ordCompl_eq_self n' p
    rw [this]
  have hmaps : ∀ np ∈ S, φ np ∈ T := by
    rintro ⟨n, p⟩ hnp
    simp only [hS, mem_filter, mem_product, mem_Icc] at hnp
    have hn : n ≠ 0 := by omega
    have hp := Nat.prime_of_mem_primeFactors hnp.2
    have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hnp.2)
    have hqm := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm1 : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn
    have hq1 : 0 < p ^ n.factorization p := pow_pos hp.pos _
    have hqn : p ^ n.factorization p ≤ n := Nat.ordProj_le p hn
    have hmn : n / p ^ n.factorization p ≤ n := Nat.ordCompl_le n p
    simp only [hT, hφ, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, ?_⟩, hp.isPrimePow.pow hk.ne'⟩
    rw [Nat.le_div_iff_mul_le hm1, hqm]; exact hnp.1.1.2
  calc ∑ n ∈ Icc 1 x, (sumTwoSqInd n : ℝ) * Real.log n
      = ∑ np ∈ S, (sumTwoSqInd np.1 : ℝ) * Real.log ((np.2 ^ np.1.factorization np.2 : ℕ) : ℝ) := hL
    _ ≤ ∑ np ∈ S, (sumTwoSqInd (φ np).1 : ℝ) * Real.log (φ np).2 := by
        refine sum_le_sum fun np hnp => ?_
        simp only [hS, mem_filter, mem_product, mem_Icc] at hnp
        exact mul_le_mul_of_nonneg_right
          (fle np.1 np.2 (Nat.prime_of_mem_primeFactors hnp.2) (by omega))
          (Real.log_natCast_nonneg _)
    _ = ∑ mq ∈ S.image φ, (sumTwoSqInd mq.1 : ℝ) * Real.log mq.2 := by
        rw [sum_image fun a ha b hb hab => hinj ha hb hab]
    _ ≤ ∑ mq ∈ T, (sumTwoSqInd mq.1 : ℝ) * Real.log mq.2 :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmaps)
          fun mq _ _ => mul_nonneg (fR _) (Real.log_natCast_nonneg _)
    _ = ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) * ∑ q ∈ Icc 1 (x / m) with IsPrimePow q, Real.log q := hR
    _ ≤ ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) * (C * ((x / m : ℕ) : ℝ)) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (sum_primePow_log_le _) (fR m)
    _ ≤ ∑ m ∈ Icc 1 x, C * x * ((sumTwoSqInd m : ℝ) / m) := by
        refine sum_le_sum fun m _ => ?_
        have : ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / m := Nat.cast_div_le
        calc (sumTwoSqInd m : ℝ) * (C * ((x / m : ℕ) : ℝ)) ≤ (sumTwoSqInd m : ℝ) * (C * ((x : ℝ) / m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hC) (fR m)
          _ = C * x * ((sumTwoSqInd m : ℝ) / m) := by ring
    _ = C * x * ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m := (mul_sum _ _ _).symm

open scoped Classical in
/-- The number of sums of two squares in `[1, x]` is `∑_{m ≤ x} sumTwoSqInd m`. -/
lemma card_sumTwoSq_eq_sum (x : ℕ) :
    (#{m ∈ Icc 1 x | ∃ a b, m = a ^ 2 + b ^ 2} : ℝ) = ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) := by
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun m hm => ?_
  have : 0 < m := by simp only [mem_Icc] at hm; omega
  rw [sumTwoSqInd_apply]
  simp only [this, true_and]
  split_ifs <;> simp

open scoped Classical in
/-- **Landau's upper bound** for sums of two squares: the number of `m ≤ x` that are sums of two
squares is at most `C x / √(log x)`. Use it to show that sums of two squares have density zero, or
to bound distinct distances of a grid (the Erdős–Moser `O(n / √(log n))` bound, Erdős 89). -/
theorem card_sumTwoSq_le : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
    (#{m ∈ Icc 1 x | ∃ a b, m = a ^ 2 + b ^ 2} : ℝ) ≤ C * x / √(Real.log x) := by
  obtain ⟨C, hC⟩ := sum_sumTwoSqInd_mul_log_le
  refine ⟨1 + 8 * |C|, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by omega
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  set L := Real.log x with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hxR
  have hlog2 := Real.log_two_gt_d9
  have hLpos : 0 < L := by linarith
  have fR : ∀ n, 0 ≤ (sumTwoSqInd n : ℝ) := fun n => Int.cast_nonneg (sumTwoSqInd_nonneg n)
  set A := ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) / m with hA_def
  have hA0 : 0 ≤ A := sum_nonneg fun m _ => div_nonneg (fR m) (Nat.cast_nonneg _)
  have hA2 : A ^ 2 ≤ 16 * L := (sum_sumTwoSqInd_div_sq_le x hx1).trans (by nlinarith)
  have hA : A ≤ 4 * √L := by
    nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg L]
  have hlogsum := hC x hx1
  have hCA : C * x * A ≤ |C| * x * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)) hA0
  have hpt : ∀ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) ≤
      (if m * m ≤ x then 1 else 0) + 2 / L * ((sumTwoSqInd m : ℝ) * Real.log m) := by
    intro m _
    have hnn : 0 ≤ 2 / L * ((sumTwoSqInd m : ℝ) * Real.log m) :=
      mul_nonneg (by positivity) (mul_nonneg (fR m) (Real.log_natCast_nonneg m))
    split_ifs with hmm
    · rcases sumTwoSqInd_zero_or_one m with h | h <;> rw [h] at hnn ⊢ <;> push_cast at hnn ⊢ <;> linarith
    · push_neg at hmm
      have hlm : L ≤ 2 * Real.log m := by
        have e2 : Real.log ((m : ℝ) ^ 2) = 2 * Real.log m := by simp [Real.log_pow]
        rw [← e2]
        exact Real.log_le_log (by positivity) (by rw [← sq] at hmm; exact_mod_cast hmm.le)
      have e : 2 / L * ((sumTwoSqInd m : ℝ) * Real.log m) = (sumTwoSqInd m : ℝ) * (2 * Real.log m / L) := by ring
      rw [zero_add, e]
      exact le_mul_of_one_le_right (fR m) ((one_le_div hLpos).2 hlm)
  have hcount : ∑ m ∈ Icc 1 x, (if m * m ≤ x then (1 : ℝ) else 0) ≤ √(x : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    calc ((#{m ∈ Icc 1 x | m * m ≤ x} : ℕ) : ℝ) ≤ (Nat.sqrt x : ℝ) := by
          have : {m ∈ Icc 1 x | m * m ≤ x} ⊆ Icc 1 (Nat.sqrt x) := by
            intro m hm
            simp only [mem_filter, mem_Icc] at hm ⊢
            exact ⟨hm.1.1, Nat.le_sqrt.2 hm.2⟩
          have := card_le_card this
          rw [Nat.card_Icc, Nat.add_sub_cancel] at this
          exact_mod_cast this
      _ ≤ √(x : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hsL : √L * √L = L := Real.mul_self_sqrt hLpos.le
  have hsLpos : 0 < √L := Real.sqrt_pos.2 hLpos
  have hsqrt : √(x : ℝ) ≤ x / √L := by
    rw [le_div_iff₀ hsLpos]
    have : √L ≤ √(x : ℝ) := Real.sqrt_le_sqrt (Real.log_le_self (Nat.cast_nonneg _))
    calc √(x : ℝ) * √L ≤ √(x : ℝ) * √x := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hmain : 2 / L * (|C| * x * A) ≤ 8 * |C| * x / √L := by
    calc 2 / L * (|C| * x * A) ≤ 2 / L * (|C| * x * (4 * √L)) := by gcongr
      _ = 8 * |C| * x / √L := by
          rw [div_mul_eq_mul_div, div_eq_div_iff hLpos.ne' hsLpos.ne']
          linear_combination (8 * |C| * x) * hsL
  calc (#{m ∈ Icc 1 x | ∃ a b, m = a ^ 2 + b ^ 2} : ℝ) = ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) :=
        card_sumTwoSq_eq_sum x
    _ ≤ ∑ m ∈ Icc 1 x, ((if m * m ≤ x then 1 else 0) + 2 / L * ((sumTwoSqInd m : ℝ) * Real.log m)) :=
        sum_le_sum hpt
    _ = ∑ m ∈ Icc 1 x, (if m * m ≤ x then (1 : ℝ) else 0) +
          2 / L * ∑ m ∈ Icc 1 x, (sumTwoSqInd m : ℝ) * Real.log m := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ √(x : ℝ) + 2 / L * (|C| * x * A) :=
        add_le_add hcount (mul_le_mul_of_nonneg_left (hlogsum.trans hCA) (by positivity))
    _ ≤ x / √L + 8 * |C| * x / √L := add_le_add hsqrt hmain
    _ = (1 + 8 * |C|) * x / √L := by ring

end AquiferMemo
