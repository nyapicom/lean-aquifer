/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/53.lean, Apache-2.0),
`Erdos53.erdos_53.variants.upper`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos53-upper.md).
次: Work の節を subagent に 1 つずつ。(a) card_boxProd・mem_boxProd_bounds・prod_mem_boxProd
（Nat.factorization で指数を読む）、(b) card_sumsAndProducts_le、(c) exists_primes_le_sq
（Chebyshev.pi_ge' を x = E² で）、(d) real_bound（L = E log E、log L ≤ 2 log E）。
-/
import FormalConjectures.ErdosProblems.«53»

/-
Proof sketch (a box of smooth numbers, in the spirit of Erdős–Szemerédi 1983, Theorem 2).
Fix E ≥ 2 and E distinct primes q₁, …, q_E ≤ E² (Chebyshev: π(E²) ≥ E for large E).
A = {∏ q_i ^ e_i : 0 ≤ e_i < E}. By unique factorization n := |A| = E ^ E.
(1) Every a ∈ A satisfies 1 ≤ a ≤ (E²) ^ (E·E). So the sums of nonempty subsets of A lie in
    [1, n · (E²)^(E·E)]: at most n · (E²)^(E·E) values.
(2) The product of a nonempty S ⊆ A is ∏ q_i ^ f_i with f_i ≤ |S| (E - 1) < n E + 1, so it lies
    in the box with exponents < nE + 1: at most (nE + 1) ^ E values.
(3) Total ≤ n (E²)^(E²) + (nE + 1)^E ≤ 2 E^(3E²), so log total ≤ log 2 + 3 E² log E.
    With L = log n = E log E ≤ E², L² / log L ≥ E² log E / 2, so c = 8 works (log L > 0 as E ≥ 2).
Given N, take E = max N E₀ 2; then N ≤ E ≤ E ^ E = n.
-/

namespace Erdos53UpperDogfood

open Finset

/-- The numbers `∏_{q ∈ B} q ^ e q` with every exponent `e q < E` (a box of `B`-smooth
numbers). -/
def boxProd (B : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : B => range E).image fun e => ∏ q : B, (q : ℕ) ^ e q

/-- For all large `E` there are `E` distinct primes, each at most `E ^ 2`
(from Chebyshev's lower bound on the prime counting function). -/
lemma exists_primes_le_sq :
    ∃ E₀ : ℕ, ∀ E ≥ E₀, ∃ B : Finset ℕ, B.card = E ∧ ∀ p ∈ B, p.Prime ∧ p ≤ E ^ 2 := by
  sorry

/-- A box of smooth numbers over a set of primes `B` with exponents `< E` has exactly
`E ^ |B|` elements (unique factorization). -/
lemma card_boxProd {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (E : ℕ) :
    (boxProd B E).card = E ^ B.card := by
  sorry

/-- Elements of a box of smooth numbers over primes `≤ M` with exponents `< E` lie in
`[1, M ^ (|B| E)]`. -/
lemma mem_boxProd_bounds {B : Finset ℕ} {M E a : ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ M)
    (ha : a ∈ boxProd B E) : 1 ≤ a ∧ a ≤ M ^ (B.card * E) := by
  sorry

/-- The product of a set `S` of at most `k` elements of the box with exponents `< E` lies in the
box with exponents `< k E + 1`. -/
lemma prod_mem_boxProd {B S : Finset ℕ} {E k : ℕ} (hS : S ⊆ boxProd B E) (hk : S.card ≤ k) :
    ∏ a ∈ S, a ∈ boxProd B (k * E + 1) := by
  sorry

/-- The number of sums and products of distinct elements of `A` is at most `|A| M + |P|` when
every element of `A` lies in `[1, M]` and the product of every nonempty subset of `A` lies in
`P`. -/
lemma card_sumsAndProducts_le (A P : Finset ℤ) (M : ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) (hP : ∀ S ⊆ A, S.Nonempty → ∏ b ∈ S, b ∈ P) :
    (Erdos53.sumsAndProducts A).card ≤ A.card * M + P.card := by
  sorry

/-- The final numerical inequality: with `n = E ^ E`,
`n (E²)^(E·E) + (nE + 1)^E ≤ exp (8 (log n)² / log (log n))` for `E ≥ 2`. -/
lemma real_bound {E : ℕ} (hE : 2 ≤ E) :
    ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ) ≤
      Real.exp (8 * Real.log ((E ^ E : ℕ) : ℝ) ^ 2 / Real.log (Real.log ((E ^ E : ℕ) : ℝ))) := by
  sorry

/-- Erdős 53, upper variant: there are arbitrarily large sets of integers with at most
`exp (c (log |A|)² / log log |A|)` sums and products of distinct elements. -/
theorem erdos_53_upper : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ A : Finset ℤ, N ≤ A.card ∧
    ((Erdos53.sumsAndProducts A).card : ℝ) ≤
      Real.exp (c * Real.log A.card ^ 2 / Real.log (Real.log A.card)) := by
  obtain ⟨E₀, hE₀⟩ := exists_primes_le_sq
  refine ⟨8, by norm_num, fun N => ?_⟩
  set E := max (max N E₀) 2 with hEdef
  have hE2 : 2 ≤ E := le_max_right _ _
  obtain ⟨B, hBcard, hB⟩ := hE₀ E (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  set A : Finset ℕ := boxProd B E with hAdef
  have hAcard : A.card = E ^ E := by rw [hAdef, card_boxProd hBp, hBcard]
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hcard : (A.image (Nat.cast : ℕ → ℤ)).card = E ^ E := by
    rw [card_image_of_injective _ hinj, hAcard]
  refine ⟨A.image (Nat.cast : ℕ → ℤ), ?_, ?_⟩
  · rw [hcard]
    calc N ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
      _ ≤ E ^ E := Nat.le_self_pow (by omega) E
  · have hmain : (Erdos53.sumsAndProducts (A.image (Nat.cast : ℕ → ℤ))).card ≤
        E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E := by
      have h := card_sumsAndProducts_le (A.image (Nat.cast : ℕ → ℤ))
        ((boxProd B (E ^ E * E + 1)).image (Nat.cast : ℕ → ℤ)) ((E ^ 2) ^ (E * E)) ?_ ?_
      · refine h.trans ?_
        rw [hcard, card_image_of_injective _ hinj, card_boxProd hBp, hBcard]
      · intro a ha
        obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
        obtain ⟨h1, h2⟩ := mem_boxProd_bounds hB ha'
        rw [hBcard] at h2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · intro S hS _
        obtain ⟨S', hS', rfl⟩ := Finset.subset_image_iff.1 hS
        rw [prod_image fun x _ y _ h => hinj h, ← Nat.cast_prod]
        refine mem_image_of_mem _ (prod_mem_boxProd hS' ?_)
        rw [← hAcard]
        exact card_le_card hS'
    rw [hcard]
    calc ((Erdos53.sumsAndProducts (A.image (Nat.cast : ℕ → ℤ))).card : ℝ)
        ≤ ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ) := by exact_mod_cast hmain
      _ ≤ _ := real_bound hE2

end Erdos53UpperDogfood
