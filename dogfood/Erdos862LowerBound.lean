import FormalConjectures.ErdosProblems.«862»
import AquiferMemo.Sidon

/-!
Erdős 862 `variants.lower_bound`: Saxton–Thomason [SaTh15] lower bound on the number of
maximal Sidon subsets of `{1, …, N}`,
`∀ ε > 0, ∀ᶠ N in atTop, 2 ^ ((0.16 - ε) * N ^ (1 / 2)) ≤ numMaximalSidonSets N`.

Proof sketch (Bose–Chowla modular Sidon 4-lift + maximal extension + Lindström bound,
reusing `AquiferMemo.exists_modSidon_Icc_card_prime`, `AquiferMemo.exists_maximal_sidon_subset`,
and `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`):
1. Given any modular Sidon set `S₁ ⊆ Icc 1 M` (injecting into `ZMod M`) and `k * M ≤ N`,
   each choice `f : S₁ → Option (Fin k)` selects at most one lift `s + r * M ∈ Icc 1 N` per
   `s ∈ S₁`. Distinct choices produce distinct Sidon subsets of `Icc 1 N`, giving at least
   `(k + 1) ^ S₁.card` Sidon subsets of `Icc 1 N`.
2. Taking `k = 4` and a Bose–Chowla modular Sidon set `S₁ ⊆ Icc 1 (p ^ 2 - 1)` of size `p`
   (`AquiferMemo.exists_modSidon_Icc_card_prime`) yields at least `5 ^ p` Sidon subsets of
   `Icc 1 N` whenever `4 * (p ^ 2 - 1) ≤ N`.
3. Every Sidon subset of `Icc 1 N` extends to a maximal one (`AquiferMemo.exists_maximal_sidon_subset`),
   and each maximal Sidon subset `B ⊆ Icc 1 N` has `|B| ≤ √N + N ^ (1 / 4) + 1`
   (`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`), hence at most `2 ^ (√N + N ^ (1 / 4) + 1)`
   subsets. Thus `5 ^ p ≤ numMaximalSidonSets N * 2 ^ (√N + N ^ (1 / 4) + 1)`.
4. Using `5 ^ 25 > 2 ^ 58` (so `2 ^ (58 / 25) ≤ 5`, where `(58 / 25) / 2 = 1.16`) and Mathlib's
   small prime gaps (`Nat.eventually_exists_prime_mem_Ioc_sub`) around `x = √N / 2`, eventually
   there is a prime `p` with `4 * (p ^ 2 - 1) ≤ N` and
   `(0.16 - ε) * N ^ (1 / 2) + (√N + N ^ (1 / 4) + 1) ≤ (58 / 25) * p`, giving the bound.
-/

open Filter
open scoped Classical

namespace Erdos862LowerBound

/-- The family of all Sidon subsets of `{1, …, N}` as a `Finset`. -/
noncomputable def sidonSubsetsFinset (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (fun A => IsSidon (A : Set ℕ))

/-- For any modular Sidon set `S₁ ⊆ {1, …, M}` (injecting into `ZMod M`) and any `k` with
`k * M ≤ N`, choosing at most one lift `s + r * M` (`0 ≤ r < k`) per element `s ∈ S₁`
produces `(k + 1) ^ S₁.card` distinct Sidon subsets of `{1, …, N}`. -/
lemma card_sidon_subsets_ge_of_modSidon {M k N : ℕ} (hM : 0 < M) (hkM : k * M ≤ N)
    (S₁ : Finset ℕ) (hS₁_sub : S₁ ⊆ Finset.Icc 1 M)
    (hS₁_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S₁ : Set ℕ))
    (hS₁_sidon : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      (a : ZMod M) + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    (k + 1) ^ S₁.card ≤ (sidonSubsetsFinset N).card := by
  sorry

/-- For any prime `p` and `N` with `4 * (p ^ 2 - 1) ≤ N`, there are at least `5 ^ p` Sidon
subsets of `{1, …, N}` (via a 4-lift of a Bose–Chowla modular Sidon set). -/
lemma card_sidon_subsets_ge_five_pow {p N : ℕ} (hp : Nat.Prime p) (hN : 4 * (p ^ 2 - 1) ≤ N) :
    5 ^ p ≤ (sidonSubsetsFinset N).card := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨S₁, hsub, hcard, hinj, hsidon⟩ := AquiferMemo.exists_modSidon_Icc_card_prime p
  have hM : 0 < p ^ 2 - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have h := card_sidon_subsets_ge_of_modSidon hM hN S₁ hsub hinj hsidon
  simpa [hcard] using h

/-- Every Sidon subset of `{1, …, N}` is contained in a maximal one, and each maximal Sidon
subset has at most `√N + N ^ (1 / 4) + 1` elements (Lindström), giving an upper bound on
`(sidonSubsetsFinset N).card` in terms of `Erdos862.numMaximalSidonSets N`. -/
lemma card_sidon_subsets_le_numMaximalSidonSets_mul (N : ℕ) :
    ((sidonSubsetsFinset N).card : ℝ) ≤
      (Erdos862.numMaximalSidonSets N : ℝ) *
        (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
  sorry

/-- Elementary power comparison `2 ^ (58 / 25) ≤ 5` (since `2 ^ 58 ≤ 5 ^ 25`). -/
lemma two_rpow_58_div_25_le_five : (2 : ℝ) ^ (58 / 25 : ℝ) ≤ 5 := by
  sorry

/-- For every `ε > 0`, eventually for `N : ℕ` there exists a prime `p` with `4 * (p ^ 2 - 1) ≤ N`
and `(0.16 - ε) * N ^ (1 / 2) + (√N + N ^ (1 / 4) + 1) ≤ (58 / 25) * p`. -/
lemma eventually_exists_prime_and_exponent_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, Nat.Prime p ∧ 4 * (p ^ 2 - 1) ≤ N ∧
        ((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ) +
            (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) ≤
          (58 / 25 : ℝ) * (p : ℝ) := by
  sorry

/-- **Erdős Problem 862 (lower bound, Saxton–Thomason [SaTh15])**: for every `ε > 0`,
eventually `2 ^ ((0.16 - ε) * N ^ (1 / 2)) ≤ numMaximalSidonSets N`. -/
theorem erdos_862_variants_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        (Erdos862.numMaximalSidonSets N : ℝ) := by
  filter_upwards [eventually_exists_prime_and_exponent_bound ε hε] with N ⟨p, hp, hN, hexp⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) *
        (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1)
      = (2 : ℝ) ^ ((((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) +
          (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ ((58 / 25 : ℝ) * (p : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (58 / 25 : ℝ)) ^ p := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (5 : ℝ) ^ p :=
          pow_le_pow_left₀ (by positivity) two_rpow_58_div_25_le_five p
    _ ≤ ((sidonSubsetsFinset N).card : ℝ) := by
          exact_mod_cast card_sidon_subsets_ge_five_pow hp hN
    _ ≤ (Erdos862.numMaximalSidonSets N : ℝ) *
          (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) :=
          card_sidon_subsets_le_numMaximalSidonSets_mul N

end Erdos862LowerBound
