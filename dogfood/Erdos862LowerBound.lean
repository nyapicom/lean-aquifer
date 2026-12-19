import FormalConjectures.ErdosProblems.«862»
import AquiferMemo.Sidon

/-!
Erdős 862 `variants.lower_bound`: Saxton–Thomason [SaTh15] lower bound on the number of
maximal Sidon subsets of `{1, …, N}`,
`∀ ε > 0, ∀ᶠ N in atTop, 2 ^ ((0.16 - ε) * N ^ (1 / 2)) ≤ numMaximalSidonSets N`.

Proof sketch (Bose–Chowla modular Sidon 4-lift + maximal extension + Lindström bound,
reusing `AquiferMemo.card_sidon_subsets_ge_of_prime`, `AquiferMemo.exists_maximal_sidon_subset`,
and `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`):
1. `AquiferMemo.card_sidon_subsets_ge_of_prime` (`k = 4`) gives at least `5 ^ p` Sidon subsets of
   `Icc 1 N` whenever `4 * (p ^ 2 - 1) ≤ N` (via `AquiferMemo.card_sidon_subsets_ge_of_modSidon`).
2. Every Sidon subset of `Icc 1 N` extends to a maximal one (`AquiferMemo.exists_maximal_sidon_subset`),
   and each maximal Sidon subset `B ⊆ Icc 1 N` has `|B| ≤ √N + N ^ (1 / 4) + 1`
   (`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`), hence at most `2 ^ (√N + N ^ (1 / 4) + 1)`
   subsets. Thus `5 ^ p ≤ numMaximalSidonSets N * 2 ^ (√N + N ^ (1 / 4) + 1)`.
3. Using `5 ^ 25 > 2 ^ 58` (so `2 ^ (58 / 25) ≤ 5`, where `(58 / 25) / 2 = 1.16`) and Mathlib's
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

/-- Every Sidon subset of `{1, …, N}` is contained in a maximal one, and each maximal Sidon
subset has at most `√N + N ^ (1 / 4) + 1` elements (Lindström), giving an upper bound on
`(sidonSubsetsFinset N).card` in terms of `Erdos862.numMaximalSidonSets N`. -/
lemma card_sidon_subsets_le_numMaximalSidonSets_mul (N : ℕ) :
    ((sidonSubsetsFinset N).card : ℝ) ≤
      (Erdos862.numMaximalSidonSets N : ℝ) *
        (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
  let MFin : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun A => Set.IsMaximalSidonSetIn (A : Set ℕ) N)
  have hMFin_card : MFin.card = Erdos862.numMaximalSidonSets N := by
    rw [← Set.ncard_coe_finset MFin, Erdos862.numMaximalSidonSets]
    congr 1
    ext A
    simp [MFin, Finset.mem_powerset]
  have hcov : sidonSubsetsFinset N ⊆ MFin.biUnion Finset.powerset := by
    intro A₀ hA₀
    rw [sidonSubsetsFinset, Finset.mem_filter, Finset.mem_powerset] at hA₀
    obtain ⟨B, hA₀B, hBU, hB_sidon, hB_max⟩ :=
      AquiferMemo.exists_maximal_sidon_subset hA₀.1 hA₀.2
    refine Finset.mem_biUnion.mpr ⟨B, ?_, Finset.mem_powerset.mpr hA₀B⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hBU, ?_, hB_sidon, ?_⟩
    · intro x hx
      exact Finset.mem_Icc.mp (hBU hx)
    · intro x hx hxB
      have hmax := hB_max x (Finset.mem_Icc.mpr hx) hxB
      simpa [Finset.coe_insert, Set.union_singleton] using hmax
  have hcard_le : (sidonSubsetsFinset N).card ≤ ∑ B ∈ MFin, B.powerset.card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((sidonSubsetsFinset N).card : ℝ)
      ≤ ∑ B ∈ MFin, (B.powerset.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ B ∈ MFin, (2 : ℝ) ^ (B.card : ℝ) := by
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rw [Finset.card_powerset]
          push_cast
          rw [Real.rpow_natCast]
    _ ≤ ∑ _B ∈ MFin, (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun B hB => ?_)
          rw [Finset.mem_filter, Finset.mem_powerset] at hB
          have hB_le := AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one B N hB.2.isSidon hB.1
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le
    _ = (Erdos862.numMaximalSidonSets N : ℝ) *
          (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hMFin_card]

/-- Elementary power comparison `2 ^ (58 / 25) ≤ 5` (since `2 ^ 58 ≤ 5 ^ 25`). -/
lemma two_rpow_58_div_25_le_five : (2 : ℝ) ^ (58 / 25 : ℝ) ≤ 5 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (25 : ℕ) ≠ 0) (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (58 / 25 : ℝ)) 25, ← Real.rpow_mul (by norm_num)]
  have h58 : (58 / 25 : ℝ) * ((25 : ℕ) : ℝ) = (58 : ℕ) := by norm_num
  rw [h58, Real.rpow_natCast]
  norm_num

/-- For every `ε > 0`, eventually for `N : ℕ` there exists a prime `p` with `4 * (p ^ 2 - 1) ≤ N`
and `(0.16 - ε) * N ^ (1 / 2) + (√N + N ^ (1 / 4) + 1) ≤ (58 / 25) * p`. -/
lemma eventually_exists_prime_and_exponent_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, Nat.Prime p ∧ 4 * (p ^ 2 - 1) ≤ N ∧
        ((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ) +
            (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) ≤
          (58 / 25 : ℝ) * (p : ℝ) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have h_tend : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil ((max b 0 * 2) ^ 2), fun N hN => ?_⟩
    have h1 : (max b 0 * 2) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have h2 : max b 0 * 2 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ max b 0 * 2)]
      exact Real.sqrt_le_sqrt h1
    linarith [le_max_left b 0]
  have h_prime : ∀ᶠ N : ℕ in atTop,
      ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) ∈ Set.Ioc ((1 - δ) * (Real.sqrt (N : ℝ) / 2))
        (Real.sqrt (N : ℝ) / 2) :=
    h_tend.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hδ)
  have h_tail : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (4⁻¹ : ℝ) + 1 ≤ (ε / 2) * Real.sqrt (N : ℝ) := by
    rw [eventually_atTop]
    refine ⟨Nat.ceil ((max (4 / ε) 1) ^ 4), fun N hN => ?_⟩
    let u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
    have hM_le : max (4 / ε) 1 ≤ u := by
      have hN' : (max (4 / ε) 1) ^ (4 : ℕ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      have hrpow := Real.rpow_le_rpow (by positivity) hN' (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      have h_id : ((max (4 / ε) 1) ^ (4 : ℕ)) ^ (4⁻¹ : ℝ) = max (4 / ε) 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h_id] at hrpow
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hM_le
    have hu_eps : 4 / ε ≤ u := le_trans (le_max_left _ _) hM_le
    have hu2 : 2 ≤ (ε / 2) * u := by
      have hmul := mul_le_mul_of_nonneg_left hu_eps (by positivity : 0 ≤ ε / 2)
      have h_eq : (ε / 2) * (4 / ε) = 2 := by field_simp; norm_num
      linarith
    have hu_sq : u ^ 2 = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have h_step : u + 1 ≤ (ε / 2) * u ^ 2 := by nlinarith
    simpa [u, hu_sq] using h_step
  filter_upwards [h_prime, h_tail] with N ⟨p, hp, hp_gt, hp_le⟩ htail
  refine ⟨p, hp, ?_, ?_⟩
  · have h2p : 2 * (p : ℝ) ≤ Real.sqrt (N : ℝ) := by linarith
    have hsq : (2 * (p : ℝ)) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2p 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
    have h4p : 4 * p ^ 2 ≤ N := by
      exact_mod_cast (by linarith : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (N : ℝ))
    omega
  · have h_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) :=
      (Real.sqrt_eq_rpow (N : ℝ)).symm
    have h58 : (58 / 25 : ℝ) * ((1 - δ) * (Real.sqrt (N : ℝ) / 2)) ≤ (58 / 25 : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hp_gt.le (by norm_num)
    have h_coeff : (0.16 : ℝ) - ε + 1 + ε / 2 ≤ (58 / 25 : ℝ) * ((1 - δ) / 2) := by
      linarith
    have h_mul : ((0.16 : ℝ) - ε + 1 + ε / 2) * Real.sqrt (N : ℝ) ≤
        (58 / 25 : ℝ) * ((1 - δ) / 2) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right h_coeff (Real.sqrt_nonneg _)
    rw [h_sqrt]
    have h58' : (58 / 25 : ℝ) * ((1 - δ) / 2) * Real.sqrt (N : ℝ) =
        (58 / 25 : ℝ) * ((1 - δ) * (Real.sqrt (N : ℝ) / 2)) := by ring
    linarith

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
          exact_mod_cast AquiferMemo.card_sidon_subsets_ge_of_prime (k := 4) hp hN
    _ ≤ (Erdos862.numMaximalSidonSets N : ℝ) *
          (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) :=
          card_sidon_subsets_le_numMaximalSidonSets_mul N

end Erdos862LowerBound
