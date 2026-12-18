import FormalConjectures.ErdosProblems.«158»
import AquiferMemo.Counting
import AquiferMemo.Sidon

/-!
Erdős 158 `variants.isSidon`: for any infinite Sidon set `A ⊆ ℕ`,
`liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ)) atTop = 0`.

Proof sketch (reusing `AquiferMemo.liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero`,
`AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three`, and
`AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`):
1. Counting comparison (`ncard_inter_Iio_le_ncard_inter_Icc_add_one`):
   `(A ∩ Set.Iio N).ncard ≤ (A ∩ Set.Icc 1 N).ncard + 1`.
2. Combine `AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero`,
   `AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three` (for `IsCoboundedUnder (· ≥ ·)`), and
   `1 / √N → 0` via `AquiferMemo.liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero`.
-/

namespace Erdos158IsSidon

open Filter

/-- For any set `A ⊆ ℕ` and `N : ℕ`, `|A ∩ [0, N)| ≤ |A ∩ [1, N]| + 1` (at most `0` is added). -/
lemma ncard_inter_Iio_le_ncard_inter_Icc_add_one (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Iio N).ncard ≤ (A ∩ Set.Icc 1 N).ncard + 1 := by
  have hsub : A ∩ Set.Iio N ⊆ insert 0 (A ∩ Set.Icc 1 N) := by
    intro x ⟨hxA, hxlt⟩
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 ⟨hxA, hxpos, le_of_lt hxlt⟩
  have hfin : (A ∩ Set.Icc 1 N).Finite :=
    (Set.finite_Icc 1 N).subset Set.inter_subset_right
  exact (Set.ncard_le_ncard hsub (hfin.insert 0)).trans (Set.ncard_insert_le 0 _)

/-- Erdős 158 `variants.isSidon`: for any infinite Sidon set `A ⊆ ℕ`,
`liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ)) atTop = 0`. -/
theorem erdos_158_isSidon {A : Set ℕ} (_hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ)) atTop = 0 := by
  refine AquiferMemo.liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero
    (g := fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / Real.sqrt (N : ℝ))
    (h := fun N : ℕ => 1 / Real.sqrt (N : ℝ)) ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hrpow : (N : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [Real.rpow_div_two_eq_sqrt (-1) (Nat.cast_nonneg N), Real.rpow_neg_one]
    have hcard : ((A ∩ Set.Iio N).ncard : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ) + 1 := by
      exact_mod_cast ncard_inter_Iio_le_ncard_inter_Icc_add_one A N
    rw [hrpow, ← div_eq_mul_inv, ← add_div]
    exact div_le_div_of_nonneg_right hcard hsqrt_pos.le
  · refine Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 3) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three A hAsid N hN
  · exact AquiferMemo.sidon_liminf_ncard_div_sqrt_eq_zero A hAsid
  · have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 ^ 2), fun n hn => by
        have h1 : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        have h2 : max b 0 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg n)]
          exact h1
        exact (le_max_left b 0).trans h2⟩)
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt

end Erdos158IsSidon
