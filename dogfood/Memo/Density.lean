/-
Memo entries on natural density (Aquifer dogfooding, 2026-12).
From the proof of Erdős 50 `erdos_50_schoenberg` (dogfood/Erdos50Schoenberg.lean). Apache-2.0.
`Set.HasDensity` is formal-conjectures' definition (FormalConjecturesForMathlib).
-/
import Mathlib
import FormalConjecturesForMathlib.Data.Set.Density

open Filter Topology Finset

namespace AquiferMemo

/-- Natural density in terms of the counts `#{n < N : n ∈ S}`. -/
theorem ncard_inter_Iio (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    (S ∩ Set.Iio N).ncard = #{n ∈ range N | n ∈ S} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- `S.HasDensity α` unfolded: the proportion `(S ∩ [0, N)).ncard / N` tends to `α`. -/
theorem hasDensity_iff_tendsto {S : Set ℕ} {α : ℝ} :
    S.HasDensity α ↔ Tendsto (fun N : ℕ => ((S ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 α) := by
  simp [Set.HasDensity, Set.partialDensity]

/-- **Density of a periodic set.** A set of naturals that is periodic with period `M > 0` has
natural density equal to the proportion of `0, …, M - 1` that it contains. -/
theorem hasDensity_of_periodic {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hS : ∀ n, n ∈ S ↔ n + M ∈ S) :
    S.HasDensity ((S ∩ Set.Iio M).ncard / M) := by
  classical
  rw [hasDensity_iff_tendsto]
  simp only [ncard_inter_Iio]
  set c := #{n ∈ range M | n ∈ S} with hc
  have hadd : ∀ N, #{n ∈ range (M + N) | n ∈ S} = c + #{n ∈ range N | n ∈ S} := by
    intro N
    simp only [hc, card_filter]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [add_comm M x, ← hS x]
  have hqr : ∀ q r, #{n ∈ range (q * M + r) | n ∈ S} = q * c + #{n ∈ range r | n ∈ S} := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * M + r = M + (q * M + r) by ring, hadd, ih]; ring
  have hcM : c ≤ M := by simpa using card_filter_le (range M) (· ∈ S)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ N : ℕ, 0 < N →
      |(#{n ∈ range N | n ∈ S} : ℝ) / N - c / M| ≤ M / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < M ∧ N = q * M + r :=
      ⟨N / M, N % M, Nat.mod_lt _ hM, (Nat.div_add_mod' N M).symm⟩
    rw [hqr]
    set x := #{n ∈ range r | n ∈ S}
    have hxr : x ≤ r := by simpa using card_filter_le (range r) (· ∈ S)
    have h1 : (x : ℝ) ≤ r := by exact_mod_cast hxr
    have h2 : (r : ℝ) < M := by exact_mod_cast hr
    have h3 : (c : ℝ) ≤ M := by exact_mod_cast hcM
    have h4 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have heq : ((q * c + x : ℕ) : ℝ) / ((q * M + r : ℕ) : ℝ) - c / M =
        ((x : ℝ) * M - r * c) / (((q * M + r : ℕ) : ℝ) * M) := by
      rw [div_sub_div _ _ hN'.ne' hM'.ne']
      congr 1
      push_cast
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hN' hM'), div_le_div_iff₀ (mul_pos hN' hM') hN']
    have : |(x : ℝ) * M - r * c| ≤ M * M := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact key N hN

/-- **Density by approximation.** If for every `ε > 0` a set `A` of naturals differs, in the count
up to `N`, by at most `ε N` (for large `N`) from a set that has a natural density, then `A` has a
natural density. Use it to get a density from approximations by periodic (sieved) sets. -/
theorem hasDensity_of_forall_approx {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (B : Set ℕ) (β : ℝ), B.HasDensity β ∧ ∀ᶠ N : ℕ in atTop,
      |((A ∩ Set.Iio N).ncard : ℝ) - (B ∩ Set.Iio N).ncard| ≤ ε * N) :
    ∃ α, A.HasDensity α := by
  simp only [hasDensity_iff_tendsto] at h ⊢
  set a : ℕ → ℝ := fun N => ((A ∩ Set.Iio N).ncard : ℝ) / N with ha
  suffices hc : CauchySeq a from ⟨_, (cauchySeq_tendsto_of_complete hc).choose_spec⟩
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨B, β, hB, hAB⟩ := h (ε / 4) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hB (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hAB
  set N0 := max (max N1 N2) 1
  have close : ∀ n ≥ N0, |a n - β| < ε / 2 := by
    intro n hn
    have hn1 := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hn2 := hN2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hpos : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at hn1
    have hab : |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| ≤ ε / 4 := by
      simp only [ha]
      rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hn2
    calc |a n - β| ≤ |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| +
          |((B ∩ Set.Iio n).ncard : ℝ) / n - β| := abs_sub_le _ _ _
      _ < ε / 2 := by linarith
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := close n hn
  have h2 := close N0 le_rfl
  calc |a n - a N0| ≤ |a n - β| + |β - a N0| := abs_sub_le _ _ _
    _ = |a n - β| + |a N0 - β| := by rw [abs_sub_comm β]
    _ < ε := by linarith

end AquiferMemo
