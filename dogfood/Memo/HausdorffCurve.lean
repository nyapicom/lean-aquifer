/-
Memo entries on 1-dimensional Hausdorff measure of `C¹` curves (Aquifer dogfooding, 2026-12).
From the proof of Erdős 114 `variants.two` (dogfood/Erdos114Two.lean). Apache-2.0.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Connected.HausdorffMeasure
import Mathlib.Topology.Separation.CompletelyRegular

/-! Memo entries on 1-dimensional Hausdorff measure (arc length) of `C¹` curves in `ℂ`. -/

open MeasureTheory Set Filter Topology
open scoped MeasureTheory

namespace AquiferMemo

/-- Given a continuous function `f : ℝ → E` on a closed interval `[u, v]` (`u < v`) and `ε > 0`,
produces a positive uniform partition size `N` such that on every subinterval `[t_k, t_{k+1}]` of
width `(v - u) / N`, `‖f s - f t_k‖ ≤ ε`. Use when approximating a continuous derivative by
piecewise constants on a uniform grid in arc-length or Riemann-sum arguments. -/
lemma exists_uniform_partition_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {u v ε : ℝ}
    (huv : u < v) (hf : ContinuousOn f (Icc u v)) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧
      ∀ k < N, ∀ s ∈ Icc (u + (k : ℝ) * (v - u) / N) (u + ((k + 1 : ℕ) : ℝ) * (v - u) / N),
        ‖f s - f (u + (k : ℝ) * (v - u) / N)‖ ≤ ε := by
  have huc : UniformContinuousOn f (Icc u v) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((v - u) / δ)
  refine ⟨M + 1, Nat.succ_pos M, fun k hk s hs => ?_⟩
  set N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hstep_lt : (v - u) / N < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hM' : (v - u) / δ < (N : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    have := (div_lt_iff₀ hδ).mp hM'
    linarith
  have ht_k_mem : u + (k : ℝ) * (v - u) / N ∈ Icc u v := by
    constructor
    · have : 0 ≤ (k : ℝ) * (v - u) / N := by positivity
      linarith
    · have hk_le : (k : ℝ) ≤ N := by exact_mod_cast hk.le
      have h1 : (k : ℝ) * (v - u) / N ≤ (N : ℝ) * (v - u) / N := by gcongr
      rw [mul_div_cancel_left₀ _ hN_pos.ne'] at h1
      linarith
  have hs_mem : s ∈ Icc u v := by
    constructor
    · exact le_trans ht_k_mem.1 hs.1
    · have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have h1 : ((k + 1 : ℕ) : ℝ) * (v - u) / N ≤ (N : ℝ) * (v - u) / N := by gcongr
      rw [mul_div_cancel_left₀ _ hN_pos.ne'] at h1
      linarith [hs.2]
  have hdist : dist s (u + (k : ℝ) * (v - u) / N) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hsub :
        u + ((k + 1 : ℕ) : ℝ) * (v - u) / N - (u + (k : ℝ) * (v - u) / N) = (v - u) / N := by
      push_cast
      ring
    linarith [hs.2]
  have := hδ_prop s hs_mem (u + (k : ℝ) * (v - u) / N) ht_k_mem hdist
  rw [dist_eq_norm] at this
  exact this.le

/-- Upper bound for the 1-dimensional Hausdorff measure of a `C¹` curve on a closed interval:
`μH[1] (γ '' Icc u v) ≤ ENNReal.ofReal (∫ t in u..v, ‖γ' t‖)` whenever `u ≤ v`, `γ` has
derivative `γ' t` within `[u, v]`, and `γ'` is continuous on `[u, v]`. Use to bound the arc length
of any (not necessarily injective) `C¹` curve from above by the integral of its speed. -/
lemma hausdorffMeasure_one_image_Icc_le_of_hasDerivWithinAt
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    μH[1] (γ '' Icc u v) ≤ ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) := by
  have : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  rcases huv.eq_or_lt with rfl | huv
  · simp [measure_singleton]
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hint_nonneg : 0 ≤ ∫ t in u..v, ‖γ' t‖ :=
    intervalIntegral.integral_nonneg huv.le fun _ _ => norm_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set ε : ℝ := (δ : ℝ) / (2 * (v - u))
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN, hpart⟩ := exists_uniform_partition_norm_sub_le huv hcont' hε
  set t : ℕ → ℝ := fun k => u + (k : ℝ) * (v - u) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : t 0 = u := by simp [t]
  have htN : t N = v := by
    simp only [t]
    rw [mul_div_cancel_left₀ _ hN_pos.ne']
    ring
  have ht_step : ∀ k : ℕ, t (k + 1) - t k = (v - u) / N := by
    intro k
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht_le : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k
    have : 0 ≤ (v - u) / N := by positivity
    linarith [ht_step k]
  have ht_sub : ∀ k < N, Icc (t k) (t (k + 1)) ⊆ Icc u v := by
    intro k hk s hs
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (k : ℝ) * (v - u) / N := by positivity
      linarith [hs.1]
    · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have h1 : ((k + 1 : ℕ) : ℝ) * (v - u) / N ≤ (N : ℝ) * (v - u) / N := by gcongr
      rw [mul_div_cancel_left₀ _ hN_pos.ne'] at h1
      linarith [hs.2]
  have hcover : Icc u v ⊆ ⋃ k ∈ Finset.range N, Icc (t k) (t (k + 1)) := by
    intro x hx
    rw [mem_iUnion₂]
    rcases hx.2.eq_or_lt with rfl | hxv
    · have hN1 : N - 1 + 1 = N := by omega
      refine ⟨N - 1, Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one), ?_, ?_⟩
      · have h1 : t (N - 1) ≤ t (N - 1 + 1) := ht_le (N - 1)
        rwa [hN1, htN] at h1
      · rw [hN1, htN]
    · set y : ℝ := (x - u) * N / (v - u)
      have hy0 : 0 ≤ y := by
        have : 0 ≤ x - u := sub_nonneg.mpr hx.1
        positivity
      have hyN : y < N := by
        simp only [y]
        rw [div_lt_iff₀ huv_pos]
        nlinarith
      set k : ℕ := Nat.floor y
      have hk_lt : k < N := (Nat.floor_lt hy0).mpr hyN
      have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy0
      have hlt_k1 : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
      · simp only [t]
        have h1 : (k : ℝ) * (v - u) ≤ (x - u) * N := by
          have := (le_div_iff₀ huv_pos).mp hk_le
          linarith
        have h2 : (k : ℝ) * (v - u) / N ≤ x - u := (div_le_iff₀ hN_pos).mpr h1
        linarith
      · simp only [t, Nat.cast_add, Nat.cast_one]
        have h1 : (x - u) * N ≤ ((k : ℝ) + 1) * (v - u) := by
          have := (div_lt_iff₀ huv_pos).mp hlt_k1
          linarith
        have h2 : x - u ≤ ((k : ℝ) + 1) * (v - u) / N := (le_div_iff₀ hN_pos).mpr h1
        linarith
  have hmeas_piece : ∀ k ∈ Finset.range N,
      μH[1] (γ '' Icc (t k) (t (k + 1))) ≤
        ENNReal.ofReal ((‖γ' (t k)‖ + ε) * (t (k + 1) - t k)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    set K : NNReal := ⟨‖γ' (t k)‖ + ε, by positivity⟩
    have hlip : LipschitzOnWith K γ (Icc (t k) (t (k + 1))) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
        (fun s hs => (hderiv s (ht_sub k hkN hs)).mono (ht_sub k hkN)) (fun s hs => ?_)
      change ‖γ' s‖ ≤ ‖γ' (t k)‖ + ε
      have hdiff := hpart k hkN s hs
      have htri : ‖γ' s‖ ≤ ‖γ' s - γ' (t k)‖ + ‖γ' (t k)‖ := by
        simpa [sub_add_cancel] using norm_add_le (γ' s - γ' (t k)) (γ' (t k))
      linarith
    have h1 := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
    rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at h1
    have hK_eq : (K : ENNReal) = ENNReal.ofReal (‖γ' (t k)‖ + ε) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      rfl
    rw [hK_eq, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  have hmeas_le : μH[1] (γ '' Icc u v) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * (t (k + 1) - t k)) := by
    have himg : γ '' Icc u v ⊆ ⋃ k ∈ Finset.range N, γ '' Icc (t k) (t (k + 1)) := by
      calc γ '' Icc u v
          ⊆ γ '' (⋃ k ∈ Finset.range N, Icc (t k) (t (k + 1))) := image_mono hcover
        _ = ⋃ k ∈ Finset.range N, γ '' Icc (t k) (t (k + 1)) := by simp [image_iUnion]
    calc μH[1] (γ '' Icc u v)
        ≤ μH[1] (⋃ k ∈ Finset.range N, γ '' Icc (t k) (t (k + 1))) := measure_mono himg
      _ ≤ ∑ k ∈ Finset.range N, μH[1] (γ '' Icc (t k) (t (k + 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((‖γ' (t k)‖ + ε) * (t (k + 1) - t k)) :=
          Finset.sum_le_sum hmeas_piece
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * (t (k + 1) - t k)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (ht_le k)
          positivity
  have hint_piece : ∀ k < N, IntervalIntegrable (fun s => ‖γ' s‖) volume (t k) (t (k + 1)) := by
    intro k hk
    refine (hcont'.norm.mono ?_).intervalIntegrable
    rw [uIcc_of_le (ht_le k)]
    exact ht_sub k hk
  have hsum_le :
      ∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * (t (k + 1) - t k) ≤
        (∫ s in u..v, ‖γ' s‖) + 2 * ε * (v - u) := by
    have hpiece : ∀ k ∈ Finset.range N,
        (‖γ' (t k)‖ + ε) * (t (k + 1) - t k) ≤
          (∫ s in t k..t (k + 1), ‖γ' s‖) + 2 * ε * (t (k + 1) - t k) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hlow : (‖γ' (t k)‖ - ε) * (t (k + 1) - t k) ≤ ∫ s in t k..t (k + 1), ‖γ' s‖ := by
        have hconst : ∫ _ in t k..t (k + 1), (‖γ' (t k)‖ - ε) =
            (‖γ' (t k)‖ - ε) * (t (k + 1) - t k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (ht_le k) intervalIntegrable_const
          (hint_piece k hkN) fun s hs => ?_
        have hdiff := hpart k hkN s hs
        have htri : ‖γ' (t k)‖ ≤ ‖γ' s‖ + ‖γ' s - γ' (t k)‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (γ' s) (γ' s - γ' (t k))
        linarith
      linarith
    calc ∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * (t (k + 1) - t k)
        ≤ ∑ k ∈ Finset.range N,
            ((∫ s in t k..t (k + 1), ‖γ' s‖) + 2 * ε * (t (k + 1) - t k)) :=
          Finset.sum_le_sum hpiece
      _ = (∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), ‖γ' s‖) +
            ∑ k ∈ Finset.range N, 2 * ε * ((v - u) / N) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ht_step k]
      _ = (∫ s in u..v, ‖γ' s‖) + 2 * ε * (v - u) := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint_piece, ht0, htN]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (N : ℝ) * (2 * ε * ((v - u) / N)) = 2 * ε * (v - u) := by
            field_simp [hN_pos.ne']
          rw [this]
  calc μH[1] (γ '' Icc u v)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, (‖γ' (t k)‖ + ε) * (t (k + 1) - t k)) := hmeas_le
    _ ≤ ENNReal.ofReal ((∫ s in u..v, ‖γ' s‖) + 2 * ε * (v - u)) :=
        ENNReal.ofReal_le_ofReal hsum_le
    _ = ENNReal.ofReal (∫ s in u..v, ‖γ' s‖) + ENNReal.ofReal (2 * ε * (v - u)) :=
        ENNReal.ofReal_add hint_nonneg (by positivity)
    _ = ENNReal.ofReal (∫ s in u..v, ‖γ' s‖) + δ := by
        have hε_eq : 2 * ε * (v - u) = (δ : ℝ) := by
          simp only [ε]
          field_simp [huv_pos.ne']
        rw [hε_eq, ENNReal.ofReal_coe_nnreal]

/-- Lower bound for the 1-dimensional Hausdorff measure of an injective `C¹` curve on a closed
interval: `ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) ≤ μH[1] (γ '' Icc u v)` whenever `u ≤ v`, `γ` is
injective on `[u, v]`, `γ` has derivative `γ' t` within `[u, v]`, and `γ'` is continuous on
`[u, v]`. Use together with `hausdorffMeasure_one_image_Icc_le_of_hasDerivWithinAt` to compute exact
arc length via `IsPreconnected.edist_le_hausdorffMeasure` on disjoint sub-arcs. -/
lemma ofReal_integral_le_hausdorffMeasure_one_image_Icc_of_injOn
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hinj : Set.InjOn γ (Icc u v))
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) ≤ μH[1] (γ '' Icc u v) := by
  have : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have huv_pos : 0 < v - u := sub_pos.mpr huv
  have hcont : ContinuousOn γ (Icc u v) := fun s hs => (hderiv s hs).continuousWithinAt
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set ε : ℝ := (δ : ℝ) / (2 * (v - u))
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN, hpart⟩ := exists_uniform_partition_norm_sub_le huv hcont' hε
  set t : ℕ → ℝ := fun k => u + (k : ℝ) * (v - u) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : t 0 = u := by simp [t]
  have htN : t N = v := by
    simp only [t]
    rw [mul_div_cancel_left₀ _ hN_pos.ne']
    ring
  have ht_step : ∀ k : ℕ, t (k + 1) - t k = (v - u) / N := by
    intro k
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht_lt : ∀ k : ℕ, t k < t (k + 1) := by
    intro k
    have : 0 < (v - u) / N := by positivity
    linarith [ht_step k]
  have ht_le : ∀ k : ℕ, t k ≤ t (k + 1) := fun k => (ht_lt k).le
  have ht_mono : Monotone t := by
    intro i j hij
    simp only [t]
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    gcongr
  have ht_sub : ∀ k < N, Icc (t k) (t (k + 1)) ⊆ Icc u v := by
    intro k hk s hs
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (k : ℝ) * (v - u) / N := by positivity
      linarith [hs.1]
    · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have h1 : ((k + 1 : ℕ) : ℝ) * (v - u) / N ≤ (N : ℝ) * (v - u) / N := by gcongr
      rw [mul_div_cancel_left₀ _ hN_pos.ne'] at h1
      linarith [hs.2]
  have hint_piece : ∀ k < N, IntervalIntegrable (fun s => ‖γ' s‖) volume (t k) (t (k + 1)) := by
    intro k hk
    refine (hcont'.norm.mono ?_).intervalIntegrable
    rw [uIcc_of_le (ht_le k)]
    exact ht_sub k hk
  have hchord_bound :
      ∫ s in u..v, ‖γ' s‖ ≤
        (∑ k ∈ Finset.range N, ‖γ (t (k + 1)) - γ (t k)‖) + 2 * ε * (v - u) := by
    have hpiece : ∀ k ∈ Finset.range N,
        ∫ s in t k..t (k + 1), ‖γ' s‖ ≤
          ‖γ (t (k + 1)) - γ (t k)‖ + 2 * ε * (t (k + 1) - t k) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hup : ∫ s in t k..t (k + 1), ‖γ' s‖ ≤ (‖γ' (t k)‖ + ε) * (t (k + 1) - t k) := by
        have hconst : ∫ _ in t k..t (k + 1), (‖γ' (t k)‖ + ε) =
            (‖γ' (t k)‖ + ε) * (t (k + 1) - t k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (ht_le k) (hint_piece k hkN)
          intervalIntegrable_const fun s hs => ?_
        have hdiff := hpart k hkN s hs
        have htri : ‖γ' s‖ ≤ ‖γ' s - γ' (t k)‖ + ‖γ' (t k)‖ := by
          simpa [sub_add_cancel] using norm_add_le (γ' s - γ' (t k)) (γ' (t k))
        linarith
      let g : ℝ → ℂ := fun s => γ s - (s - t k) • γ' (t k)
      have hg_deriv : ∀ s ∈ Icc (t k) (t (k + 1)),
          HasDerivWithinAt g (γ' s - γ' (t k)) (Icc (t k) (t (k + 1))) s := by
        intro s hs
        have h1 : HasDerivWithinAt γ (γ' s) (Icc (t k) (t (k + 1))) s :=
          (hderiv s (ht_sub k hkN hs)).mono (ht_sub k hkN)
        have h2 : HasDerivWithinAt (fun s : ℝ => (s - t k) • γ' (t k)) (γ' (t k))
            (Icc (t k) (t (k + 1))) s := by
          simpa using ((hasDerivWithinAt_id s (Icc (t k) (t (k + 1)))).sub_const (t k)).smul_const
            (γ' (t k))
        exact h1.sub h2
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv (hpart k hkN) (convex_Icc _ _)
        (left_mem_Icc.mpr (ht_le k)) (right_mem_Icc.mpr (ht_le k))
      have hg_sub : g (t (k + 1)) - g (t k) =
          (γ (t (k + 1)) - γ (t k)) - (t (k + 1) - t k) • γ' (t k) := by
        simp only [g, sub_self, zero_smul, sub_zero]
        abel
      rw [hg_sub, Real.norm_of_nonneg (sub_nonneg.mpr (ht_le k))] at hmvt
      have hsmul_norm : ‖(t (k + 1) - t k) • γ' (t k)‖ = (t (k + 1) - t k) * ‖γ' (t k)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht_le k))]
      have htri : ‖(t (k + 1) - t k) • γ' (t k)‖ - ‖γ (t (k + 1)) - γ (t k)‖ ≤
          ‖(γ (t (k + 1)) - γ (t k)) - (t (k + 1) - t k) • γ' (t k)‖ := by
        rw [norm_sub_rev (γ (t (k + 1)) - γ (t k))]
        exact norm_sub_norm_le ((t (k + 1) - t k) • γ' (t k)) (γ (t (k + 1)) - γ (t k))
      linarith
    calc ∫ s in u..v, ‖γ' s‖
        = ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), ‖γ' s‖ := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint_piece, ht0, htN]
      _ ≤ ∑ k ∈ Finset.range N, (‖γ (t (k + 1)) - γ (t k)‖ + 2 * ε * (t (k + 1) - t k)) :=
          Finset.sum_le_sum hpiece
      _ = (∑ k ∈ Finset.range N, ‖γ (t (k + 1)) - γ (t k)‖) +
            ∑ k ∈ Finset.range N, 2 * ε * ((v - u) / N) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ht_step k]
      _ = (∑ k ∈ Finset.range N, ‖γ (t (k + 1)) - γ (t k)‖) + 2 * ε * (v - u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (N : ℝ) * (2 * ε * ((v - u) / N)) = 2 * ε * (v - u) := by
            field_simp [hN_pos.ne']
          rw [this]
  let A : ℕ → Set ℂ := fun k => γ '' Ioc (t k) (t (k + 1))
  have hA_eq : ∀ k < N, A k = (γ '' Icc (t k) (t (k + 1))) \ {γ (t k)} := by
    intro k hk
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, Ioc_subset_Icc_self hs, rfl⟩, ?_⟩
      intro hz
      have hseq : s = t k := hinj (ht_sub k hk (Ioc_subset_Icc_self hs))
        (ht_sub k hk (left_mem_Icc.mpr (ht_le k))) hz
      exact hs.1.ne' hseq
    · rintro ⟨⟨s, hs, rfl⟩, hne⟩
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, rfl⟩
      intro heq
      exact hne (congrArg γ heq.symm)
  have hA_meas : ∀ k ∈ Finset.range N, MeasurableSet (A k) := by
    intro k hk
    rw [hA_eq k (Finset.mem_range.mp hk)]
    have hcomp : IsCompact (γ '' Icc (t k) (t (k + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (ht_sub k (Finset.mem_range.mp hk)))
    exact hcomp.isClosed.measurableSet.diff (MeasurableSet.singleton _)
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.range N)) A := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨r, hr, heq⟩
    have hsr : s = r := hinj (ht_sub i hi (Ioc_subset_Icc_self hs))
      (ht_sub j hj (Ioc_subset_Icc_self hr)) heq.symm
    subst hsr
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : t (i + 1) ≤ t j := ht_mono (Nat.succ_le_of_lt hlt)
      linarith [hs.2, hr.1]
    · have : t (j + 1) ≤ t i := ht_mono (Nat.succ_le_of_lt hgt)
      linarith [hr.2, hs.1]
  have hpiece_edist : ∀ k ∈ Finset.range N,
      ENNReal.ofReal ‖γ (t (k + 1)) - γ (t k)‖ ≤ μH[1] (A k) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    rw [hA_eq k hkN, measure_sdiff_null (measure_singleton _)]
    have hpre : IsPreconnected (γ '' Icc (t k) (t (k + 1))) :=
      isPreconnected_Icc.image γ (hcont.mono (ht_sub k hkN))
    have hle := hpre.edist_le_hausdorffMeasure
      ⟨t (k + 1), right_mem_Icc.mpr (ht_le k), rfl⟩
      ⟨t k, left_mem_Icc.mpr (ht_le k), rfl⟩
    rwa [edist_dist, dist_eq_norm] at hle
  have hsum_meas :
      ∑ k ∈ Finset.range N, ENNReal.ofReal ‖γ (t (k + 1)) - γ (t k)‖ ≤ μH[1] (γ '' Icc u v) := by
    calc ∑ k ∈ Finset.range N, ENNReal.ofReal ‖γ (t (k + 1)) - γ (t k)‖
        ≤ ∑ k ∈ Finset.range N, μH[1] (A k) := Finset.sum_le_sum hpiece_edist
      _ = μH[1] (⋃ k ∈ Finset.range N, A k) :=
          (measure_biUnion_finset hA_disj hA_meas).symm
      _ ≤ μH[1] (γ '' Icc u v) := by
          refine measure_mono ?_
          refine iUnion₂_subset fun k hk => ?_
          exact image_mono (Ioc_subset_Icc_self.trans (ht_sub k (Finset.mem_range.mp hk)))
  calc ENNReal.ofReal (∫ s in u..v, ‖γ' s‖)
      ≤ ENNReal.ofReal ((∑ k ∈ Finset.range N, ‖γ (t (k + 1)) - γ (t k)‖) + 2 * ε * (v - u)) :=
        ENNReal.ofReal_le_ofReal hchord_bound
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, ‖γ (t (k + 1)) - γ (t k)‖) +
          ENNReal.ofReal (2 * ε * (v - u)) :=
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = (∑ k ∈ Finset.range N, ENNReal.ofReal ‖γ (t (k + 1)) - γ (t k)‖) + δ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        have hε_eq : 2 * ε * (v - u) = (δ : ℝ) := by
          simp only [ε]
          field_simp [huv_pos.ne']
        rw [hε_eq, ENNReal.ofReal_coe_nnreal]
    _ ≤ μH[1] (γ '' Icc u v) + δ := by gcongr

/-- Exact 1-dimensional Hausdorff measure (arc-length formula) for an injective `C¹` curve on a
closed interval: `μH[1] (γ '' Icc u v) = ENNReal.ofReal (∫ t in u..v, ‖γ' t‖)` when `u ≤ v`, `γ`
is injective on `[u, v]`, `γ` has derivative `γ' t` within `[u, v]`, and `γ'` is continuous on
`[u, v]`. Use whenever computing the exact 1D Hausdorff measure of a compact injective `C¹` arc
in `ℂ`. -/
lemma hausdorffMeasure_one_image_Icc_eq_of_injOn
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hinj : Set.InjOn γ (Icc u v))
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    μH[1] (γ '' Icc u v) = ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) :=
  le_antisymm
    (hausdorffMeasure_one_image_Icc_le_of_hasDerivWithinAt huv hderiv hcont')
    (ofReal_integral_le_hausdorffMeasure_one_image_Icc_of_injOn huv hinj hderiv hcont')

/-- Exact 1-dimensional Hausdorff measure (arc-length formula) for an injective `C¹` curve on an
open interval `(a, b)`: `μH[1] (γ '' Ioo a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖)` when `a < b`,
`γ` is injective and `C¹` on `(a, b)`, and `‖γ' ·‖` is interval-integrable on `a..b`. Use when
the parameterization has integrable speed singularities at the endpoints `a` or `b` (such as branch
cuts or vertical tangents) so closed-interval `C¹` hypotheses fail at the endpoints. -/
lemma hausdorffMeasure_one_image_Ioo_eq_of_injOn
    {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hinj : Set.InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b))
    (hint : IntervalIntegrable (fun t => ‖γ' t‖) volume a b) :
    μH[1] (γ '' Ioo a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  let δ : ℕ → ℝ := fun n => (b - a) / (2 * ((n : ℝ) + 2))
  let u : ℕ → ℝ := fun n => a + δ n
  let v : ℕ → ℝ := fun n => b - δ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by positivity
  have hδ_lt : ∀ n : ℕ, δ n < (b - a) / 2 := by
    intro n
    simp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have huv_lt : ∀ n : ℕ, u n < v n := fun n => by linarith [hδ_lt n]
  have hsub : ∀ n : ℕ, Icc (u n) (v n) ⊆ Ioo a b := by
    intro n x hx
    exact ⟨by linarith [hδ_pos n, hx.1], by linarith [hδ_pos n, hx.2]⟩
  have hδ_anti : Antitone δ := by
    intro m n hmn
    simp only [δ]
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact div_le_div_of_nonneg_left hab_pos.le (by positivity) (by linarith)
  have hIcc_mono : Monotone (fun n => Icc (u n) (v n)) := by
    intro m n hmn x hx
    exact ⟨by linarith [hδ_anti hmn, hx.1], by linarith [hδ_anti hmn, hx.2]⟩
  have hIoo_eq : (⋃ n : ℕ, Icc (u n) (v n)) = Ioo a b := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hx⟩
      exact hsub n hx
    · intro hx
      set m : ℝ := min (x - a) (b - x)
      have hm_pos : 0 < m := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * m))
      refine ⟨n, ?_, ?_⟩
      · have hδ_le : δ n < m := by
          simp only [δ]
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * m)).mp hn
          nlinarith
        linarith [min_le_left (x - a) (b - x)]
      · have hδ_le : δ n < m := by
          simp only [δ]
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * m)).mp hn
          nlinarith
        linarith [min_le_right (x - a) (b - x)]
  have hImg_mono : Monotone (fun n => γ '' Icc (u n) (v n)) :=
    fun _ _ hmn => image_mono (hIcc_mono hmn)
  have hImg_eq : (⋃ n : ℕ, γ '' Icc (u n) (v n)) = γ '' Ioo a b := by
    rw [← image_iUnion, hIoo_eq]
  have htend_meas :
      Tendsto (fun n => μH[1] (γ '' Icc (u n) (v n))) atTop (nhds (μH[1] (γ '' Ioo a b))) := by
    simpa [Function.comp_def, hImg_eq] using
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := (μH[1] : Measure ℂ)) hImg_mono
  have hmeas_eq : ∀ n : ℕ,
      μH[1] (γ '' Icc (u n) (v n)) = ENNReal.ofReal (∫ t in u n..v n, ‖γ' t‖) := by
    intro n
    exact hausdorffMeasure_one_image_Icc_eq_of_injOn (huv_lt n).le
      (hinj.mono (hsub n))
      (fun t ht => (hderiv t (hsub n ht)).hasDerivWithinAt)
      (hcont'.mono (hsub n))
  have htend_δ : Tendsto δ atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ] using tendsto_const_nhds.div_atTop h1
  have htend_u : Tendsto u atTop (nhdsWithin a (Icc a b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n => ⟨by linarith [hδ_pos n], by linarith [huv_lt n, hδ_pos n]⟩)
    simpa [u] using tendsto_const_nhds.add htend_δ
  have htend_v : Tendsto v atTop (nhdsWithin b (Icc a b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n => ⟨by linarith [huv_lt n, hδ_pos n], by linarith [hδ_pos n]⟩)
    simpa [v] using tendsto_const_nhds.sub htend_δ
  let F : ℝ → ℝ := fun x => ∫ t in a..x, ‖γ' t‖
  have hF_cont : ContinuousOn F (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hab.le] at this
  have hF_sub : ∀ n : ℕ, ∫ t in u n..v n, ‖γ' t‖ = F (v n) - F (u n) := by
    intro n
    have hau : IntervalIntegrable (fun t => ‖γ' t‖) volume a (u n) :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hab.le]; exact ⟨by linarith [hδ_pos n], by linarith [huv_lt n, hδ_pos n]⟩))
    have huv_int : IntervalIntegrable (fun t => ‖γ' t‖) volume (u n) (v n) :=
      hint.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hab.le]; exact ⟨by linarith [hδ_pos n], by linarith [huv_lt n, hδ_pos n]⟩)
        (by rw [uIcc_of_le hab.le]; exact ⟨by linarith [huv_lt n, hδ_pos n], by linarith [hδ_pos n]⟩))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hau huv_int
    simp only [F]
    linarith
  have htend_int :
      Tendsto (fun n => ∫ t in u n..v n, ‖γ' t‖) atTop (nhds (∫ t in a..b, ‖γ' t‖)) := by
    simp_rw [hF_sub]
    have h1 : Tendsto (fun n => F (v n)) atTop (nhds (F b)) :=
      (hF_cont.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp htend_v
    have h2 : Tendsto (fun n => F (u n)) atTop (nhds (F a)) :=
      (hF_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp htend_u
    have hFa : F a = 0 := intervalIntegral.integral_same
    simpa [F, hFa] using h1.sub h2
  have htend_rhs :
      Tendsto (fun n => ENNReal.ofReal (∫ t in u n..v n, ‖γ' t‖)) atTop
        (nhds (ENNReal.ofReal (∫ t in a..b, ‖γ' t‖))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend_int
  simp_rw [hmeas_eq] at htend_meas
  exact tendsto_nhds_unique htend_meas htend_rhs

end AquiferMemo
