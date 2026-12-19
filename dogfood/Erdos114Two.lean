import FormalConjectures.ErdosProblems.«114»

/-!
Erdős 114 `variants.two`: Eremenko–Hayman [ErHa99] proved that for any monic quadratic
polynomial `p : ℂ[X]`, `lemniscateLength p ≤ lemniscateLength (X ^ 2 - 1)`.

Proof sketch:
1. (Section 1 — 1D Hausdorff measure of injective `C¹` curves):
   For any `C¹` curve `γ : ℝ → ℂ` on `[u, v]`, `μH[1] (γ '' Icc u v) ≤ ofReal (∫ t in u..v, ‖γ' t‖)`
   by partitioning `[u, v]` into `N` equal subintervals, applying `LipschitzOnWith.hausdorffMeasure_image_le`
   via the mean value theorem, and letting `N → ∞`. When `γ` is injective on `[u, v]`, the reverse
   inequality follows from `IsPreconnected.edist_le_hausdorffMeasure` on disjoint measurable arcs
   `γ '' Ioc t_k t_{k+1}` plus the mean value estimate. Taking an exhaustion of `Ioo a b` yields
   `μH[1] (γ '' Ioo a b) = ofReal (∫ t in a..b, ‖γ' t‖)`.
2. (Section 2 — Normalization and integral formula for `lemniscateLength (X ^ 2 - a)`):
   Completing the square and rotating reduces any monic quadratic `p` to `X ^ 2 - C (a : ℂ)` with
   `0 ≤ a` via an isometry of `ℂ`. For every `a ≥ 0` and `θ ∈ (-π, π)`, `a + exp (i θ) ∈ slitPlane`,
   so the two smooth injective branches `γ±(θ) = ±(a + exp (i θ)) ^ (1/2)` parameterize the parts of
   `lemniscate (X ^ 2 - a)` with `Re z > 0` and `Re z < 0`, while the `Re z = 0` part has at most
   2 points (`μH[1] = 0`). Since `‖γ±'(θ)‖ = 1/2 * ‖a + exp (i θ)‖ ^ (-1/2)`, Section 1 gives
   `lemniscateLength (X ^ 2 - a) = ofReal (lemniscateIntegral a)`.
3. (Section 3 — Integral inequality `lemniscateIntegral a ≤ lemniscateIntegral 1`):
   - Inversion: for `a > 0`, `lemniscateIntegral a = a ^ (-1/2) * lemniscateIntegral a⁻¹`, reducing
     `a > 1` to `a < 1`.
   - Monotonicity on `[0, 1)`: expanding `(1 + r exp (i θ)) ^ (-1/4) = ∑ c_k r^k exp (i k θ)`
     (`Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`) and integrating the squared modulus termwise
     gives `lemniscateIntegral r = lim_{N→∞} 2π ∑_{k<N} c_k^2 r^{2k}`, which is monotone in `r ∈ [0, 1)`.
   - Continuity at `r = 1⁻`: for `r ∈ [1/2, 1]`, `‖r + exp (i θ)‖ ^ (-1/2) ≤ C (π - |θ|) ^ (-1/2)`,
     which is integrable on `(-π, π)`, so dominated convergence yields `lemniscateIntegral r_n → lemniscateIntegral 1`.
-/

open MeasureTheory Polynomial Set Filter Topology
open scoped MeasureTheory

namespace Erdos114Two

/- ### Section 1: 1D Hausdorff measure of `C¹` curves -/

/-- Uniform partition of `[u, v]` (`u < v`) on which a continuous function varies by at most `ε`
from the left endpoint of each subinterval. -/
private lemma exists_uniform_partition_norm_sub_le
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

/-- Upper bound for the 1-dimensional Hausdorff measure of the image of a closed interval under a
`C¹` curve `γ : ℝ → ℂ`. -/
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

/-- Lower bound for the 1-dimensional Hausdorff measure of the image of a closed interval under an
injective `C¹` curve `γ : ℝ → ℂ`. -/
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

/-- Exact 1-dimensional Hausdorff measure of an injective `C¹` curve on a closed interval `[u, v]`. -/
lemma hausdorffMeasure_one_image_Icc_eq_of_injOn
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hinj : Set.InjOn γ (Icc u v))
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    μH[1] (γ '' Icc u v) = ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) :=
  le_antisymm
    (hausdorffMeasure_one_image_Icc_le_of_hasDerivWithinAt huv hderiv hcont')
    (ofReal_integral_le_hausdorffMeasure_one_image_Icc_of_injOn huv hinj hderiv hcont')

/-- Exact 1-dimensional Hausdorff measure of an injective `C¹` curve on an open interval `(a, b)`
whose speed is integrable on `a..b`. -/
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

/- ### Section 2: Normalization and integral formula for `lemniscateLength (X ^ 2 - a)` -/

/-- The arc-length integral of the quadratic lemniscate `{z : ℂ | ‖z ^ 2 - a‖ = 1}`. -/
noncomputable def lemniscateIntegral (a : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖(a : ℂ) + Complex.exp (θ * Complex.I)‖ ^ (-(1 / 2 : ℝ))

/-- Every monic quadratic polynomial has the same lemniscate length as `X ^ 2 - C (a : ℂ)` for
some real `a ≥ 0`, via translation and rotation (isometries of `ℂ`). -/
lemma lemniscateLength_monic_deg_two_eq
    (p : ℂ[X]) (hp : p.Monic) (hdeg : p.natDegree = 2) :
    ∃ a : ℝ, 0 ≤ a ∧
      Erdos114.lemniscateLength p = Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) := by
  let b : ℂ := p.coeff 1
  let c : ℂ := p.coeff 0
  have hp_eval : ∀ z : ℂ, p.eval z = z ^ 2 + b * z + c := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hdeg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h2 : p.coeff 2 = 1 := by
      rw [← hdeg]
      exact hp.leadingCoeff
    simp only [h2, pow_zero, mul_one, pow_one, one_mul, b, c]
    ring
  let w₀ : ℂ := -(b / 2)
  let d : ℂ := b ^ 2 / 4 - c
  let a : ℝ := ‖d‖
  have hu_exists : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 * (a : ℂ) = d := by
    by_cases hd : d = 0
    · refine ⟨1, norm_one, ?_⟩
      simp [a, hd]
    · refine ⟨Complex.exp (((Complex.arg d / 2 : ℝ) : ℂ) * Complex.I),
        Complex.norm_exp_ofReal_mul_I _, ?_⟩
      rw [sq, ← Complex.exp_add]
      have hsum : ((Complex.arg d / 2 : ℝ) : ℂ) * Complex.I +
          ((Complex.arg d / 2 : ℝ) : ℂ) * Complex.I = (Complex.arg d : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hsum, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I d
  obtain ⟨u, hu_norm, hu_sq⟩ := hu_exists
  have hu_ne : u ≠ 0 := by
    intro h
    simp [h] at hu_norm
  let e : ℂ → ℂ := fun z => u * z + w₀
  have he_eval : ∀ z : ℂ, p.eval (e z) = u ^ 2 * (z ^ 2 - (a : ℂ)) := by
    intro z
    simp only [e, hp_eval, w₀]
    have hd_def : d = b ^ 2 / 4 - c := rfl
    linear_combination hu_sq + hd_def
  have he_iso : Isometry e := by
    rw [isometry_iff_dist_eq]
    intro z₁ z₂
    simp only [e, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu_norm, one_mul]
  have he_img : e '' Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) = Erdos114.lemniscate p := by
    ext w
    simp only [mem_image, Erdos114.lemniscate, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_C]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [he_eval, norm_mul, norm_pow, hu_norm, one_pow, one_mul, hz]
    · intro hw
      let z : ℂ := u⁻¹ * (w - w₀)
      have hz_eq : e z = w := by
        simp only [e, z]
        rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul, sub_add_cancel]
      refine ⟨z, ?_, hz_eq⟩
      have hev := he_eval z
      rw [hz_eq] at hev
      rw [hev, norm_mul, norm_pow, hu_norm, one_pow, one_mul] at hw
      exact hw
  refine ⟨a, norm_nonneg d, ?_⟩
  simp only [Erdos114.lemniscateLength, ← he_img]
  exact he_iso.hausdorffMeasure_image (Or.inl zero_le_one) _

/-- For `a ≥ 0` and `θ ∈ (-π, π)`, `a + exp (i θ)` lies in `Complex.slitPlane`. -/
lemma mem_slitPlane_of_nonneg_add_exp_I {a θ : ℝ} (ha : 0 ≤ a)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (a : ℂ) + Complex.exp (θ * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : ((a : ℂ) + Complex.exp (θ * Complex.I)).re = a + Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((a : ℂ) + Complex.exp (θ * Complex.I)).im = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · right
    have hsin : 0 < Real.sin (-θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1])
    rw [Real.sin_neg] at hsin
    linarith
  · left
    simp only [Real.cos_zero]
    linarith
  · right
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hθ.2)

/-- The principal square-root parameterization of the right half of `{z | ‖z ^ 2 - a‖ = 1}`. -/
noncomputable def lemniscateBranch (a : ℝ) (θ : ℝ) : ℂ :=
  ((a : ℂ) + Complex.exp (θ * Complex.I)) ^ (1 / 2 : ℂ)

/-- The map `θ ↦ exp (i θ)` is injective on `(-π, π)`. -/
private lemma exp_ofReal_mul_I_injOn :
    Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Ioo (-Real.pi) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congr_arg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hθ₁.2, hθ₂.1]
  have hn_gt : (-1 : ℝ) < n := by nlinarith [hθ₁.1, hθ₂.2]
  have hn1 : n < 1 := by exact_mod_cast hn_lt
  have hn2 : -1 < n := by exact_mod_cast hn_gt
  have hn0 : n = 0 := by omega
  subst hn0
  simpa using him

/-- Squaring `lemniscateBranch a θ` recovers `a + exp (i θ)` for `a ≥ 0` and `θ ∈ (-π, π)`. -/
private lemma lemniscateBranch_sq {a θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (lemniscateBranch a θ) ^ 2 = (a : ℂ) + Complex.exp (θ * Complex.I) := by
  have hw_slit := mem_slitPlane_of_nonneg_add_exp_I ha hθ
  have hw_ne : (a : ℂ) + Complex.exp (θ * Complex.I) ≠ 0 :=
    (Complex.mem_slitPlane_iff_arg.mp hw_slit).2
  simp only [lemniscateBranch, sq, Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_add]
  have hsum : Complex.log ((a : ℂ) + Complex.exp (θ * Complex.I)) * (1 / 2 : ℂ) +
      Complex.log ((a : ℂ) + Complex.exp (θ * Complex.I)) * (1 / 2 : ℂ) =
      Complex.log ((a : ℂ) + Complex.exp (θ * Complex.I)) := by ring
  rw [hsum, Complex.exp_log hw_ne]

/-- The real part of `lemniscateBranch a θ` is strictly positive for `a ≥ 0` and `θ ∈ (-π, π)`. -/
private lemma lemniscateBranch_re_pos {a θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    0 < (lemniscateBranch a θ).re := by
  set w : ℂ := (a : ℂ) + Complex.exp (θ * Complex.I)
  have hw_slit : w ∈ Complex.slitPlane := mem_slitPlane_of_nonneg_add_exp_I ha hθ
  obtain ⟨hw_arg, hw_ne⟩ := Complex.mem_slitPlane_iff_arg.mp hw_slit
  have harg_mem := Complex.arg_mem_Ioc w
  have harg_lt : w.arg < Real.pi := lt_of_le_of_ne harg_mem.2 hw_arg
  have harg_gt : -Real.pi < w.arg := harg_mem.1
  rw [lemniscateBranch, Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.log_im]
    ring
  rw [him]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- Decomposition of `{z | ‖z ^ 2 - a‖ = 1}` outside the at most two points where `z ^ 2 - a = -1`
into the right-half branch (`Re z > 0`) and its negation on the left half (`Re z < 0`). -/
lemma lemniscate_real_decomp {a : ℝ} (ha : 0 ≤ a) :
    (Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) \ {z : ℂ | z ^ 2 - (a : ℂ) = -1}) ∩
        {z : ℂ | 0 < z.re} =
      lemniscateBranch a '' Ioo (-Real.pi) Real.pi ∧
    (Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) \ {z : ℂ | z ^ 2 - (a : ℂ) = -1}) ∩
        {z : ℂ | z.re < 0} =
      (fun θ => -lemniscateBranch a θ) '' Ioo (-Real.pi) Real.pi ∧
    (Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) \ {z : ℂ | z ^ 2 - (a : ℂ) = -1}) ∩
        {z : ℂ | z.re = 0} = ∅ ∧
    ({z : ℂ | z ^ 2 - (a : ℂ) = -1}).Finite := by
  let L : Set ℂ := Erdos114.lemniscate (X ^ 2 - C (a : ℂ))
  let E : Set ℂ := {z : ℂ | z ^ 2 - (a : ℂ) = -1}
  have hexp_ne : ∀ θ ∈ Ioo (-Real.pi) Real.pi, Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := by
    intro θ hθ heq
    rw [← Complex.exp_pi_mul_I] at heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him := congr_arg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn_lt : (n : ℝ) < 0 := by nlinarith [hθ.2]
    have hn_gt : (-1 : ℝ) < n := by nlinarith [hθ.1]
    have hn1 : n < 0 := by exact_mod_cast hn_lt
    have hn2 : -1 < n := by exact_mod_cast hn_gt
    omega
  have hbranch_mem : ∀ θ ∈ Ioo (-Real.pi) Real.pi, lemniscateBranch a θ ∈ L \ E := by
    intro θ hθ
    have hsq : (lemniscateBranch a θ) ^ 2 - (a : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [lemniscateBranch_sq ha hθ]
      ring
    refine ⟨?_, ?_⟩
    · simp only [L, Erdos114.lemniscate, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_C, hsq,
        Complex.norm_exp_ofReal_mul_I]
    · simp only [E, Set.mem_ofPred_eq, hsq]
      exact hexp_ne θ hθ
  have hneg_branch_mem : ∀ θ ∈ Ioo (-Real.pi) Real.pi, -lemniscateBranch a θ ∈ L \ E := by
    intro θ hθ
    have hmem := hbranch_mem θ hθ
    simpa [L, E, Erdos114.lemniscate] using hmem
  have hmem_decomp : ∀ z ∈ L \ E, ∃ θ ∈ Ioo (-Real.pi) Real.pi,
      z = lemniscateBranch a θ ∨ z = -lemniscateBranch a θ := by
    intro z ⟨hzL, hzE⟩
    simp only [L, Erdos114.lemniscate, Set.mem_ofPred_eq, eval_sub, eval_pow, eval_X, eval_C] at hzL
    simp only [E, Set.mem_ofPred_eq] at hzE
    set v : ℂ := z ^ 2 - (a : ℂ)
    set θ : ℝ := v.arg
    have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := by
      have hIoc := Complex.arg_mem_Ioc v
      refine ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ?_⟩
      intro hpi
      apply hzE
      have hv_eq := Complex.norm_mul_exp_arg_mul_I v
      rw [hzL, show v.arg = Real.pi from hpi] at hv_eq
      simpa [Complex.exp_pi_mul_I] using hv_eq.symm
    have hv_exp : Complex.exp ((θ : ℂ) * Complex.I) = v := by
      have hv_eq := Complex.norm_mul_exp_arg_mul_I v
      rw [hzL] at hv_eq
      simpa [θ] using hv_eq
    have hz_sq : z ^ 2 = (lemniscateBranch a θ) ^ 2 := by
      rw [lemniscateBranch_sq ha hθ_mem, hv_exp]
      simp [v]
    exact ⟨θ, hθ_mem, sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hzre⟩
      obtain ⟨θ, hθ, rfl | rfl⟩ := hmem_decomp z hz
      · exact ⟨θ, hθ, rfl⟩
      · exfalso
        have hpos := lemniscateBranch_re_pos ha hθ
        simp only [Set.mem_ofPred_eq, Complex.neg_re] at hzre
        linarith
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨hbranch_mem θ hθ, lemniscateBranch_re_pos ha hθ⟩
  · ext z
    constructor
    · rintro ⟨hz, hzre⟩
      obtain ⟨θ, hθ, rfl | rfl⟩ := hmem_decomp z hz
      · exfalso
        have hpos := lemniscateBranch_re_pos ha hθ
        simp only [Set.mem_ofPred_eq] at hzre
        linarith
      · exact ⟨θ, hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨hneg_branch_mem θ hθ, ?_⟩
      have hpos := lemniscateBranch_re_pos ha hθ
      simp only [Set.mem_ofPred_eq, Complex.neg_re]
      linarith
  · ext z
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hz hzre
    obtain ⟨θ, hθ, rfl | rfl⟩ := hmem_decomp z hz
    · exact ne_of_gt (lemniscateBranch_re_pos ha hθ) hzre
    · have hpos := lemniscateBranch_re_pos ha hθ
      simp only [Complex.neg_re] at hzre
      linarith
  · change E.Finite
    by_cases hE : E.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hE
      refine (Set.toFinite ({z₀, -z₀} : Set ℂ)).subset fun z hz => ?_
      have hsq : z ^ 2 = z₀ ^ 2 := by
        simp only [E, Set.mem_ofPred_eq] at hz hz₀
        linear_combination hz - hz₀
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · rw [Set.not_nonempty_iff_eq_empty.mp hE]
      exact Set.finite_empty

/-- For `a ≥ 0`, the lemniscate length of `X ^ 2 - a` equals `ENNReal.ofReal (lemniscateIntegral a)`,
provided the integrand is interval-integrable on `(-π)..π`. -/
lemma lemniscateLength_sub_C_eq_ofReal_integral {a : ℝ} (ha : 0 ≤ a)
    (hint : IntervalIntegrable
      (fun θ => ‖(a : ℂ) + Complex.exp (θ * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
      volume (-Real.pi) Real.pi) :
    Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) = ENNReal.ofReal (lemniscateIntegral a) := by
  obtain ⟨hpos, hneg, hzero, hfin⟩ := lemniscate_real_decomp ha
  let L : Set ℂ := Erdos114.lemniscate (X ^ 2 - C (a : ℂ))
  let E : Set ℂ := {z : ℂ | z ^ 2 - (a : ℂ) = -1}
  have : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  have hE_zero : μH[1] E = 0 := hfin.measure_zero (μH[1] : Measure ℂ)
  have hL_sdiff : μH[1] (L \ E) = μH[1] L := MeasureTheory.measure_sdiff_null hE_zero
  let S₁ : Set ℂ := (L \ E) ∩ {z : ℂ | 0 < z.re}
  let S₂ : Set ℂ := (L \ E) ∩ {z : ℂ | z.re < 0}
  have hunion : L \ E = S₁ ∪ S₂ := by
    ext z
    constructor
    · intro hz
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · exact Or.inr ⟨hz, hlt⟩
      · exfalso
        have hmem : z ∈ (L \ E) ∩ {z : ℂ | z.re = 0} := ⟨hz, heq⟩
        rw [hzero] at hmem
        exact hmem
      · exact Or.inl ⟨hz, hgt⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ => by
      have h1 : 0 < z.re := hz₁.2
      have h2 : z.re < 0 := hz₂.2
      linarith
  have hL_meas : MeasurableSet L := by
    have hL_eq : L = {z : ℂ | ‖z ^ 2 - (a : ℂ)‖ = 1} := by
      ext z
      simp [L, Erdos114.lemniscate]
    rw [hL_eq]
    exact (isClosed_eq (((continuous_pow 2).sub continuous_const).norm) continuous_const).measurableSet
  have hE_meas : MeasurableSet E := hfin.measurableSet
  have hS₂_meas : MeasurableSet S₂ :=
    (hL_meas.diff hE_meas).inter (isOpen_lt Complex.continuous_re continuous_const).measurableSet
  have hmeas_split : Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) =
      μH[1] (lemniscateBranch a '' Ioo (-Real.pi) Real.pi) +
        μH[1] (lemniscateBranch a '' Ioo (-Real.pi) Real.pi) := by
    change μH[1] L = _
    rw [← hL_sdiff, hunion, measure_union hdisj hS₂_meas]
    simp only [S₁, S₂, L, E, hpos, hneg]
    have hneg_img : (fun θ => -lemniscateBranch a θ) '' Ioo (-Real.pi) Real.pi =
        Neg.neg '' (lemniscateBranch a '' Ioo (-Real.pi) Real.pi) := by
      rw [Set.image_image]
    rw [hneg_img, isometry_neg.hausdorffMeasure_image (Or.inl zero_le_one)]
  let γ' : ℝ → ℂ := fun θ =>
    (1 / 2 : ℂ) * ((a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (-(1 / 2 : ℂ)) *
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hinj : Set.InjOn (lemniscateBranch a) (Ioo (-Real.pi) Real.pi) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hsq : (lemniscateBranch a θ₁) ^ 2 = (lemniscateBranch a θ₂) ^ 2 := by rw [heq]
    rw [lemniscateBranch_sq ha hθ₁, lemniscateBranch_sq ha hθ₂] at hsq
    exact exp_ofReal_mul_I_injOn hθ₁ hθ₂ (add_left_cancel hsq)
  have hderiv : ∀ θ ∈ Ioo (-Real.pi) Real.pi, HasDerivAt (lemniscateBranch a) (γ' θ) θ := by
    intro θ hθ
    have hw1 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (θ : ℂ) := by
      simpa using (hasDerivAt_id (θ : ℂ)).mul_const Complex.I
    have hw2 : HasDerivAt (fun z : ℂ => Complex.exp (z * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) (θ : ℂ) := hw1.cexp
    have hw3 : HasDerivAt (fun z : ℂ => (a : ℂ) + Complex.exp (z * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) (θ : ℂ) := hw2.const_add (a : ℂ)
    have hpow := hw3.cpow_const (c := (1 / 2 : ℂ)) (mem_slitPlane_of_nonneg_add_exp_I ha hθ)
    have hexp_eq : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [hexp_eq] at hpow
    exact hpow.comp_ofReal
  have hcont' : ContinuousOn γ' (Ioo (-Real.pi) Real.pi) := by
    intro θ hθ
    have hw_cont : ContinuousAt (fun t : ℝ => (a : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) θ :=
      (continuous_const.add
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousAt
    have hcpow_cont : ContinuousAt
        (fun t : ℝ => ((a : ℂ) + Complex.exp ((t : ℂ) * Complex.I)) ^ (-(1 / 2 : ℂ))) θ :=
      ContinuousAt.comp' (f := fun t : ℝ => (a : ℂ) + Complex.exp ((t : ℂ) * Complex.I))
        (continuousAt_cpow_const (mem_slitPlane_of_nonneg_add_exp_I ha hθ)) hw_cont
    have hexp_cont : ContinuousAt
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) θ :=
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).continuousAt
    exact ((continuousAt_const.mul hcpow_cont).mul hexp_cont).continuousWithinAt
  have hnorm : ∀ θ : ℝ, ‖γ' θ‖ =
      (1 / 2 : ℝ) * ‖(a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) := by
    intro θ
    simp only [γ', norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hpow_norm : ‖((a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ (-(1 / 2 : ℂ))‖ =
        ‖(a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) := by
      have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
      rw [hcast, Complex.norm_cpow_real]
    rw [hhalf_norm, hpow_norm]
  have hint' : IntervalIntegrable (fun θ => ‖γ' θ‖) volume (-Real.pi) Real.pi := by
    simp_rw [hnorm]
    exact hint.const_mul (1 / 2 : ℝ)
  have hmeas := hausdorffMeasure_one_image_Ioo_eq_of_injOn hab hinj hderiv hcont' hint'
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi, ‖γ' θ‖ = (1 / 2 : ℝ) * lemniscateIntegral a := by
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hI_nonneg : 0 ≤ lemniscateIntegral a :=
    intervalIntegral.integral_nonneg hab.le fun θ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [hmeas_split, hmeas, hint_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/- ### Section 3: Integral inequality `lemniscateIntegral a ≤ lemniscateIntegral 1` -/

/-- For `a ≥ 0`, `a + exp (i θ) ≠ 0` whenever `a ≠ 1` or `θ ∈ (-π, π)`. -/
private lemma norm_add_exp_I_ne_zero {a θ : ℝ} (ha : 0 ≤ a)
    (h : a ≠ 1 ∨ θ ∈ Ioo (-Real.pi) Real.pi) :
    (a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  rcases h with ha1 | hθ
  · intro hzero
    have heq : (a : ℂ) = -Complex.exp ((θ : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left hzero
    have hnorm := congr_arg norm heq
    simp only [Complex.norm_real, Real.norm_of_nonneg ha, norm_neg,
      Complex.norm_exp_ofReal_mul_I] at hnorm
    exact ha1 hnorm
  · intro hzero
    have hslit := mem_slitPlane_of_nonneg_add_exp_I ha hθ
    rw [hzero] at hslit
    simp [Complex.mem_slitPlane_iff] at hslit

/-- Uniform dominating bound for `‖r + exp (i θ)‖ ^ (-1/2)` on `r ≥ 1/2` and `θ ∈ (-π, π)`. -/
private lemma norm_add_exp_I_rpow_le_dominating {r θ : ℝ} (hr1 : 1 / 2 ≤ r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) ≤
      Real.pi ^ (1 / 2 : ℝ) * (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_lt : |θ| < Real.pi := abs_lt.mpr hθ
  have hsub_pos : 0 < Real.pi - |θ| := sub_pos.mpr habs_lt
  have hq_pos : 0 < (Real.pi - |θ|) / Real.pi := div_pos hsub_pos hpi
  have hcos_eq : Real.cos (θ / 2) = Real.sin ((Real.pi - |θ|) / 2) := by
    have h1 : Real.cos (θ / 2) = Real.cos (|θ| / 2) := by
      rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, neg_div, Real.cos_neg]
    rw [h1, ← Real.sin_pi_div_two_sub]
    congr 1
    ring
  have hsin_ge : (Real.pi - |θ|) / Real.pi ≤ Real.cos (θ / 2) := by
    rw [hcos_eq]
    have hmul := Real.mul_le_sin (x := (Real.pi - |θ|) / 2) (by linarith)
      (by linarith [abs_nonneg θ])
    calc
      (Real.pi - |θ|) / Real.pi = 2 / Real.pi * ((Real.pi - |θ|) / 2) := by ring
      _ ≤ Real.sin ((Real.pi - |θ|) / 2) := hmul
  have hnorm_sq :
      ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        (r - 1) ^ 2 + 2 * r * (1 + Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hcos_half : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith
  have hnorm_ge : (Real.pi - |θ|) / Real.pi ≤ ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    have hsq_le :
        ((Real.pi - |θ|) / Real.pi) ^ 2 ≤ ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
      have h1cos : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
      have h2r : 1 ≤ 2 * r := by linarith
      have hsq1 : ((Real.pi - |θ|) / Real.pi) ^ 2 ≤ Real.cos (θ / 2) ^ 2 := by nlinarith
      rw [hnorm_sq]
      nlinarith [sq_nonneg (r - 1), hcos_half, sq_nonneg (Real.cos (θ / 2))]
    nlinarith [norm_nonneg ((r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))]
  calc
    ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))
        ≤ ((Real.pi - |θ|) / Real.pi) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hq_pos hnorm_ge (by norm_num)
    _ = (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)) / Real.pi ^ (-(1 / 2 : ℝ)) :=
      Real.div_rpow hsub_pos.le hpi.le _
    _ = Real.pi ^ (1 / 2 : ℝ) * (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hpi.le, div_inv_eq_mul, mul_comm]

/-- The dominating function `π ^ (1/2) * (π - |θ|) ^ (-1/2)` is interval-integrable on `(-π)..π`. -/
private lemma intervalIntegrable_dominating :
    IntervalIntegrable
      (fun θ : ℝ => Real.pi ^ (1 / 2 : ℝ) * (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)))
      volume (-Real.pi) Real.pi := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hleft :
      IntervalIntegrable (fun θ : ℝ => (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)))
        volume (-Real.pi) 0 := by
    have hrpow :
        IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hshift :
        IntervalIntegrable (fun θ : ℝ => (θ + Real.pi) ^ (-(1 / 2 : ℝ)))
          volume (-Real.pi) 0 := by
      have h := hrpow.comp_add_right Real.pi
      simpa using h
    refine hshift.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by linarith : -Real.pi ≤ 0)] at hθ
    rw [abs_of_nonpos hθ.2]
    ring_nf
  have hright :
      IntervalIntegrable (fun θ : ℝ => (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)))
        volume 0 Real.pi := by
    have hrpow :
        IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume Real.pi 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hshift :
        IntervalIntegrable (fun θ : ℝ => (Real.pi - θ) ^ (-(1 / 2 : ℝ)))
          volume 0 Real.pi := by
      have h := hrpow.comp_sub_left Real.pi
      simpa using h
    refine hshift.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le hpi] at hθ
    rw [abs_of_nonneg hθ.1.le]
  exact (hleft.trans hright).const_mul _

/-- The integrand `‖a + exp (i θ)‖ ^ (-1/2)` is interval-integrable on `(-π)..π` for all `a ≥ 0`. -/
lemma intervalIntegrable_norm_add_exp_I_rpow {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable
      (fun θ => ‖(a : ℂ) + Complex.exp (θ * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
      volume (-Real.pi) Real.pi := by
  by_cases ha1 : a = 1
  · subst ha1
    refine intervalIntegrable_dominating.mono_fun' ?_ ?_
    · have hmeas : Measurable (fun θ : ℝ =>
          ‖((1 : ℝ) : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))) :=
        (((continuous_const.add
          (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).norm).measurable).pow_const _
      exact hmeas.aestronglyMeasurable
    · have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by
        rw [ae_iff]
        simp
      have hne' : ∀ᵐ θ ∂volume.restrict (uIoc (-Real.pi) Real.pi), θ ≠ Real.pi :=
        ae_restrict_of_ae hne
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hne'] with θ hθ hθne
      rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
      have hθoo : θ ∈ Ioo (-Real.pi) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact norm_add_exp_I_rpow_le_dominating (by norm_num) hθoo
  · have hcont : Continuous
        (fun θ : ℝ => ‖(a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))) := by
      refine ((continuous_const.add
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).norm).rpow_const ?_
      intro θ
      exact Or.inl (norm_ne_zero_iff.mpr (norm_add_exp_I_ne_zero ha (Or.inl ha1)))
    exact hcont.intervalIntegrable (-Real.pi) Real.pi

/-- Inversion symmetry: for `a > 0`, `lemniscateIntegral a = a ^ (-1/2) * lemniscateIntegral a⁻¹`. -/
lemma lemniscateIntegral_inv_mul {a : ℝ} (ha : 0 < a) :
    lemniscateIntegral a = a ^ (-(1 / 2 : ℝ)) * lemniscateIntegral a⁻¹ := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpt : ∀ θ : ℝ,
      ‖(a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) =
        a ^ (-(1 / 2 : ℝ)) *
          ‖((a⁻¹ : ℝ) : ℂ) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) := by
    intro θ
    have hfac :
        (a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) =
          (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            (((a⁻¹ : ℝ) : ℂ) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
      have hexp :
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast
          ring
        rw [hzero, Complex.exp_zero]
      calc
        (a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)
            = (a : ℂ) * 1 + (a : ℂ) * ((a⁻¹ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_inv, mul_inv_cancel₀ ha_ne, one_mul, mul_one]
        _ = (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
              (((a⁻¹ : ℝ) : ℂ) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
          rw [← hexp]
          ring
    have hnorm :
        ‖(a : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ =
          a * ‖((a⁻¹ : ℝ) : ℂ) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ := by
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm, Real.mul_rpow ha.le (norm_nonneg _)]
  unfold lemniscateIntegral
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hneg := intervalIntegral.integral_comp_neg
    (a := -Real.pi) (b := Real.pi)
    (fun θ : ℝ => ‖((a⁻¹ : ℝ) : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
  rw [neg_neg] at hneg
  rw [hneg]

/-- Orthogonality of Fourier characters `exp (i j θ)` on `(-π)..π`. -/
private lemma integral_exp_int_mul_I (j : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) =
      if j = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hj, ↓reduceIte]
    have hc : (j : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hj) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) / ((j : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((j : ℂ) * Complex.I) * (t : ℂ))
          ((j : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((j : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ => (j : ℂ) * (t : ℂ) * Complex.I)
          ((j : ℂ) * Complex.I) θ := by
        convert h1 using 1
        ext t
        ring
      have h3 := (h2.cexp).div_const ((j : ℂ) * Complex.I)
      simpa [F, mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable
        (-Real.pi) Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp ((j : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((j : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hexp :
          (j : ℂ) * (Real.pi : ℂ) * Complex.I =
            (j : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I +
              (j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    simp [F, hper]

/-- Parseval identity for a real-coefficient trigonometric polynomial on `(-π)..π`. -/
private lemma integral_norm_sq_trig_sum (c : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        ‖∑ k ∈ Finset.range N,
          (c k : ℂ) * (r : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.range N, (c k) ^ 2 * r ^ (2 * k) := by
  let S : ℝ → ℂ := fun θ =>
    ∑ k ∈ Finset.range N, (c k : ℂ) * (r : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
  change ∫ θ in (-Real.pi)..Real.pi, ‖S θ‖ ^ 2 = _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hexpand : ∀ θ : ℝ,
      ((‖S θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((c m : ℂ) * (c k : ℂ) * (r : ℂ) ^ (m + k)) *
            Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    have hconj :
        starRingEnd ℂ (S θ) =
          ∑ m ∈ Finset.range N,
            (c m : ℂ) * (r : ℂ) ^ m * Complex.exp ((-(m : ℂ)) * (θ : ℂ) * Complex.I) := by
      simp only [S, map_sum, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      simp only [map_natCast, Complex.conj_I]
      ring_nf
    rw [hconj]
    simp only [S]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have hexp_mul :
        Complex.exp ((-(m : ℂ)) * (θ : ℂ) * Complex.I) *
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (c m : ℂ) * (r : ℂ) ^ m * Complex.exp ((-(m : ℂ)) * (θ : ℂ) * Complex.I) *
          ((c k : ℂ) * (r : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
          = (c m : ℂ) * (c k : ℂ) * ((r : ℂ) ^ m * (r : ℂ) ^ k) *
              (Complex.exp ((-(m : ℂ)) * (θ : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = ((c m : ℂ) * (c k : ℂ) * (r : ℂ) ^ (m + k)) *
            Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← pow_add, hexp_mul]
  simp_rw [hexpand]
  have hcont_term : ∀ m k : ℕ, Continuous
      (fun θ : ℝ => ((c m : ℂ) * (c k : ℂ) * (r : ℂ) ^ (m + k)) *
        Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := fun m k =>
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum _ fun k _ => hcont_term m k).intervalIntegrable (-Real.pi) Real.pi)]
  have hinner : ∀ m ∈ Finset.range N,
      (∫ θ in (-Real.pi)..Real.pi,
        ∑ k ∈ Finset.range N,
          ((c m : ℂ) * (c k : ℂ) * (r : ℂ) ^ (m + k)) *
            Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        (2 * Real.pi : ℂ) * ((c m : ℂ) ^ 2 * (r : ℂ) ^ (2 * m)) := by
    intro m hm
    rw [intervalIntegral.integral_finsetSum (fun k _ =>
      (hcont_term m k).intervalIntegrable (-Real.pi) Real.pi)]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    have hcond : ∀ k : ℕ, ((k : ℤ) - (m : ℤ) = 0) ↔ k = m := by
      intro k
      omega
    simp_rw [hcond, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range N) m]
    simp only [hm, ↓reduceIte]
    have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  push_cast
  rfl

/-- Parseval/binomial-series expansion of `lemniscateIntegral r` for `0 ≤ r < 1`. -/
lemma lemniscateIntegral_tendsto_series_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto
      (fun N : ℕ =>
        2 * Real.pi * ∑ k ∈ Finset.range N, (Ring.choose (-(1 / 4 : ℝ)) k) ^ 2 * r ^ (2 * k))
      atTop (nhds (lemniscateIntegral r)) := by
  let c : ℕ → ℝ := fun k => Ring.choose (-(1 / 4 : ℝ)) k
  let S : ℕ → ℝ → ℂ := fun N θ =>
    ∑ k ∈ Finset.range N, (c k : ℂ) * (r : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
  change Tendsto
    (fun N : ℕ => 2 * Real.pi * ∑ k ∈ Finset.range N, (c k) ^ 2 * r ^ (2 * k))
    atTop (nhds (lemniscateIntegral r))
  simp_rw [← integral_norm_sq_trig_sum c r]
  let a : ℂ := -(1 / 4 : ℂ)
  have hchoose : ∀ k : ℕ, Ring.choose a k = (c k : ℂ) := by
    intro k
    have h := Ring.map_choose (algebraMap ℝ ℂ) (-(1 / 4 : ℝ)) k
    have ha_eq : algebraMap ℝ ℂ (-(1 / 4 : ℝ)) = a := by norm_num [a]
    rw [ha_eq] at h
    exact h.symm
  have hterm_apply : ∀ (k : ℕ) (z : ℂ),
      (binomialSeries ℂ a k) (fun _ : Fin k => z) = (c k : ℂ) * z ^ k := by
    intro k z
    rw [binomialSeries_apply, smul_eq_mul, hchoose]
    congr 1
    rw [List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)
  have hrad : (1 : ENNReal) ≤ (binomialSeries ℂ a).radius := hfps.r_le
  have hr_eball : (r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ a).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have hlt : ENNReal.ofReal ‖(r : ℂ)‖ < (1 : ENNReal) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1
    exact lt_of_lt_of_le hlt hrad
  have hsumm : Summable (fun k : ℕ => |c k| * r ^ k) := by
    have hs := (binomialSeries ℂ a).summable_norm_apply hr_eball
    refine hs.congr fun k => ?_
    rw [hterm_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg hr0]
  let M : ℝ := ∑' k : ℕ, |c k| * r ^ k
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun k => by positivity
  have hnorm_le : ∀ (N : ℕ) (θ : ℝ), ‖‖S N θ‖ ^ 2‖ ≤ M ^ 2 := by
    intro N θ
    have hS_le : ‖S N θ‖ ≤ M := by
      calc
        ‖S N θ‖ ≤ ∑ k ∈ Finset.range N,
            ‖(c k : ℂ) * (r : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, |c k| * r ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hexp : ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
            have hkθ : (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hkθ, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, hexp, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_of_nonneg hr0]
        _ ≤ M := hsumm.sum_le_tsum (Finset.range N) (fun k _ => by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (S N θ)]
  have hnorm_symm : ∀ θ : ℝ,
      ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ =
        ‖(1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    intro θ
    have h1 :
        (r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) *
            ((1 : ℂ) + (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
      have hexp :
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast
          ring
        rw [hzero, Complex.exp_zero]
      calc
        (r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)
            = (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) +
                Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [hexp, mul_one]
        _ = Complex.exp ((θ : ℂ) * Complex.I) *
              ((1 : ℂ) + (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
          ring
    have h2 :
        ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ =
          ‖(1 : ℂ) + (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ := by
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h2, ← Complex.norm_conj]
    congr 1
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    have harg : (((-θ : ℝ) : ℂ) * -Complex.I) = (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
  have hpt_tendsto : ∀ θ : ℝ,
      Tendsto (fun N : ℕ => ‖S N θ‖ ^ 2) atTop
        (nhds (‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)))) := by
    intro θ
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = r := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I]
    have hz_eball : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, hz_norm]
      exact ENNReal.ofReal_lt_one.mpr hr1
    have hhasSum : HasSum (fun k : ℕ => (c k : ℂ) * (r : ℂ) ^ k *
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) ((1 + z) ^ a) := by
      have hs := hfps.hasSum hz_eball
      simp only [zero_add] at hs
      refine hs.congr_fun fun k => ?_
      rw [hterm_apply]
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      ring_nf
    have htS : Tendsto (fun N : ℕ => S N θ) atTop (nhds ((1 + z) ^ a)) :=
      hhasSum.tendsto_sum_nat
    have htS2 : Tendsto (fun N : ℕ => ‖S N θ‖ ^ 2) atTop (nhds (‖(1 + z) ^ a‖ ^ 2)) :=
      (htS.norm).pow 2
    have hlim : ‖(1 + z) ^ a‖ ^ 2 =
        ‖(r : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) := by
      have ha_real : a = ((-(1 / 4 : ℝ) : ℝ) : ℂ) := by norm_num [a]
      rw [ha_real, Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      rw [hnorm_symm θ]
    rwa [hlim] at htS2
  unfold lemniscateIntegral
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M ^ 2) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun N => ?_
    have hcont : Continuous (fun θ : ℝ => ‖S N θ‖ ^ 2) := by
      refine (Continuous.norm ?_).pow 2
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    exact hcont.aestronglyMeasurable
  · exact Eventually.of_forall fun N => Eventually.of_forall fun θ _ => hnorm_le N θ
  · exact Eventually.of_forall fun θ _ => hpt_tendsto θ

/-- `lemniscateIntegral` is monotone increasing on `[0, 1)`. -/
lemma lemniscateIntegral_mono_Ico {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < 1) :
    lemniscateIntegral r₁ ≤ lemniscateIntegral r₂ := by
  have ht1 := lemniscateIntegral_tendsto_series_of_lt_one h1 (lt_of_le_of_lt h12 h2)
  have ht2 := lemniscateIntegral_tendsto_series_of_lt_one (le_trans h1 h12) h2
  refine le_of_tendsto_of_tendsto' ht1 ht2 fun N => ?_
  gcongr

/-- Left-continuity at `a = 1` via dominated convergence. -/
lemma tendsto_lemniscateIntegral_one :
    Tendsto (fun n : ℕ => lemniscateIntegral (1 - 1 / ((n : ℝ) + 2)))
      atTop (nhds (lemniscateIntegral 1)) := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_ge : ∀ n : ℕ, 1 / 2 ≤ r n := by
    intro n
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn
    dsimp only [r]
    linarith
  have hr_tendsto : Tendsto r atTop (nhds 1) := by
    have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by
    rw [ae_iff]
    simp
  unfold lemniscateIntegral
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ : ℝ => Real.pi ^ (1 / 2 : ℝ) * (Real.pi - |θ|) ^ (-(1 / 2 : ℝ)))
    ?_ ?_ intervalIntegrable_dominating ?_
  · refine Eventually.of_forall fun n => ?_
    have hmeas : Measurable (fun θ : ℝ =>
        ‖(r n : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ))) :=
      (((continuous_const.add
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).norm).measurable).pow_const _
    exact hmeas.aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [hne] with θ hθne hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
    have hθoo : θ ∈ Ioo (-Real.pi) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_add_exp_I_rpow_le_dominating (hr_ge n) hθoo
  · filter_upwards [hne] with θ hθne hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hθ
    have hθoo : θ ∈ Ioo (-Real.pi) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
    have h1 : Tendsto (fun n : ℕ => ‖(r n : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖)
        atTop (nhds ‖((1 : ℝ) : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖) :=
      ((Complex.continuous_ofReal.tendsto 1).comp hr_tendsto |>.add tendsto_const_nhds).norm
    have hnz : ‖((1 : ℝ) : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (norm_add_exp_I_ne_zero (by norm_num) (Or.inr hθoo))
    exact h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hnz)

/-- For every `a ≥ 0`, `lemniscateIntegral a ≤ lemniscateIntegral 1`. -/
lemma lemniscateIntegral_le_one {a : ℝ} (ha : 0 ≤ a) :
    lemniscateIntegral a ≤ lemniscateIntegral 1 := by
  have hlt : ∀ r : ℝ, 0 ≤ r → r < 1 → lemniscateIntegral r ≤ lemniscateIntegral 1 := by
    intro r hr0 hr1
    refine ge_of_tendsto tendsto_lemniscateIntegral_one ?_
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    refine ⟨N, fun n hn => ?_⟩
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hle : r ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have h1r : 0 < 1 - r := by linarith
      have h1 : 1 / (1 - r) < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : 1 / ((n : ℝ) + 2) < 1 - r := by
        rw [div_lt_iff₀ hn2]
        have := (div_lt_iff₀ h1r).mp h1
        linarith
      linarith
    exact lemniscateIntegral_mono_Ico hr0 hle hlt1
  rcases lt_trichotomy a 1 with h | rfl | h
  · exact hlt a ha h
  · exact le_rfl
  · have ha0 : 0 < a := by linarith
    rw [lemniscateIntegral_inv_mul ha0]
    have hinv_pos : 0 ≤ a⁻¹ := by positivity
    have hinv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    have hrpow_le : a ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt h) (by norm_num)
    have hnonneg : 0 ≤ lemniscateIntegral a⁻¹ := by
      unfold lemniscateIntegral
      apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      intro θ _
      positivity
    calc
      a ^ (-(1 / 2 : ℝ)) * lemniscateIntegral a⁻¹ ≤ 1 * lemniscateIntegral a⁻¹ :=
        mul_le_mul_of_nonneg_right hrpow_le hnonneg
      _ = lemniscateIntegral a⁻¹ := one_mul _
      _ ≤ lemniscateIntegral 1 := hlt a⁻¹ hinv_pos hinv_lt

/- ### Main theorem -/

theorem erdos_114_two (p : ℂ[X]) (hp : p.Monic) (hdeg : p.natDegree = 2) :
    Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 2 - 1) := by
  obtain ⟨a, ha, hp_eq⟩ := lemniscateLength_monic_deg_two_eq p hp hdeg
  rw [hp_eq]
  rw [lemniscateLength_sub_C_eq_ofReal_integral ha (intervalIntegrable_norm_add_exp_I_rpow ha)]
  have h1 : (X ^ 2 - 1 : ℂ[X]) = X ^ 2 - C ((1 : ℝ) : ℂ) := by simp
  rw [h1, lemniscateLength_sub_C_eq_ofReal_integral (by norm_num)
    (intervalIntegrable_norm_add_exp_I_rpow (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (lemniscateIntegral_le_one ha)

end Erdos114Two
