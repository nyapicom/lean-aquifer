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

/-- Upper bound for the 1-dimensional Hausdorff measure of the image of a closed interval under a
`C¹` curve `γ : ℝ → ℂ`. -/
lemma hausdorffMeasure_one_image_Icc_le_of_hasDerivWithinAt
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    μH[1] (γ '' Icc u v) ≤ ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) := by
  sorry

/-- Lower bound for the 1-dimensional Hausdorff measure of the image of a closed interval under an
injective `C¹` curve `γ : ℝ → ℂ`. -/
lemma ofReal_integral_le_hausdorffMeasure_one_image_Icc_of_injOn
    {γ γ' : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hinj : Set.InjOn γ (Icc u v))
    (hderiv : ∀ t ∈ Icc u v, HasDerivWithinAt γ (γ' t) (Icc u v) t)
    (hcont' : ContinuousOn γ' (Icc u v)) :
    ENNReal.ofReal (∫ t in u..v, ‖γ' t‖) ≤ μH[1] (γ '' Icc u v) := by
  sorry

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
  sorry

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
  sorry

/-- For `a ≥ 0` and `θ ∈ (-π, π)`, `a + exp (i θ)` lies in `Complex.slitPlane`. -/
lemma mem_slitPlane_of_nonneg_add_exp_I {a θ : ℝ} (ha : 0 ≤ a)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (a : ℂ) + Complex.exp (θ * Complex.I) ∈ Complex.slitPlane := by
  sorry

/-- The principal square-root parameterization of the right half of `{z | ‖z ^ 2 - a‖ = 1}`. -/
noncomputable def lemniscateBranch (a : ℝ) (θ : ℝ) : ℂ :=
  ((a : ℂ) + Complex.exp (θ * Complex.I)) ^ (1 / 2 : ℂ)

/-- Decomposition of `{z | ‖z ^ 2 - a‖ = 1}` into the right-half branch, its negation on the left
half, and a finite set on the imaginary axis. -/
lemma lemniscate_real_decomp {a : ℝ} (ha : 0 ≤ a) :
    Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) ∩ {z : ℂ | 0 < z.re} =
      lemniscateBranch a '' Ioo (-Real.pi) Real.pi ∧
    Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) ∩ {z : ℂ | z.re < 0} =
      (fun θ => -lemniscateBranch a θ) '' Ioo (-Real.pi) Real.pi ∧
    (Erdos114.lemniscate (X ^ 2 - C (a : ℂ)) ∩ {z : ℂ | z.re = 0}).Finite := by
  sorry

/-- For `a ≥ 0`, the lemniscate length of `X ^ 2 - a` equals `ENNReal.ofReal (lemniscateIntegral a)`,
provided the integrand is interval-integrable on `(-π)..π`. -/
lemma lemniscateLength_sub_C_eq_ofReal_integral {a : ℝ} (ha : 0 ≤ a)
    (hint : IntervalIntegrable
      (fun θ => ‖(a : ℂ) + Complex.exp (θ * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
      volume (-Real.pi) Real.pi) :
    Erdos114.lemniscateLength (X ^ 2 - C (a : ℂ)) = ENNReal.ofReal (lemniscateIntegral a) := by
  sorry

/- ### Section 3: Integral inequality `lemniscateIntegral a ≤ lemniscateIntegral 1` -/

/-- The integrand `‖a + exp (i θ)‖ ^ (-1/2)` is interval-integrable on `(-π)..π` for all `a ≥ 0`. -/
lemma intervalIntegrable_norm_add_exp_I_rpow {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable
      (fun θ => ‖(a : ℂ) + Complex.exp (θ * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
      volume (-Real.pi) Real.pi := by
  sorry

/-- Inversion symmetry: for `a > 0`, `lemniscateIntegral a = a ^ (-1/2) * lemniscateIntegral a⁻¹`. -/
lemma lemniscateIntegral_inv_mul {a : ℝ} (ha : 0 < a) :
    lemniscateIntegral a = a ^ (-(1 / 2 : ℝ)) * lemniscateIntegral a⁻¹ := by
  sorry

/-- Parseval/binomial-series expansion of `lemniscateIntegral r` for `0 ≤ r < 1`. -/
lemma lemniscateIntegral_tendsto_series_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto
      (fun N : ℕ =>
        2 * Real.pi * ∑ k ∈ Finset.range N, (Ring.choose (-(1 / 4 : ℝ)) k) ^ 2 * r ^ (2 * k))
      atTop (nhds (lemniscateIntegral r)) := by
  sorry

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
  sorry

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
