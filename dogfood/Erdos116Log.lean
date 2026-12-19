import FormalConjectures.ErdosProblems.«116»

/-!
次: Work 節 4（`dogfood/Erdos116Log.lean` の `circle_pos_logDeriv_lower_bound`,
`radial_rearrangement_inv_norm`, `nps_annulus_lower_bound`, `nps_osc_area_bound`）を証明する。

Erdős 116 `variants.log`: Krishnapur–Lundberg–Ramachandran [KLR25] (arXiv:2503.18270) proved
that for every degree `n ≥ 2` monic polynomial `p(w) = ∏ i, (w - z i)` with `‖z i‖ ≤ 1`,
`volume {w : ℂ | ‖p w‖ < 1} ≥ c / Real.log n`.

Proof sketch (streamlined KLR25 + Nazarov–Polterovich–Sodin [NPS05], arXiv:math/0402412 §2):
1. (Section 1 — Zero-pushing to the unit circle, KLR25 Lemma 15 with `ε = 1/2`, `L = 5`):
   Outer zeros (`1/2 < ‖a‖ ≤ 1`) are pushed radially to `a / ‖a‖` (increasing `‖w - ·‖` on
   `‖w‖ < 1/2`). Each inner zero (`‖a‖ ≤ 1/2`) is replaced by 5 Blaschke-rotated 5th roots of
   unity `ξ_k = (ζ_k + a) / (1 + conj a * ζ_k)` on `sphere 0 1`; since `‖B_a(w)‖ ≤ 4/5` and
   `(4/5)^5 = 1024/3125`, `‖w - a‖^5 ≤ ∏ k, ‖w - ξ_k‖` on `‖w‖ < 1/2`. This yields `ξ : Fin (5*n) → ℂ`
   on the unit circle with `{w | ‖w‖ < 1/2 ∧ ‖∏ j, (w - ξ j)‖ < 1} ⊆ {w | ‖∏ i, (w - z i)‖ < 1}`.
2. (Section 2 — Holomorphic logarithm and argument oscillation bound, KLR25 Remark 10):
   For `ξ : Fin m → ℂ` on `sphere 0 1`, `F(w) = - ∑ j, Complex.log (1 - w * conj (ξ j))` is
   holomorphic on `ball 0 1` with `F 0 = 0` and `(F w).re > 0 ↔ ‖∏ j, (w - ξ j)‖ < 1`. Choosing
   `r ∈ (1/4, 1/2)` avoiding the finitely many zero radii of `F` gives `f(z) = F(r * z)`
   holomorphic on `ball 0 (1/r)` with `f 0 = 0`, `f ≠ 0` on `sphere 0 1`, and at most `2m` zeros
   of `(f z).re` on `sphere 0 1` (roots of the degree-`2m` polynomial
   `(∏ j, (r * z - ξ j)) * (∏ j, (r - z * conj (ξ j))) - z^m`), yielding `argOsc f 1 ≤ π * (2m + 1)`.
3. (Section 3 — Factorization, Argument Principle, and Cauchy imaginary-part gradient bound):
   Any `f` holomorphic on `ball 0 R` (`R > 1`) and nonvanishing on `sphere 0 1` factors on some
   `ball 0 R'` (`1 < R' < R`) as `f(z) = exp(g(z)) * ∏_{ζ ∈ s} (z - ζ)` with `s ⊂ ball 0 1` and
   `g` holomorphic on `ball 0 R'` (via isolated zeros + `Complex.exists_continuousOn_eqOn_exp_comp`).
   Integrating `Im(f'/f)` gives `argChange f 1 0 (2π) = 2π * s.card ≤ argOsc f 1`,
   `osc_{sphere 0 1} (Im g) ≤ argOsc f 1`, and `‖f'/f‖ ≤ ‖g'‖ + ∑ ‖z - ζ‖⁻¹`. Maximum modulus
   on `exp (±I * g)` plus Cauchy's integral formula on `closedBall z δ` yields
   `‖deriv g z‖ ≤ M / δ` for `z ∈ ball 0 (1 - δ)`.
4. (Section 4 — NPS05 Lemma 2.6 + Theorem 2.3 induction):
   Using the smooth weight `ρ(t) = max (cos t) 0` and 1D FTC on `Ψ(y) = ∫_0^y ρ`, each circle
   with `argOsc f r ≥ 2π K` satisfies `∫_{S^1 ∩ {Re f > 0}} r ‖f'/f‖ dθ ≥ 2 K`. Polar integration
   over `E_+ = {1 - 2δ < ‖z‖ < 1 - δ, Re f > 0}` combined with `‖g'‖ ≤ M / δ`, radial
   rearrangement `∫_{E_+} ‖z - ζ‖⁻¹ ≤ 2 √(π Area(E_+))`, and `s.card ≤ M / (2π)` gives
   `Area(E_+) ≥ (1/25) δ^2`. Induction on `k` (`argOsc f 1 ≤ 2π * 2^k`) then yields
   `Area({z ∈ ball 0 1 | Re f z > 0}) ≥ 1 / (100 * k)`, giving `c = 1 / 12800` for all `n ≥ 2`.
-/

open MeasureTheory Set Filter Topology
open scoped MeasureTheory Pointwise

namespace Erdos116Log

/-- Argument change of `f` along the circular arc `θ ↦ r * exp (i θ)` for `θ ∈ [a, b]`, defined
via the logarithmic derivative integral `∫ a..b, Im (f'(r e^{iθ}) * i r e^{iθ} / f(r e^{iθ}))`. -/
noncomputable def argChange (f : ℂ → ℂ) (r a b : ℝ) : ℝ :=
  ∫ θ in a..b,
    ((deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) /
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im

/-- Maximum argument increase of `f` along counterclockwise arcs of length `≤ 2π` on the circle
of radius `r`. -/
noncomputable def argOsc (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * Real.pi ∧ x = argChange f r a b}

/- ### Section 1: Zero-pushing to the unit circle (KLR25 Lemma 15, `ε = 1/2`, `L = 5`) -/

/-- Pushing an outer zero `a` (`1/2 < ‖a‖ ≤ 1`) radially to `a / ‖a‖` on the unit circle does not
decrease `‖w - ·‖` for any `w` with `‖w‖ < 1/2`. -/
lemma radial_push_outer {a w : ℂ} (ha1 : (1 / 2 : ℝ) < ‖a‖) (ha2 : ‖a‖ ≤ 1)
    (hw : ‖w‖ < 1 / 2) :
    ‖a / (‖a‖ : ℂ)‖ = 1 ∧ ‖w - a‖ ≤ ‖w - a / (‖a‖ : ℂ)‖ := by
  have ha_pos : (0 : ℝ) < ‖a‖ := by linarith
  have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  set u : ℂ := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
  refine ⟨hu, ?_⟩
  have ha_eq : a = (‖a‖ : ℂ) * u := (mul_div_cancel₀ a ha_ne).symm
  have hre : (w * starRingEnd ℂ a).re = ‖a‖ * (w * starRingEnd ℂ u).re := by
    conv_lhs => rw [ha_eq, map_mul, Complex.conj_ofReal]
    have hmul : w * ((‖a‖ : ℂ) * starRingEnd ℂ u) = (‖a‖ : ℂ) * (w * starRingEnd ℂ u) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hdiff : ‖w - u‖ ^ 2 - ‖w - a‖ ^ 2 =
      (1 - ‖a‖) * (1 + ‖a‖ - 2 * (w * starRingEnd ℂ u).re) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
      ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, hu, hre]
    ring
  have hre_bound : (w * starRingEnd ℂ u).re < 1 / 2 := by
    calc (w * starRingEnd ℂ u).re
        ≤ ‖w * starRingEnd ℂ u‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]
      _ = ‖w‖ := by rw [hu, mul_one]
      _ < 1 / 2 := hw
  have hsq : ‖w - a‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
    have h1 : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha2
    have h2 : 0 ≤ 1 + ‖a‖ - 2 * (w * starRingEnd ℂ u).re := by linarith
    linarith [mul_nonneg h1 h2]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Helper: primitive 5th root of unity `ω = exp (2πi / 5)` satisfies the five-factor polynomial
identities `∏ k : Fin 5, (x - ω ^ k) = x ^ 5 - 1` and `∏ k : Fin 5, (1 + c * ω ^ k) = 1 + c ^ 5`. -/
private lemma five_roots_prod_identities :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (∀ x : ℂ, ∏ k : Fin 5, (x - ω ^ (k : ℕ)) = x ^ 5 - 1) ∧
      (∀ c : ℂ, ∏ k : Fin 5, (1 + c * ω ^ (k : ℕ)) = 1 + c ^ 5) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hω_norm : ‖ω‖ = 1 := by
    have harg : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I / 5) from rfl, harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_pow : ω ^ 5 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hmul : ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    dsimp [ω]
    have h := Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 5) (by norm_num)
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at h
    rw [h]
    norm_num
  have hω_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hmul : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination hω_pow
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne)
  have hprod1 : ∀ x : ℂ, ∏ k : Fin 5, (x - ω ^ (k : ℕ)) = x ^ 5 - 1 := by
    intro x
    rw [Fin.prod_univ_five]
    change (x - ω ^ 0) * (x - ω ^ 1) * (x - ω ^ 2) * (x - ω ^ 3) * (x - ω ^ 4) = x ^ 5 - 1
    simp only [pow_zero, pow_one]
    have h6 : ω ^ 6 = ω := by linear_combination ω * hω_pow
    have h7 : ω ^ 7 = ω ^ 2 := by linear_combination ω ^ 2 * hω_pow
    have h8 : ω ^ 8 = ω ^ 3 := by linear_combination ω ^ 3 * hω_pow
    have h9 : ω ^ 9 = ω ^ 4 := by linear_combination ω ^ 4 * hω_pow
    have h10 : ω ^ 10 = 1 := by linear_combination (ω ^ 5 + 1) * hω_pow
    rw [← sub_eq_zero]
    ring_nf
    rw [h10, h9, h8, h7, h6, hω_pow]
    linear_combination (-x ^ 4 + 2 * x ^ 3 - 2 * x ^ 2 + x) * hω_sum
  have hprod2 : ∀ c : ℂ, ∏ k : Fin 5, (1 + c * ω ^ (k : ℕ)) = 1 + c ^ 5 := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · have hc5 : (-c) ^ 5 ≠ 0 := pow_ne_zero 5 (neg_ne_zero.mpr hc)
      have hfactor : ∏ k : Fin 5, (1 + c * ω ^ (k : ℕ)) =
          (-c) ^ 5 * ∏ k : Fin 5, ((-c⁻¹) - ω ^ (k : ℕ)) := by
        rw [show (-c) ^ 5 = ∏ _k : Fin 5, (-c) from by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        field_simp
        ring
      rw [hfactor, hprod1 (-c⁻¹)]
      field_simp
      ring
  exact ⟨ω, hω_norm, hprod1, hprod2⟩

/-- Pushing an inner zero `a` (`‖a‖ ≤ 1/2`) to five Blaschke-rotated 5th roots of unity on the
unit circle dominates `‖w - a‖ ^ 5` on `‖w‖ < 1/2`. -/
lemma blaschke_push_inner {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    ∃ ξ : Fin 5 → ℂ, (∀ k, ‖ξ k‖ = 1) ∧
      ∀ w : ℂ, ‖w‖ < 1 / 2 → ‖w - a‖ ^ 5 ≤ ∏ k : Fin 5, ‖w - ξ k‖ := by
  rcases five_roots_prod_identities with ⟨ω, hω_norm, hprod1, hprod2⟩
  let ξ : Fin 5 → ℂ := fun k => (ω ^ (k : ℕ) + a) / (1 + starRingEnd ℂ a * ω ^ (k : ℕ))
  have hdenom_unit : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖1 + starRingEnd ℂ a * ζ‖ = ‖ζ + a‖ ∧ 1 + starRingEnd ℂ a * ζ ≠ 0 := by
    intro ζ hζ
    have hre : (1 * starRingEnd ℂ (starRingEnd ℂ a * ζ)).re = (ζ * starRingEnd ℂ a).re := by
      simp only [one_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← Complex.conj_re (a * starRingEnd ℂ ζ), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm (starRingEnd ℂ a) ζ]
    have hsq : ‖1 + starRingEnd ℂ a * ζ‖ ^ 2 = ‖ζ + a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_add,
        Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_one,
        ← Complex.sq_norm, ← Complex.sq_norm, hζ, one_pow, mul_one, hre]
    have hnorm_eq : ‖1 + starRingEnd ℂ a * ζ‖ = ‖ζ + a‖ := by
      nlinarith [norm_nonneg (1 + starRingEnd ℂ a * ζ), norm_nonneg (ζ + a)]
    have hne : 1 + starRingEnd ℂ a * ζ ≠ 0 := by
      intro h0
      have htri := norm_add_le (1 + starRingEnd ℂ a * ζ) (-(starRingEnd ℂ a * ζ))
      rw [add_neg_cancel_right, h0, norm_zero, norm_neg, norm_one, norm_mul, Complex.norm_conj, hζ,
        mul_one] at htri
      linarith
    exact ⟨hnorm_eq, hne⟩
  refine ⟨ξ, ?_, ?_⟩
  · intro k
    have hk_norm : ‖ω ^ (k : ℕ)‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
    have hdn := (hdenom_unit (ω ^ (k : ℕ)) hk_norm).1
    have hne := (hdenom_unit (ω ^ (k : ℕ)) hk_norm).2
    have hne' : ‖ω ^ (k : ℕ) + a‖ ≠ 0 := by
      rw [← hdn]
      exact norm_ne_zero_iff.mpr hne
    rw [show ξ k = (ω ^ (k : ℕ) + a) / (1 + starRingEnd ℂ a * ω ^ (k : ℕ)) from rfl,
      norm_div, hdn, div_self hne']
  · intro w hw
    let d : ℂ := 1 - starRingEnd ℂ a * w
    let b : ℂ := (w - a) / d
    have hdw_mul : ‖starRingEnd ℂ a * w‖ < 1 / 4 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg w]
    have hd_lower : 3 / 4 < ‖d‖ := by
      have htri := norm_add_le d (starRingEnd ℂ a * w)
      have hdadd : d + starRingEnd ℂ a * w = 1 := by dsimp [d]; ring
      rw [hdadd, norm_one] at htri
      linarith
    have hd_upper : ‖d‖ ≤ 5 / 4 := by
      have htri := norm_add_le (1 : ℂ) (-(starRingEnd ℂ a * w))
      rw [← sub_eq_add_neg, norm_one, norm_neg] at htri
      exact htri.trans (by linarith)
    have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hb_norm : ‖b‖ ≤ 4 / 5 := by
      have hre : (1 * starRingEnd ℂ (starRingEnd ℂ a * w)).re = (w * starRingEnd ℂ a).re := by
        simp only [one_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [← Complex.conj_re (a * starRingEnd ℂ w), map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_comm (starRingEnd ℂ a) w]
      have hdiff : ‖d‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
        dsimp [d]
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
          Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_one,
          ← Complex.sq_norm, ← Complex.sq_norm, hre]
        ring
      have hdiff_ge : (9 / 16 : ℝ) ≤ ‖d‖ ^ 2 - ‖w - a‖ ^ 2 := by
        rw [hdiff]
        have ha2 : (3 / 4 : ℝ) ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
        have hw2 : (3 / 4 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        nlinarith
      have hwa_sq : ‖w - a‖ ^ 2 ≤ (16 / 25 : ℝ) * ‖d‖ ^ 2 := by
        have hd_sq_le : ‖d‖ ^ 2 ≤ (25 / 16 : ℝ) := by nlinarith [norm_nonneg d]
        linarith
      have hb_sq : ‖b‖ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        rw [show b = (w - a) / d from rfl, norm_div, div_pow]
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < ‖d‖))]
        linarith
      exact le_of_sq_le_sq hb_sq (by norm_num)
    have hfactor : ∀ k : Fin 5,
        w - ξ k = (d / (1 + starRingEnd ℂ a * ω ^ (k : ℕ))) * (b - ω ^ (k : ℕ)) := by
      intro k
      have hk_norm : ‖ω ^ (k : ℕ)‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
      have hkne := (hdenom_unit (ω ^ (k : ℕ)) hk_norm).2
      apply mul_right_cancel₀ hkne
      have lhs_eq : (w - ξ k) * (1 + starRingEnd ℂ a * ω ^ (k : ℕ)) =
          w * (1 + starRingEnd ℂ a * ω ^ (k : ℕ)) - (ω ^ (k : ℕ) + a) := by
        dsimp [ξ]; rw [sub_mul, div_mul_cancel₀ _ hkne]
      have rhs_eq : ((d / (1 + starRingEnd ℂ a * ω ^ (k : ℕ))) * (b - ω ^ (k : ℕ))) *
          (1 + starRingEnd ℂ a * ω ^ (k : ℕ)) = d * b - d * ω ^ (k : ℕ) := by
        rw [mul_right_comm, div_mul_cancel₀ _ hkne]; ring
      rw [lhs_eq, rhs_eq, show d * b = w - a from mul_div_cancel₀ _ hd_ne]
      dsimp [d]
      ring
    have hprod_eq : ∏ k : Fin 5, (w - ξ k) =
        (d ^ 5 / (1 + starRingEnd ℂ a ^ 5)) * (b ^ 5 - 1) := by
      calc ∏ k : Fin 5, (w - ξ k)
          = ∏ k : Fin 5, ((d / (1 + starRingEnd ℂ a * ω ^ (k : ℕ))) * (b - ω ^ (k : ℕ))) :=
              Finset.prod_congr rfl fun k _ => hfactor k
        _ = (∏ k : Fin 5, (d / (1 + starRingEnd ℂ a * ω ^ (k : ℕ)))) *
              ∏ k : Fin 5, (b - ω ^ (k : ℕ)) := Finset.prod_mul_distrib
        _ = ((∏ _k : Fin 5, d) / ∏ k : Fin 5, (1 + starRingEnd ℂ a * ω ^ (k : ℕ))) *
              (b ^ 5 - 1) := by
              rw [Finset.prod_div_distrib, hprod1 b]
        _ = (d ^ 5 / (1 + starRingEnd ℂ a ^ 5)) * (b ^ 5 - 1) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod2 (starRingEnd ℂ a)]
    have hprod_norm : ∏ k : Fin 5, ‖w - ξ k‖ =
        (‖d‖ ^ 5 / ‖1 + starRingEnd ℂ a ^ 5‖) * ‖b ^ 5 - 1‖ := by
      rw [← Complex.norm_prod, hprod_eq, norm_mul, norm_div, norm_pow]
    have hden_pos : 0 < ‖1 + starRingEnd ℂ a ^ 5‖ := by
      have ha5 : ‖starRingEnd ℂ a ^ 5‖ ≤ 1 / 32 := by
        rw [norm_pow, Complex.norm_conj]
        calc ‖a‖ ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ (norm_nonneg a) ha 5
          _ = 1 / 32 := by norm_num
      have htri := norm_add_le (1 + starRingEnd ℂ a ^ 5) (-(starRingEnd ℂ a ^ 5))
      rw [add_neg_cancel_right, norm_one, norm_neg] at htri
      linarith
    have hden_le : ‖1 + starRingEnd ℂ a ^ 5‖ ≤ 33 / 32 := by
      have ha5 : ‖starRingEnd ℂ a ^ 5‖ ≤ 1 / 32 := by
        rw [norm_pow, Complex.norm_conj]
        calc ‖a‖ ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ (norm_nonneg a) ha 5
          _ = 1 / 32 := by norm_num
      have htri := norm_add_le (1 : ℂ) (starRingEnd ℂ a ^ 5)
      rw [norm_one] at htri
      linarith
    have hnum_ge : (2101 / 3125 : ℝ) ≤ ‖b ^ 5 - 1‖ := by
      have hb5 : ‖b ^ 5‖ ≤ 1024 / 3125 := by
        rw [norm_pow]
        calc ‖b‖ ^ 5 ≤ (4 / 5) ^ 5 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 5
          _ = 1024 / 3125 := by norm_num
      have htri := norm_add_le (1 - b ^ 5) (b ^ 5)
      rw [sub_add_cancel, norm_one, norm_sub_rev] at htri
      linarith
    have hb5_le : ‖b‖ ^ 5 ≤ 1024 / 3125 := by
      calc ‖b‖ ^ 5 ≤ (4 / 5) ^ 5 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 5
        _ = 1024 / 3125 := by norm_num
    have hkey : ‖b‖ ^ 5 ≤ ‖b ^ 5 - 1‖ / ‖1 + starRingEnd ℂ a ^ 5‖ := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [pow_nonneg (norm_nonneg b) 5, hden_le, hnum_ge, hb5_le]
    have hwa_eq : ‖w - a‖ ^ 5 = ‖d‖ ^ 5 * ‖b‖ ^ 5 := by
      rw [show b = (w - a) / d from rfl, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 5 (by linarith : ‖d‖ ≠ 0))]
    rw [hwa_eq, hprod_norm]
    calc ‖d‖ ^ 5 * ‖b‖ ^ 5
        ≤ ‖d‖ ^ 5 * (‖b ^ 5 - 1‖ / ‖1 + starRingEnd ℂ a ^ 5‖) :=
          mul_le_mul_of_nonneg_left hkey (pow_nonneg (norm_nonneg d) 5)
      _ = (‖d‖ ^ 5 / ‖1 + starRingEnd ℂ a ^ 5‖) * ‖b ^ 5 - 1‖ := by ring

/-- Zero-pushing lemma (KLR25 Lemma 15 with `ε = 1/2`, `L = 5`): every monic polynomial of degree
`n` with zeros in `closedBall 0 1` is dominated on `ball 0 (1/2)` (in 5th power) by a monic
polynomial of degree `5 * n` with all zeros on `sphere 0 1`. -/
lemma zero_push_to_circle {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ ξ : Fin (5 * n) → ℂ, (∀ j, ‖ξ j‖ = 1) ∧
      ∀ w : ℂ, ‖w‖ < 1 / 2 → ‖∏ i, (w - z i)‖ ^ 5 ≤ ‖∏ j, (w - ξ j)‖ := by
  have hper : ∀ i : Fin n, ∃ η : Fin 5 → ℂ, (∀ k, ‖η k‖ = 1) ∧
      ∀ w : ℂ, ‖w‖ < 1 / 2 → ‖w - z i‖ ^ 5 ≤ ∏ k : Fin 5, ‖w - η k‖ := by
    intro i
    by_cases hi : ‖z i‖ ≤ 1 / 2
    · exact blaschke_push_inner hi
    · have hi1 : (1 / 2 : ℝ) < ‖z i‖ := lt_of_not_ge hi
      refine ⟨fun _ => z i / (‖z i‖ : ℂ), fun _ => (radial_push_outer hi1 (hz i) (by norm_num : ‖(0 : ℂ)‖ < 1 / 2)).1, ?_⟩
      intro w hw
      have hle := (radial_push_outer hi1 (hz i) hw).2
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 5
  choose η hη_norm hη_dom using hper
  let ξ : Fin (5 * n) → ℂ := fun j => η (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
  refine ⟨ξ, fun j => hη_norm _ _, ?_⟩
  intro w hw
  rw [norm_prod, ← Finset.prod_pow]
  calc ∏ i : Fin n, ‖w - z i‖ ^ 5
      ≤ ∏ i : Fin n, ∏ k : Fin 5, ‖w - η i k‖ :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) 5) (fun i _ => hη_dom i w hw)
    _ = ∏ p : Fin 5 × Fin n, ‖w - η p.2 p.1‖ := (Fintype.prod_prod_type_right' _).symm
    _ = ∏ j : Fin (5 * n), ‖w - ξ j‖ := by
        refine Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_
        dsimp [ξ]
        rw [Equiv.symm_apply_apply]
    _ = ‖∏ j : Fin (5 * n), (w - ξ j)‖ := (norm_prod _ _).symm

/- ### Section 2: Circle polynomial logarithm and `argOsc` bound from `Re f` zeros -/

/-- Helper: for `ξ : Fin m → ℂ` on the unit circle and `‖w‖ < 1`, each `1 - w * conj (ξ j)`
lies in `Complex.slitPlane` and `Re (- ∑ j, log (1 - w * conj (ξ j))) = - Real.log ‖∏ j, (w - ξ j)‖`. -/
private lemma circle_poly_log_re {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ = 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∀ j, 1 - w * starRingEnd ℂ (ξ j) ∈ Complex.slitPlane) ∧
      (- ∑ j : Fin m, Complex.log (1 - w * starRingEnd ℂ (ξ j))).re =
        - Real.log ‖∏ j : Fin m, (w - ξ j)‖ ∧
      0 < ‖∏ j : Fin m, (w - ξ j)‖ := by
  have hslit : ∀ j, 1 - w * starRingEnd ℂ (ξ j) ∈ Complex.slitPlane := by
    intro j
    have hmul_norm : ‖w * starRingEnd ℂ (ξ j)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, hξ j, mul_one]
      exact hw
    have hre : (w * starRingEnd ℂ (ξ j)).re < 1 :=
      (Complex.re_le_norm _).trans_lt hmul_norm
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith))
  have hnorm_eq : ∀ j, ‖1 - w * starRingEnd ℂ (ξ j)‖ = ‖w - ξ j‖ := by
    intro j
    have hunit : ξ j * starRingEnd ℂ (ξ j) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hξ j]
      norm_num
    have hfac : 1 - w * starRingEnd ℂ (ξ j) = (ξ j - w) * starRingEnd ℂ (ξ j) := by
      calc 1 - w * starRingEnd ℂ (ξ j)
          = ξ j * starRingEnd ℂ (ξ j) - w * starRingEnd ℂ (ξ j) := by rw [hunit]
        _ = (ξ j - w) * starRingEnd ℂ (ξ j) := by ring
    rw [hfac, norm_mul, Complex.norm_conj, hξ j, mul_one, norm_sub_rev]
  have hpos_j : ∀ j, 0 < ‖w - ξ j‖ := by
    intro j
    rw [← hnorm_eq j]
    exact norm_pos_iff.mpr (ne_of_mem_of_not_mem (hslit j) Complex.zero_notMem_slitPlane)
  have hprod_pos : 0 < ‖∏ j : Fin m, (w - ξ j)‖ := by
    rw [Complex.norm_prod]
    exact Finset.prod_pos fun j _ => hpos_j j
  refine ⟨hslit, ?_, hprod_pos⟩
  rw [Complex.neg_re, Complex.re_sum]
  congr 1
  calc ∑ j : Fin m, (Complex.log (1 - w * starRingEnd ℂ (ξ j))).re
      = ∑ j : Fin m, Real.log ‖1 - w * starRingEnd ℂ (ξ j)‖ := by
          refine Finset.sum_congr rfl fun j _ => Complex.log_re _
    _ = ∑ j : Fin m, Real.log ‖w - ξ j‖ := by
          refine Finset.sum_congr rfl fun j _ => by rw [hnorm_eq j]
    _ = Real.log (∏ j : Fin m, ‖w - ξ j‖) := by
          symm
          exact Real.log_prod fun j _ => (hpos_j j).ne'
    _ = Real.log ‖∏ j : Fin m, (w - ξ j)‖ := by rw [Complex.norm_prod]

/-- For `ξ : Fin m → ℂ` on the unit circle (`m ≥ 1`), the explicit holomorphic logarithm
`F w = - ∑ j, Complex.log (1 - w * conj (ξ j))` is holomorphic on `ball 0 1`, vanishes at `0`,
satisfies `0 < (F w).re ↔ ‖∏ j, (w - ξ j)‖ < 1`, and is nonvanishing on `sphere 0 r` for some
`r ∈ (1/4, 1/2)`. -/
lemma circle_poly_holomorphic_log {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ = 1) :
    let F : ℂ → ℂ := fun w => - ∑ j : Fin m, Complex.log (1 - w * starRingEnd ℂ (ξ j))
    DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      F 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        0 < (F w).re ↔ ‖∏ j : Fin m, (w - ξ j)‖ < 1) ∧
      ∃ r ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∀ z ∈ Metric.sphere (0 : ℂ) 1, F ((r : ℂ) * z) ≠ 0 := by
  dsimp only
  set F : ℂ → ℂ := fun w => - ∑ j : Fin m, Complex.log (1 - w * starRingEnd ℂ (ξ j))
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hslit := (circle_poly_log_re ξ hξ hw).1
    have hterm : ∀ j : Fin m,
        DifferentiableAt ℂ (fun z : ℂ => Complex.log (1 - z * starRingEnd ℂ (ξ j))) w := by
      intro j
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z * starRingEnd ℂ (ξ j)) w :=
        (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_fun_id.mul_const _)
      exact h1.clog (hslit j)
    exact (DifferentiableAt.fun_sum fun j _ => hterm j).fun_neg.differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  have hre_iff : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (F w).re ↔ ‖∏ j : Fin m, (w - ξ j)‖ < 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨_, hre_eq, hprod_pos⟩ := circle_poly_log_re ξ hξ hw
    rw [hre_eq, neg_pos]
    exact Real.log_neg_iff hprod_pos
  refine ⟨hdiff, hF0, hre_iff, ?_⟩
  have hnonconst : ∃ w ∈ Metric.ball (0 : ℂ) 1, F w ≠ 0 := by
    let j0 : Fin m := ⟨0, hm⟩
    let ε : ℝ := 1 / (2 : ℝ) ^ m
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 2 := by
      dsimp [ε]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2m
    let w : ℂ := ((1 - ε : ℝ) : ℂ) * ξ j0
    have hw_norm : ‖w‖ = 1 - ε := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hξ j0, mul_one]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]
      linarith
    have hw_j0 : ‖w - ξ j0‖ = ε := by
      have hsub : w - ξ j0 = ((-ε : ℝ) : ℂ) * ξ j0 := by
        dsimp [w]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hε_pos.le,
        hξ j0, mul_one]
    have hprod_lt : ‖∏ j : Fin m, (w - ξ j)‖ < 1 := by
      rw [Complex.norm_prod, ← Finset.mul_prod_erase Finset.univ (fun j => ‖w - ξ j‖) (Finset.mem_univ j0),
        hw_j0]
      have hle_two : ∀ j ∈ Finset.univ.erase j0, ‖w - ξ j‖ ≤ (2 : ℝ) := by
        intro j _
        calc ‖w - ξ j‖ ≤ ‖w‖ + ‖ξ j‖ := norm_sub_le w (ξ j)
          _ = (1 - ε) + 1 := by rw [hw_norm, hξ j]
          _ ≤ 2 := by linarith
      have hprod_erase : ∏ j ∈ Finset.univ.erase j0, ‖w - ξ j‖ ≤ (2 : ℝ) ^ (m - 1) := by
        calc ∏ j ∈ Finset.univ.erase j0, ‖w - ξ j‖
            ≤ ∏ _j ∈ Finset.univ.erase j0, (2 : ℝ) :=
              Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) hle_two
          _ = (2 : ℝ) ^ (Finset.univ.erase j0).card := Finset.prod_const _
          _ = (2 : ℝ) ^ (m - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      calc ε * ∏ j ∈ Finset.univ.erase j0, ‖w - ξ j‖
          ≤ ε * (2 : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_left hprod_erase hε_pos.le
        _ = (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m - 1) := rfl
        _ = 1 / 2 := by rw [hpow]; field_simp
        _ < 1 := by norm_num
    have hre_pos : 0 < (F w).re := (hre_iff w hw_ball).mpr hprod_lt
    refine ⟨w, hw_ball, fun h0 => ?_⟩
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  let S : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) (1 / 2) | F w = 0}
  have hS_fin : S.Finite := by
    by_contra hS_inf
    have hS_sub : S ⊆ Metric.closedBall (0 : ℂ) (1 / 2) := fun _ hw => hw.1
    obtain ⟨z₀, hz₀_cb, hz₀_acc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hS_inf (isCompact_closedBall 0 (1 / 2)) hS_sub
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz₀_cb
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, F z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hz => hz.2
    have hanalytic : AnalyticOnNhd ℂ F (Metric.ball 0 1) :=
      hdiff.analyticOnNhd Metric.isOpen_ball
    have heq_zero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hanalytic Metric.isPreconnected_ball hz₀_ball hfreq
    rcases hnonconst with ⟨w, hw_ball, hw_ne⟩
    exact hw_ne (heq_zero hw_ball)
  have hdiff_nonempty : (Set.Ioo (1 / 4 : ℝ) (1 / 2) \ (norm '' S)).Nonempty :=
    ((Set.Ioo_infinite (by norm_num : (1 / 4 : ℝ) < 1 / 2)).sdiff (hS_fin.image norm)).nonempty
  rcases hdiff_nonempty with ⟨r, hr_mem, hr_nmem⟩
  refine ⟨r, hr_mem, fun z hz hFz => ?_⟩
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hrz_norm : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr_mem.1]), hz, mul_one]
  have hrz_cb : (r : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, hrz_norm]
    exact hr_mem.2.le
  exact hr_nmem ⟨(r : ℂ) * z, ⟨hrz_cb, hFz⟩, hrz_norm⟩

/-- For `ξ : Fin m → ℂ` on the unit circle (`m ≥ 1`) and `r ∈ (0, 1)`, the real part of
`z ↦ - ∑ j, Complex.log (1 - (r * z) * conj (ξ j))` vanishes at most `2 * m` times on
`sphere 0 1`. -/
lemma circle_poly_re_zero_count {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ Z : Finset ℂ, Z.card ≤ 2 * m ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        (- ∑ j : Fin m, Complex.log (1 - ((r : ℂ) * z) * starRingEnd ℂ (ξ j))).re = 0 →
        z ∈ Z := by
  let P : Polynomial ℂ :=
    (∏ j : Fin m, (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C (ξ j))) *
      (∏ j : Fin m, (Polynomial.C (r : ℂ) - Polynomial.C (starRingEnd ℂ (ξ j)) * Polynomial.X)) -
      Polynomial.X ^ m
  have hP_eval0 : P.eval 0 ≠ 0 := by
    have hm0 : m ≠ 0 := by omega
    have hev : P.eval 0 = (∏ j : Fin m, (-ξ j)) * (∏ _j : Fin m, (r : ℂ)) := by
      simp [P, Polynomial.eval_prod, zero_pow hm0]
    have hnorm : ‖P.eval 0‖ = r ^ m := by
      rw [hev, norm_mul, Complex.norm_prod, Complex.norm_prod]
      have h1 : ∏ j : Fin m, ‖-ξ j‖ = 1 := by
        simp [norm_neg, hξ]
      have h2 : ∏ _j : Fin m, ‖(r : ℂ)‖ = r ^ m := by
        simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [h1, h2, one_mul]
    exact norm_ne_zero_iff.mp (by rw [hnorm]; exact pow_ne_zero m hr0.ne')
  have hP_ne : P ≠ 0 := fun h0 => hP_eval0 (by simp [h0])
  have hP_deg : P.natDegree ≤ 2 * m := by
    have hd1 : (∏ j : Fin m, (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C (ξ j))).natDegree ≤ m := by
      calc (∏ j : Fin m, (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C (ξ j))).natDegree
          ≤ ∑ j : Fin m, (Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C (ξ j)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j : Fin m, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
        _ = m := by simp
    have hd2 : (∏ j : Fin m, (Polynomial.C (r : ℂ) - Polynomial.C (starRingEnd ℂ (ξ j)) * Polynomial.X)).natDegree ≤ m := by
      calc (∏ j : Fin m, (Polynomial.C (r : ℂ) - Polynomial.C (starRingEnd ℂ (ξ j)) * Polynomial.X)).natDegree
          ≤ ∑ j : Fin m, (Polynomial.C (r : ℂ) - Polynomial.C (starRingEnd ℂ (ξ j)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j : Fin m, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact (Polynomial.natDegree_sub_le _ _).trans
              (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
        _ = m := by simp
    have hdm : (Polynomial.X ^ m : Polynomial ℂ).natDegree ≤ 2 * m := by
      rw [Polynomial.natDegree_X_pow]
      omega
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by omega)) hdm)
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 * m := hP_deg
  · intro z hz hre0
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz, mul_one]
      exact hr1
    obtain ⟨_, hre_eq, hprod_pos⟩ := circle_poly_log_re ξ hξ hrz_norm
    rw [hre_eq, neg_eq_zero] at hre0
    have hprod_norm : ‖∏ j : Fin m, ((r : ℂ) * z - ξ j)‖ = 1 := by
      rcases Real.log_eq_zero.mp hre0 with h | h | h
      · exact absurd h hprod_pos.ne'
      · exact h
      · linarith
    have hprod_mul_conj :
        (∏ j : Fin m, ((r : ℂ) * z - ξ j)) * starRingEnd ℂ (∏ j : Fin m, ((r : ℂ) * z - ξ j)) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hprod_norm]
      norm_num
    have hz_conj : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hz]
      norm_num
    have hconj_prod :
        z ^ m * starRingEnd ℂ (∏ j : Fin m, ((r : ℂ) * z - ξ j)) =
          ∏ j : Fin m, ((r : ℂ) - starRingEnd ℂ (ξ j) * z) := by
      rw [map_prod]
      calc z ^ m * ∏ j : Fin m, starRingEnd ℂ ((r : ℂ) * z - ξ j)
          = (∏ _j : Fin m, z) * ∏ j : Fin m, ((r : ℂ) * starRingEnd ℂ z - starRingEnd ℂ (ξ j)) := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                map_sub, map_mul, Complex.conj_ofReal]
        _ = ∏ j : Fin m, (z * ((r : ℂ) * starRingEnd ℂ z - starRingEnd ℂ (ξ j))) :=
              Finset.prod_mul_distrib.symm
        _ = ∏ j : Fin m, ((r : ℂ) - starRingEnd ℂ (ξ j) * z) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              calc z * ((r : ℂ) * starRingEnd ℂ z - starRingEnd ℂ (ξ j))
                  = (r : ℂ) * (z * starRingEnd ℂ z) - starRingEnd ℂ (ξ j) * z := by ring
                _ = (r : ℂ) - starRingEnd ℂ (ξ j) * z := by rw [hz_conj, mul_one]
    have heval_z : P.eval z = 0 := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      calc (∏ j : Fin m, ((r : ℂ) * z - ξ j)) * (∏ j : Fin m, ((r : ℂ) - starRingEnd ℂ (ξ j) * z)) - z ^ m
          = (∏ j : Fin m, ((r : ℂ) * z - ξ j)) *
              (z ^ m * starRingEnd ℂ (∏ j : Fin m, ((r : ℂ) * z - ξ j))) - z ^ m := by
              rw [← hconj_prod]
        _ = z ^ m * ((∏ j : Fin m, ((r : ℂ) * z - ξ j)) *
              starRingEnd ℂ (∏ j : Fin m, ((r : ℂ) * z - ξ j)) - 1) := by ring
        _ = 0 := by rw [hprod_mul_conj, sub_self, mul_zero]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact heval_z

/-- Smooth global argument lift along `θ ↦ r * exp (i θ)` for a holomorphic function `f`
nonvanishing on `sphere 0 r`. -/
lemma exists_smooth_arg_on_circle {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) r, f z ≠ 0) :
    ∃ φ : ℝ → ℝ,
      (∀ θ : ℝ, HasDerivAt φ
        (((deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) /
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) θ) ∧
      (∀ a b : ℝ, φ b - φ a = argChange f r a b) ∧
      (∀ θ : ℝ, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℂ) *
          Complex.exp ((φ θ : ℂ) * Complex.I)) := by
  let γ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun θ => (deriv f (γ θ) * (γ θ * Complex.I)) / f (γ θ)
  have hγ_sphere : ∀ θ : ℝ, γ θ ∈ Metric.sphere (0 : ℂ) r := by
    intro θ
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [γ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hγ_ball : ∀ θ : ℝ, γ θ ∈ Metric.ball (0 : ℂ) R := by
    intro θ
    have hsp := hγ_sphere θ
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    rw [Metric.mem_ball, dist_zero_right, hsp]
    exact hrR
  have hfγ_ne : ∀ θ : ℝ, f (γ θ) ≠ 0 := fun θ => hfnz (γ θ) (hγ_sphere θ)
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ θ * Complex.I) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h1.cexp
    have h3 : HasDerivAt γ ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      h2.const_mul (r : ℂ)
    rwa [← mul_assoc] at h3
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hγ_deriv θ).continuousAt
  have hderiv_contOn : ContinuousOn (deriv f) (Metric.ball 0 R) :=
    (hf.deriv Metric.isOpen_ball).continuousOn
  have h_cont : Continuous h := by
    have h1 : Continuous (fun θ => deriv f (γ θ)) :=
      hderiv_contOn.comp_continuous hγ_cont hγ_ball
    have h2 : Continuous (fun θ => f (γ θ)) :=
      hf.continuousOn.comp_continuous hγ_cont hγ_ball
    exact ((h1.mul (hγ_cont.mul continuous_const)).div h2 hfγ_ne)
  let ψ : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, h t
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ (h θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right
      (h_cont.intervalIntegrable 0 θ)
      (h_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
      h_cont.continuousAt
  let g : ℝ → ℂ := fun θ => f (γ θ) * Complex.exp (-ψ θ)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g 0 θ := by
    intro θ
    have hf_at : HasDerivAt f (deriv f (γ θ)) (γ θ) :=
      hf.hasDerivAt (Metric.isOpen_ball.mem_nhds (hγ_ball θ))
    have hfγ_at : HasDerivAt (fun t : ℝ => f (γ t)) (deriv f (γ θ) * (γ θ * Complex.I)) θ := by
      have hcomp := hf_at.scomp θ (hγ_deriv θ)
      rwa [smul_eq_mul, mul_comm] at hcomp
    have hexp_at : HasDerivAt (fun t : ℝ => Complex.exp (-ψ t))
        (Complex.exp (-ψ θ) * (-h θ)) θ := (hψ_deriv θ).neg.cexp
    have hmul := hfγ_at.mul hexp_at
    have hzero : (deriv f (γ θ) * (γ θ * Complex.I)) * Complex.exp (-ψ θ) +
        f (γ θ) * (Complex.exp (-ψ θ) * (-h θ)) = 0 := by
      dsimp [h]
      have hne := hfγ_ne θ
      field_simp
      ring
    rwa [hzero] at hmul
  have hg_const : ∀ θ : ℝ, g θ = g 0 := fun θ =>
    is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
      (fun t => (hg_deriv t).deriv) θ 0
  have hf_exp : ∀ θ : ℝ, f (γ θ) = f (γ 0) * Complex.exp (ψ θ) := by
    intro θ
    have hEq := hg_const θ
    have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
    dsimp [g] at hEq
    rw [hψ0, neg_zero, Complex.exp_zero, mul_one] at hEq
    calc f (γ θ) = (f (γ θ) * Complex.exp (-ψ θ)) * Complex.exp (ψ θ) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f (γ 0) * Complex.exp (ψ θ) := by rw [hEq]
  let φ : ℝ → ℝ := fun θ => (f (γ 0)).arg + (ψ θ).im
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro θ
    have him : HasDerivAt (fun t => (ψ t).im) (h θ).im θ := by
      simpa only [Function.comp_def, Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ)
    simpa [φ] using him.const_add (f (γ 0)).arg
  · intro a b
    have hsub : ψ b - ψ a = ∫ t in a..b, h t :=
      intervalIntegral.integral_interval_sub_left
        (h_cont.intervalIntegrable 0 b) (h_cont.intervalIntegrable 0 a)
    have him_comm : (∫ t in a..b, h t).im = ∫ t in a..b, (h t).im := by
      simpa [Complex.imCLM_apply] using
        (Complex.imCLM.intervalIntegral_comp_comm (h_cont.intervalIntegrable a b)
          (μ := MeasureTheory.volume)).symm
    calc φ b - φ a = (ψ b - ψ a).im := by dsimp [φ]; ring
      _ = ∫ t in a..b, (h t).im := by rw [hsub, him_comm]
      _ = argChange f r a b := rfl
  · intro θ
    have hexp_split : Complex.exp (ψ θ) =
        ((Real.exp (ψ θ).re : ℝ) : ℂ) * Complex.exp (((ψ θ).im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im (ψ θ)]
      rw [Complex.exp_add, Complex.ofReal_exp]
    have h0_split : f (γ 0) = (‖f (γ 0)‖ : ℂ) * Complex.exp (((f (γ 0)).arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (f (γ 0))).symm
    have hmul_eq : f (γ θ) =
        ((‖f (γ 0)‖ * Real.exp (ψ θ).re : ℝ) : ℂ) * Complex.exp ((φ θ : ℂ) * Complex.I) := by
      calc f (γ θ) = f (γ 0) * Complex.exp (ψ θ) := hf_exp θ
        _ = ((‖f (γ 0)‖ : ℂ) * Complex.exp (((f (γ 0)).arg : ℂ) * Complex.I)) *
              (((Real.exp (ψ θ).re : ℝ) : ℂ) * Complex.exp (((ψ θ).im : ℂ) * Complex.I)) := by
              conv_lhs => rw [h0_split, hexp_split]
        _ = ((‖f (γ 0)‖ * Real.exp (ψ θ).re : ℝ) : ℂ) *
              (Complex.exp (((f (γ 0)).arg : ℂ) * Complex.I) *
                Complex.exp (((ψ θ).im : ℂ) * Complex.I)) := by
              push_cast; ring
        _ = ((‖f (γ 0)‖ * Real.exp (ψ θ).re : ℝ) : ℂ) *
              Complex.exp ((φ θ : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              dsimp [φ]
              push_cast; ring
    have hnorm_eq : ‖f (γ θ)‖ = ‖f (γ 0)‖ * Real.exp (ψ θ).re := by
      rw [hmul_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← hnorm_eq] at hmul_eq
    exact hmul_eq

/-- If `Re f` has at most `Z.card` zeros on `sphere 0 1`, then `argOsc f 1 ≤ π * (Z.card + 1)`. -/
lemma argOsc_le_of_re_zeros {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (f z).re = 0 → z ∈ Z) :
    argOsc f 1 ≤ Real.pi * ((Z.card : ℝ) + 1) := by
  obtain ⟨φ, hφ_deriv, hφ_arg, hφ_exp⟩ :=
    exists_smooth_arg_on_circle (by norm_num : (0 : ℝ) < 1) hR hf hfnz
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun θ => (hφ_deriv θ).continuousAt
  have hbound : ∀ a b : ℝ, a ≤ b → b ≤ a + 2 * Real.pi →
      φ b - φ a ≤ Real.pi * ((Z.card : ℝ) + 1) := by
    intro a b hab hba
    by_contra hgt
    push Not at hgt
    let k₀ : ℤ := ⌊(φ a - Real.pi / 2) / Real.pi⌋ + 1
    let y : Fin (Z.card + 1) → ℝ := fun j => Real.pi / 2 + ((k₀ : ℝ) + (j : ℕ)) * Real.pi
    have hy_gt : ∀ j : Fin (Z.card + 1), φ a < y j := by
      intro j
      have hk : (φ a - Real.pi / 2) / Real.pi < (k₀ : ℝ) := by
        dsimp [k₀]
        push_cast
        exact Int.lt_floor_add_one _
      have hkj : (φ a - Real.pi / 2) / Real.pi < (k₀ : ℝ) + (j : ℕ) :=
        hk.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hmul := (div_lt_iff₀ Real.pi_pos).mp hkj
      dsimp [y]
      linarith
    have hy_lt : ∀ j : Fin (Z.card + 1), y j < φ b := by
      intro j
      have hk : (k₀ : ℝ) ≤ (φ a - Real.pi / 2) / Real.pi + 1 := by
        dsimp [k₀]
        push_cast
        linarith [Int.floor_le ((φ a - Real.pi / 2) / Real.pi)]
      have hj : ((j : ℕ) : ℝ) ≤ (Z.card : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hkj : (k₀ : ℝ) + (j : ℕ) ≤ (φ a - Real.pi / 2) / Real.pi + ((Z.card : ℝ) + 1) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hkj Real.pi_pos.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hmul
      dsimp [y]
      linarith
    have hex_θ : ∀ j : Fin (Z.card + 1), ∃ θ ∈ Set.Ioo a b, φ θ = y j := by
      intro j
      exact intermediate_value_Ioo hab hφ_cont.continuousOn ⟨hy_gt j, hy_lt j⟩
    choose θ hθ_mem hθ_eq using hex_θ
    let g : Fin (Z.card + 1) → ℂ := fun j => Complex.exp ((θ j : ℂ) * Complex.I)
    have hg_mem : ∀ j : Fin (Z.card + 1), g j ∈ Z := by
      intro j
      have hsp : g j ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact Complex.norm_exp_ofReal_mul_I _
      refine hZ (g j) hsp ?_
      have hfg := hφ_exp (θ j)
      simp only [Complex.ofReal_one, one_mul] at hfg
      rw [hfg, hθ_eq j, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hcos : Real.cos (y j) = 0 := by
        have hy_eq : y j = Real.pi / 2 + ((k₀ + (j : ℤ) : ℤ) : ℝ) * Real.pi := by
          dsimp [y]; push_cast; ring
        rw [hy_eq, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
      rw [hcos, mul_zero]
    have hg_inj : Function.Injective g := by
      intro i j hij
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
      have him : θ i = θ j + (n : ℝ) * (2 * Real.pi) := by
        have := congr_arg Complex.im hn
        simpa using this
      have hdiff_abs : |θ i - θ j| < 2 * Real.pi := by
        have hi := hθ_mem i
        have hj := hθ_mem j
        rw [Set.mem_Ioo] at hi hj
        rw [abs_lt]
        constructor <;> linarith
      have hn0 : n = 0 := by
        rw [him, add_sub_cancel_left, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff_abs
        have hn_lt : |(n : ℝ)| < 1 := by
          nlinarith [Real.pi_pos]
        have hn_int : |n| < 1 := by exact_mod_cast hn_lt
        exact Int.abs_lt_one_iff.mp hn_int
      have hθ_eq_ij : θ i = θ j := by rw [him, hn0]; simp
      have hy_eq : y i = y j := by rw [← hθ_eq i, ← hθ_eq j, hθ_eq_ij]
      have hij_nat : (i : ℝ) = (j : ℝ) := by
        dsimp [y] at hy_eq
        have hmul_eq : ((k₀ : ℝ) + (i : ℕ)) * Real.pi = ((k₀ : ℝ) + (j : ℕ)) * Real.pi := by
          linarith
        have := mul_right_cancel₀ Real.pi_pos.ne' hmul_eq
        linarith
      exact Fin.ext (by exact_mod_cast hij_nat)
    let gZ : Fin (Z.card + 1) → ↥Z := fun j => ⟨g j, hg_mem j⟩
    have hgZ_inj : Function.Injective gZ := fun i j h => hg_inj (congr_arg Subtype.val h)
    have hcard := Fintype.card_le_of_injective gZ hgZ_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  have hS_ne : {x : ℝ | ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * Real.pi ∧ x = argChange f 1 a b}.Nonempty := by
    refine ⟨argChange f 1 0 0, 0, 0, le_rfl, by linarith [Real.pi_pos], rfl⟩
  refine csSup_le hS_ne ?_
  rintro x ⟨a, b, hab, hba, rfl⟩
  rw [← hφ_arg a b]
  exact hbound a b hab hba

/- ### Section 3: Holomorphic factorization, Argument Principle, and Cauchy gradient bound -/

/-- Every nonvanishing holomorphic function on an open ball `ball 0 R` admits a holomorphic
logarithm on `ball 0 R`. -/
lemma exists_holomorphic_log_on_ball {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hhnz : ∀ z ∈ Metric.ball (0 : ℂ) R, h z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (g z) = h z := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) R) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) R) :=
      (convex_ball (0 : ℂ) R).contractibleSpace (Metric.nonempty_ball.mpr hR)
    exact SimplyConnectedSpace.ofContractible _
  have h0nmem : (0 : ℂ) ∉ h '' Metric.ball (0 : ℂ) R := by
    rintro ⟨z, hz, hz0⟩
    exact hhnz z hz hz0
  obtain ⟨g, hg_cont, hg_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball hh.continuousOn h0nmem
  refine ⟨g, ?_, fun z hz => hg_exp hz⟩
  intro z₀ hz₀
  have hball_nhds : Metric.ball (0 : ℂ) R ∈ nhds z₀ := Metric.isOpen_ball.mem_nhds hz₀
  have hg_at : ContinuousAt g z₀ := hg_cont.continuousAt hball_nhds
  have him_cont : ContinuousAt (fun z => (g z - g z₀).im) z₀ :=
    Complex.continuous_im.continuousAt.comp (hg_at.sub continuousAt_const)
  have him_ev : ∀ᶠ z in nhds z₀, |(g z - g z₀).im| < Real.pi :=
    him_cont.abs.eventually_lt continuousAt_const (by simp [Real.pi_pos])
  have hev_eq : ∀ᶠ z in nhds z₀, g z = g z₀ + Complex.log (h z / h z₀) := by
    filter_upwards [hball_nhds, him_ev] with z hz hlt
    have hgz : Complex.exp (g z) = h z := hg_exp hz
    have hgz₀ : Complex.exp (g z₀) = h z₀ := hg_exp hz₀
    have hexp : Complex.exp (g z - g z₀) = h z / h z₀ := by
      rw [Complex.exp_sub, hgz, hgz₀]
    have hlog : Complex.log (h z / h z₀) = g z - g z₀ := by
      rw [← hexp]
      exact Complex.log_exp (abs_lt.mp hlt).1 (abs_lt.mp hlt).2.le
    rw [hlog]
    ring
  have hdiff_rhs : DifferentiableAt ℂ (fun z => g z₀ + Complex.log (h z / h z₀)) z₀ := by
    have hh_at : DifferentiableAt ℂ h z₀ := hh.differentiableAt hball_nhds
    have hdiv : DifferentiableAt ℂ (fun z => h z / h z₀) z₀ := hh_at.div_const (h z₀)
    have hslit : h z₀ / h z₀ ∈ Complex.slitPlane := by
      rw [div_self (hhnz z₀ hz₀)]
      exact Complex.one_mem_slitPlane
    exact (hdiv.clog hslit).const_add (g z₀)
  exact (hdiff_rhs.congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Factorization of a holomorphic function `f` on `ball 0 R` (`R > 1`) nonvanishing on
`sphere 0 1`: on a slightly smaller ball `ball 0 R'` (`1 < R' < R`), `f` factors as
`exp (g z) * ∏_{ζ ∈ s} (z - ζ)` with `s ⊂ ball 0 1` and `g` holomorphic on `ball 0 R'`. -/
lemma holomorphic_factorization_on_ball {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0) :
    ∃ R' ∈ Set.Ioo 1 R, ∃ s : Multiset ℂ, ∃ g : ℂ → ℂ,
      (∀ ζ ∈ s, ‖ζ‖ < 1) ∧
      DifferentiableOn ℂ g (Metric.ball 0 R') ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R', f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod := by
  let U : Set ℂ := {z ∈ Metric.ball (0 : ℂ) R | f z ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_ball, hfz⟩
    have hcont : ContinuousAt f z := hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz_ball)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball) (hcont.eventually_ne hfz)
  have hsp_sub : Metric.sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    refine ⟨?_, hfnz z hz⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, hz]
    exact hR
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU_open hsp_sub
  let ε : ℝ := min (δ / 2) ((R - 1) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hR))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_lt_R : 1 + ε < R := by
    have h1 : ε ≤ (R - 1) / 2 := min_le_right _ _
    linarith
  let R' : ℝ := 1 + ε
  have hR'_mem : R' ∈ Set.Ioo 1 R := ⟨by linarith, hε_lt_R⟩
  have hzero_lt : ∀ z ∈ Metric.ball (0 : ℂ) R', f z = 0 → ‖z‖ < 1 := by
    intro z hz hfz
    by_contra hge
    have h1le : 1 ≤ ‖z‖ := le_of_not_gt hge
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : ℂ := z / (‖z‖ : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    have hw_sp : w ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hw_norm
    have hzw_dist : dist z w < δ := by
      rw [dist_eq_norm]
      have hsub : z - w = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        push_cast
        field_simp
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr h1le) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hlt : ‖z‖ - 1 < ε := by linarith
      exact hlt.trans hε_lt_δ
    have hz_thick : z ∈ Metric.thickening δ (Metric.sphere (0 : ℂ) 1) :=
      Metric.mem_thickening_iff.mpr ⟨w, hw_sp, hzw_dist⟩
    exact (hthick hz_thick).2 hfz
  let Z : Set ℂ := {ζ ∈ Metric.ball (0 : ℂ) R' | f ζ = 0}
  have hZ_sub : Z ⊆ Metric.closedBall (0 : ℂ) 1 := fun ζ hζ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hzero_lt ζ hζ.1 hζ.2).le
  have hanalytic : AnalyticOnNhd ℂ f (Metric.ball 0 R) :=
    hf.analyticOnNhd Metric.isOpen_ball
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hR
  have hf1_ne : f 1 ≠ 0 := hfnz 1 (by simp)
  have hZ_fin : Z.Finite := by
    by_contra hZ_inf
    obtain ⟨z₀, hz₀_cb, hz₀_acc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf (isCompact_closedBall 0 1) hZ_sub
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz₀_cb
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hz => hz.2
    have heq0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hanalytic Metric.isPreconnected_ball hz₀_ball hfreq
    exact hf1_ne (heq0 h1_ball)
  let Z_fin : Finset ℂ := hZ_fin.toFinset
  have hZ_fin_iff : ∀ ζ : ℂ, ζ ∈ Z_fin ↔ ζ ∈ Metric.ball (0 : ℂ) R' ∧ f ζ = 0 := by
    intro ζ
    simp [Z_fin, Z]
  have horder : ∀ ζ : ↥Z_fin, ∃ (m : ℕ) (q : ℂ → ℂ),
      AnalyticAt ℂ q ζ.1 ∧ q ζ.1 ≠ 0 ∧ ∀ᶠ z in nhds ζ.1, f z = (z - ζ.1) ^ m * q z := by
    intro ζ
    have hζ_mem := (hZ_fin_iff ζ.1).mp ζ.2
    have hζ_ball : ζ.1 ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right] at hζ_mem ⊢
      linarith [hζ_mem.1]
    have hfan : AnalyticAt ℂ f ζ.1 := hanalytic ζ.1 hζ_ball
    have hnot0 : ¬ ∀ᶠ z in nhds ζ.1, f z = 0 := by
      intro hev0
      have hfreq : ∃ᶠ z in nhdsWithin ζ.1 {ζ.1}ᶜ, f z = 0 :=
        (hev0.filter_mono nhdsWithin_le_nhds).frequently
      have heq0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hanalytic Metric.isPreconnected_ball hζ_ball hfreq
      exact hf1_ne (heq0 h1_ball)
    simpa [smul_eq_mul] using
      (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hfan).mpr hnot0
  choose m q hq_an hq_nz hq_eq using horder
  let s : Multiset ℂ := ∑ ζ ∈ Z_fin.attach, Multiset.replicate (m ζ) (ζ : ℂ)
  have hs_norm : ∀ ζ ∈ s, ‖ζ‖ < 1 := by
    intro ζ hζ
    dsimp only [s] at hζ
    have hmem : ∃ η ∈ Z_fin.attach, ζ ∈ Multiset.replicate (m η) (η : ℂ) := by
      clear hq_an hq_nz hq_eq
      generalize hT : Z_fin.attach = T at hζ
      clear hT
      induction T using Finset.induction_on with
      | empty => simp at hζ
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add] at hζ
        rcases hζ with hζ | hζ
        · exact ⟨a, Finset.mem_insert_self a t, hζ⟩
        · obtain ⟨η, hη, hη'⟩ := ih hζ
          exact ⟨η, Finset.mem_insert_of_mem hη, hη'⟩
    obtain ⟨η, _, hη⟩ := hmem
    rw [Multiset.mem_replicate] at hη
    rw [hη.2]
    have hη_mem := (hZ_fin_iff η.1).mp η.2
    exact hzero_lt η.1 hη_mem.1 hη_mem.2
  let P : ℂ → ℂ := fun z => (s.map (fun ζ => z - ζ)).prod
  have hP_eq : ∀ z : ℂ, P z = ∏ ζ ∈ Z_fin.attach, (z - (ζ : ℂ)) ^ m ζ := by
    intro z
    dsimp [P, s]
    induction Z_fin.attach using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_insert ha, ih]
  have hP_an : ∀ z : ℂ, AnalyticAt ℂ P z := by
    have hP_fun : P = fun z => ∏ ζ ∈ Z_fin.attach, (z - (ζ : ℂ)) ^ m ζ := funext hP_eq
    rw [hP_fun]
    intro z
    convert Finset.analyticAt_prod Z_fin.attach fun ζ _ =>
      show AnalyticAt ℂ (fun w => (w - (ζ : ℂ)) ^ m ζ) z from
        (analyticAt_id.sub analyticAt_const).pow (m ζ) using 1
    funext w
    simp
  have hlocal_u : ∀ z₀ ∈ Metric.ball (0 : ℂ) R', ∃ u : ℂ → ℂ,
      AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧ ∀ᶠ z in nhds z₀, f z = u z * P z := by
    intro z₀ hz₀
    have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
      linarith
    by_cases hz₀_Z : z₀ ∈ Z_fin
    · let z₀' : ↥Z_fin := ⟨z₀, hz₀_Z⟩
      let P' : ℂ → ℂ := fun z => ∏ ζ ∈ Z_fin.attach.erase z₀', (z - (ζ : ℂ)) ^ m ζ
      have hP'_an : AnalyticAt ℂ P' z₀ := by
        convert Finset.analyticAt_prod (Z_fin.attach.erase z₀') fun ζ _ =>
          show AnalyticAt ℂ (fun w => (w - (ζ : ℂ)) ^ m ζ) z₀ from
            (analyticAt_id.sub analyticAt_const).pow (m ζ) using 1
        funext w
        dsimp [P']
        simp
      have hP'_nz : P' z₀ ≠ 0 := by
        dsimp [P']
        refine Finset.prod_ne_zero_iff.mpr fun ζ hζ => ?_
        have hne : ζ ≠ z₀' := Finset.ne_of_mem_erase hζ
        have hne_val : (ζ : ℂ) ≠ z₀ := fun h => hne (Subtype.ext h)
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne_val))
      have hP_factor : ∀ z : ℂ, P z = (z - z₀) ^ m z₀' * P' z := by
        intro z
        rw [hP_eq z]
        exact (Finset.mul_prod_erase Z_fin.attach (fun ζ => (z - (ζ : ℂ)) ^ m ζ)
          (Finset.mem_attach Z_fin z₀')).symm
      let u : ℂ → ℂ := fun z => q z₀' z / P' z
      refine ⟨u, (hq_an z₀').div hP'_an hP'_nz, div_ne_zero (hq_nz z₀') hP'_nz, ?_⟩
      filter_upwards [hq_eq z₀', hP'_an.continuousAt.eventually_ne hP'_nz] with z hfz hP'z
      rw [hfz, hP_factor z]
      dsimp [u, z₀']
      field_simp
    · have hf_nz : f z₀ ≠ 0 := fun h => hz₀_Z ((hZ_fin_iff z₀).mpr ⟨hz₀, h⟩)
      have hP_nz : P z₀ ≠ 0 := by
        rw [hP_eq z₀, Finset.prod_ne_zero_iff]
        intro ζ _
        have hne : z₀ ≠ (ζ : ℂ) := fun h => hz₀_Z (h ▸ ζ.2)
        exact pow_ne_zero _ (sub_ne_zero.mpr hne)
      let u : ℂ → ℂ := fun z => f z / P z
      refine ⟨u, (hanalytic z₀ hz₀_R).div (hP_an z₀) hP_nz, div_ne_zero hf_nz hP_nz, ?_⟩
      filter_upwards [(hP_an z₀).continuousAt.eventually_ne hP_nz] with z hPz
      dsimp [u]
      rw [div_mul_cancel₀ _ hPz]
  let h : ℂ → ℂ := fun z => Filter.limUnder (nhdsWithin z {z}ᶜ) (fun w => f w / P w)
  have hh_props : DifferentiableOn ℂ h (Metric.ball 0 R') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R', h z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R', f z = h z * P z) := by
    have hlocal : ∀ z₀ ∈ Metric.ball (0 : ℂ) R',
        (∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧ f z₀ = u z₀ * P z₀ ∧
          ∀ᶠ z in nhds z₀, h z = u z) := by
      intro z₀ hz₀
      obtain ⟨u, hu_an, hu_nz, hu_eq⟩ := hlocal_u z₀ hz₀
      have hZ_avoid : ∀ᶠ z in nhds z₀, ∀ ζ ∈ Z_fin, ζ ≠ z₀ → z ≠ ζ := by
        rw [Filter.eventually_all_finset]
        intro ζ _
        by_cases hζ0 : ζ = z₀
        · exact Filter.Eventually.of_forall fun _ h => absurd hζ0 h
        · exact (eventually_ne_nhds (Ne.symm hζ0)).mono fun _ hz _ => hz
      have hV_mem : {z | f z = u z * P z ∧ ContinuousAt u z ∧
          ∀ ζ ∈ Z_fin, ζ ≠ z₀ → z ≠ ζ} ∈ nhds z₀ :=
        Filter.inter_mem hu_eq (Filter.inter_mem hu_an.eventually_continuousAt hZ_avoid)
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
      refine ⟨u, hu_an, hu_nz, hu_eq.self_of_nhds, ?_⟩
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hρ_pos) ?_
      intro z hz_ball
      have hball_nhds : Metric.ball z₀ ρ ∈ nhds z := Metric.isOpen_ball.mem_nhds hz_ball
      have hne_z₀ : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ≠ z₀ := by
        by_cases hzz₀ : z = z₀
        · subst hzz₀; exact eventually_mem_nhdsWithin
        · exact (eventually_ne_nhds hzz₀).filter_mono nhdsWithin_le_nhds
      have hev_div : ∀ᶠ w in nhdsWithin z {z}ᶜ, f w / P w = u w := by
        have hw_ball : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ∈ Metric.ball z₀ ρ :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds hball_nhds
        filter_upwards [hw_ball, hne_z₀] with w hw_b hw_nez₀
        have hwV := hρ_sub hw_b
        have hPw_nz : P w ≠ 0 := by
          rw [hP_eq w, Finset.prod_ne_zero_iff]
          intro ζ _
          have hne_wζ : w ≠ (ζ : ℂ) := by
            by_cases hζ0 : (ζ : ℂ) = z₀
            · rw [hζ0]; exact hw_nez₀
            · exact hwV.2.2 ζ.1 ζ.2 hζ0
          exact pow_ne_zero _ (sub_ne_zero.mpr hne_wζ)
        rw [hwV.1, mul_div_cancel_right₀ _ hPw_nz]
      have hu_cont : ContinuousAt u z := (hρ_sub hz_ball).2.1
      have htend : Filter.Tendsto (fun w => f w / P w) (nhdsWithin z {z}ᶜ) (nhds (u z)) :=
        (hu_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.EventuallyEq.symm hev_div)
      have : (nhdsWithin z {z}ᶜ).NeBot :=
        ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space z
      exact htend.limUnder_eq
    refine ⟨?_, ?_, ?_⟩
    · intro z₀ hz₀
      obtain ⟨u, hu_an, _, _, hu_ev⟩ := hlocal z₀ hz₀
      exact (hu_an.differentiableAt.congr_of_eventuallyEq hu_ev).differentiableWithinAt
    · intro z₀ hz₀
      obtain ⟨u, _, hu_nz, _, hu_ev⟩ := hlocal z₀ hz₀
      rw [hu_ev.self_of_nhds]
      exact hu_nz
    · intro z₀ hz₀
      obtain ⟨u, _, _, hfz₀, hu_ev⟩ := hlocal z₀ hz₀
      rw [hu_ev.self_of_nhds]
      exact hfz₀
  obtain ⟨g, hg_diff, hg_exp⟩ :=
    exists_holomorphic_log_on_ball (by linarith : (0 : ℝ) < R') hh_props.1 hh_props.2.1
  refine ⟨R', hR'_mem, s, g, hs_norm, hg_diff, fun z hz => ?_⟩
  rw [hh_props.2.2 z hz, hg_exp z hz]

private lemma multiset_prod_sub_hasDerivAt (s : Multiset ℂ) (z : ℂ)
    (hz : ∀ ζ ∈ s, z - ζ ≠ 0) :
    HasDerivAt (fun w => (s.map (fun ζ => w - ζ)).prod)
      ((s.map (fun ζ => z - ζ)).prod * (s.map (fun ζ => (z - ζ)⁻¹)).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using hasDerivAt_const z (1 : ℂ)
  | cons a t ih =>
    have ha : z - a ≠ 0 := hz a (Multiset.mem_cons_self a t)
    have ht : ∀ ζ ∈ t, z - ζ ≠ 0 := fun ζ hζ => hz ζ (Multiset.mem_cons_of_mem hζ)
    have h1 : HasDerivAt (fun w => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have h2 := ih ht
    have hmul := h1.mul h2
    have hval : 1 * (t.map (fun ζ => z - ζ)).prod +
        (z - a) * ((t.map (fun ζ => z - ζ)).prod * (t.map (fun ζ => (z - ζ)⁻¹)).sum) =
        ((a ::ₘ t).map (fun ζ => z - ζ)).prod * ((a ::ₘ t).map (fun ζ => (z - ζ)⁻¹)).sum := by
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      field_simp
    have hfn : (fun w => (w - a) * (t.map (fun ζ => w - ζ)).prod) =
        (fun w => ((a ::ₘ t).map (fun ζ => w - ζ)).prod) := by
      ext w; simp
    convert hmul using 1
    · exact hfn.symm
    · exact hval.symm

private lemma multiset_sum_mul (s : Multiset ℂ) (F : ℂ → ℂ) (c : ℂ) :
    (s.map F).sum * c = (s.map (fun ζ => F ζ * c)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ih]

private lemma multiset_sum_im (s : Multiset ℂ) (F : ℂ → ℂ) :
    (s.map F).sum.im = (s.map (fun ζ => (F ζ).im)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, ih]

private lemma logDeriv_factorization {R' : ℝ} {s : Multiset ℂ} {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) R',
      f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R') (hfz : f z ≠ 0) :
    deriv f z / f z = deriv g z + (s.map (fun ζ => (z - ζ)⁻¹)).sum := by
  have hball_nhds : Metric.ball (0 : ℂ) R' ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
  have hfz_eq : f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod := hf z hz
  have hP_nz : (s.map (fun ζ => z - ζ)).prod ≠ 0 := by
    intro h0
    apply hfz
    rw [hfz_eq, h0, mul_zero]
  have hz_sub : ∀ ζ ∈ s, z - ζ ≠ 0 := by
    intro ζ hζ h0
    apply hP_nz
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨ζ, hζ, h0⟩)
  have hg_at : HasDerivAt g (deriv g z) z := hg.hasDerivAt hball_nhds
  have hexp_at : HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
    hg_at.cexp
  have hP_at := multiset_prod_sub_hasDerivAt s z hz_sub
  have hmul_at := hexp_at.mul hP_at
  have hev_f : (fun w => Complex.exp (g w) * (s.map (fun ζ => w - ζ)).prod) =ᶠ[nhds z] f :=
    Filter.eventually_of_mem hball_nhds fun w hw => (hf w hw).symm
  have hf_at : HasDerivAt f
      ((Complex.exp (g z) * deriv g z) * (s.map (fun ζ => z - ζ)).prod +
        Complex.exp (g z) * ((s.map (fun ζ => z - ζ)).prod * (s.map (fun ζ => (z - ζ)⁻¹)).sum)) z :=
    hmul_at.congr_of_eventuallyEq hev_f.symm
  rw [hf_at.deriv, hfz_eq]
  have hexp_nz : Complex.exp (g z) ≠ 0 := Complex.exp_ne_zero _
  field_simp

private lemma zeta_circle_integral_2pi {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    let γ : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
    Continuous (fun θ => ((γ θ * Complex.I) / (γ θ - ζ)).im) ∧
      (∀ θ : ℝ, 0 ≤ ((γ θ * Complex.I) / (γ θ - ζ)).im) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((γ θ * Complex.I) / (γ θ - ζ)).im = 2 * Real.pi := by
  dsimp only
  let γ : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hγ_sub_nz : ∀ θ : ℝ, γ θ - ζ ≠ 0 := by
    intro θ h0
    have heq : γ θ = ζ := sub_eq_zero.mp h0
    have hlt : ‖γ θ‖ < 1 := heq ▸ hζ
    rw [hγ_norm] at hlt
    exact lt_irrefl 1 hlt
  have hγ_cont : Continuous γ :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun θ => ((γ θ * Complex.I) / (γ θ - ζ)).im) :=
    Complex.continuous_im.comp
      ((hγ_cont.mul continuous_const).div (hγ_cont.sub continuous_const) hγ_sub_nz)
  refine ⟨hcont, ?_, ?_⟩
  · intro θ
    have hmul_I : ((γ θ * Complex.I) / (γ θ - ζ)).im = (γ θ / (γ θ - ζ)).re := by
      rw [show (γ θ * Complex.I) / (γ θ - ζ) = (γ θ / (γ θ - ζ)) * Complex.I by ring]
      simp
    rw [hmul_I]
    have hdiv_eq : γ θ / (γ θ - ζ) =
        (γ θ * starRingEnd ℂ (γ θ - ζ)) / ((‖γ θ - ζ‖ ^ 2 : ℝ) : ℂ) := by
      have hnz : γ θ - ζ ≠ 0 := hγ_sub_nz θ
      have hsq : (γ θ - ζ) * starRingEnd ℂ (γ θ - ζ) = ((‖γ θ - ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, ← Complex.sq_norm]
      rw [← hsq, mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hnz)]
    have hre_num : (γ θ * starRingEnd ℂ (γ θ - ζ)).re = 1 - (γ θ * starRingEnd ℂ ζ).re := by
      rw [map_sub, mul_sub, Complex.sub_re, Complex.mul_conj, ← Complex.sq_norm, hγ_norm θ]
      norm_num
    rw [hdiv_eq, Complex.div_ofReal_re, hre_num]
    have hle1 : (γ θ * starRingEnd ℂ ζ).re < 1 := by
      calc (γ θ * starRingEnd ℂ ζ).re
          ≤ ‖γ θ * starRingEnd ℂ ζ‖ := Complex.re_le_norm _
        _ = ‖γ θ‖ * ‖ζ‖ := by rw [norm_mul, Complex.norm_conj]
        _ = ‖ζ‖ := by rw [hγ_norm θ, one_mul]
        _ < 1 := hζ
    exact div_nonneg (by linarith) (sq_nonneg _)
  · let F : ℝ → ℂ := fun θ =>
      (θ : ℂ) * Complex.I + Complex.log (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I))
    have hF_deriv : ∀ θ : ℝ,
        HasDerivAt (fun t => (F t).im) ((γ θ * Complex.I) / (γ θ - ζ)).im θ := by
      intro θ
      have hnorm : ‖-ζ * Complex.exp (-(θ : ℂ) * Complex.I)‖ < 1 := by
        have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, norm_neg, hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hζ
      have hslit : 1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        rw [sub_eq_add_neg, ← neg_mul]
        exact Complex.mem_slitPlane_of_norm_lt_one hnorm
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      have h2 : HasDerivAt (fun t : ℝ => -(t : ℂ) * Complex.I) (-Complex.I) θ := by
        convert (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I) using 1
        · funext t; simp; ring
        · simp
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * Complex.I))
          (Complex.exp (-(θ : ℂ) * Complex.I) * (-Complex.I)) θ := h2.cexp
      have h4 : HasDerivAt (fun t : ℝ => 1 - ζ * Complex.exp (-(t : ℂ) * Complex.I))
          (0 - ζ * (Complex.exp (-(θ : ℂ) * Complex.I) * (-Complex.I))) θ :=
        (hasDerivAt_const θ (1 : ℂ)).sub (h3.const_mul ζ)
      have h5 := h4.clog_real hslit
      have h6 := h1.add h5
      have hexp_mul : γ θ * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        dsimp [γ]
        rw [← Complex.exp_add]
        simp
      have h1_sub_nz : 1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I) ≠ 0 :=
        ne_of_mem_of_not_mem hslit Complex.zero_notMem_slitPlane
      have hγ_nz : γ θ ≠ 0 := Complex.exp_ne_zero _
      have hrel : γ θ * (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I)) = γ θ - ζ := by
        calc γ θ * (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I))
            = γ θ - ζ * (γ θ * Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
          _ = γ θ - ζ := by rw [hexp_mul, mul_one]
      have hderiv_eq : Complex.I +
          (0 - ζ * (Complex.exp (-(θ : ℂ) * Complex.I) * (-Complex.I))) /
            (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I)) =
          (γ θ * Complex.I) / (γ θ - ζ) := by
        let w : ℂ := ζ * Complex.exp (-(θ : ℂ) * Complex.I)
        have hw_ne : 1 - w ≠ 0 := h1_sub_nz
        have hnum : (0 - ζ * (Complex.exp (-(θ : ℂ) * Complex.I) * (-Complex.I))) = w * Complex.I := by
          dsimp [w]; ring
        have hstep : Complex.I + (w * Complex.I) / (1 - w) = Complex.I / (1 - w) := by
          field_simp; ring
        calc Complex.I +
              (0 - ζ * (Complex.exp (-(θ : ℂ) * Complex.I) * (-Complex.I))) /
                (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I))
            = Complex.I / (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I)) := by
                rw [hnum]; exact hstep
          _ = (γ θ * Complex.I) / (γ θ * (1 - ζ * Complex.exp (-(θ : ℂ) * Complex.I))) := by
                rw [mul_div_mul_left _ _ hγ_nz]
          _ = (γ θ * Complex.I) / (γ θ - ζ) := by rw [hrel]
      rw [hderiv_eq] at h6
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h6
      all_goals rfl
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF_deriv θ)
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    rw [hint]
    have hF2pi : F (2 * Real.pi) = (2 * Real.pi : ℝ) * Complex.I + Complex.log (1 - ζ) := by
      dsimp [F]
      have hneg : -((2 * Real.pi : ℝ) : ℂ) * Complex.I = ((-1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [hneg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hF0 : F 0 = Complex.log (1 - ζ) := by simp [F]
    rw [hF2pi, hF0]
    simp

private lemma multiset_map_sum_integral_props (s : Multiset ℂ) (F : ℂ → ℝ → ℝ)
    (hF : ∀ ζ ∈ s, Continuous (F ζ)) (a b : ℝ) :
    Continuous (fun θ => (s.map (fun ζ => F ζ θ)).sum) ∧
      IntervalIntegrable (fun θ => (s.map (fun ζ => F ζ θ)).sum) volume a b ∧
      ∫ θ in a..b, (s.map (fun ζ => F ζ θ)).sum =
        (s.map (fun ζ => ∫ θ in a..b, F ζ θ)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp; exact continuous_const, by simp, by simp⟩
  | cons c t ih =>
    have hc : Continuous (F c) := hF c (Multiset.mem_cons_self c t)
    obtain ⟨ht_cont, ht_int, ht_eq⟩ := ih (fun ζ hζ => hF ζ (Multiset.mem_cons_of_mem hζ))
    have hc_int : IntervalIntegrable (F c) volume a b := hc.intervalIntegrable a b
    refine ⟨?_, ?_, ?_⟩
    · convert hc.add ht_cont using 1
      funext θ; simp [Multiset.map_cons, Multiset.sum_cons]
    · simpa only [Multiset.map_cons, Multiset.sum_cons] using hc_int.add ht_int
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [intervalIntegral.integral_add hc_int ht_int, ht_eq]

/-- Consequences of the factorization `f = exp g * ∏_{ζ ∈ s} (z - ζ)`: the Argument Principle
`argChange f 1 0 (2π) = 2π * s.card ≤ argOsc f 1`, oscillation bound
`osc_{sphere 0 1} (Im g) ≤ argOsc f 1`, and pointwise logarithmic derivative bound. -/
lemma argChange_and_im_osc_of_factorization {R' : ℝ} (hR' : 1 < R')
    {s : Multiset ℂ} {g f : ℂ → ℂ}
    (hs : ∀ ζ ∈ s, ‖ζ‖ < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) R',
      f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod) :
    argChange f 1 0 (2 * Real.pi) = 2 * Real.pi * (s.card : ℝ) ∧
      2 * Real.pi * (s.card : ℝ) ≤ argOsc f 1 ∧
      (∀ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ z₂ ∈ Metric.sphere (0 : ℂ) 1,
        (g z₂).im - (g z₁).im ≤ argOsc f 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 →
        ‖deriv f z / f z‖ ≤ ‖deriv g z‖ + (s.map (fun ζ => ‖z - ζ‖⁻¹)).sum) := by
  have hlogDeriv : ∀ z ∈ Metric.ball (0 : ℂ) R', f z ≠ 0 →
      deriv f z / f z = deriv g z + (s.map (fun ζ => (z - ζ)⁻¹)).sum :=
    fun z hz hfz => logDeriv_factorization hg hf hz hfz
  have hconj4 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 →
      ‖deriv f z / f z‖ ≤ ‖deriv g z‖ + (s.map (fun ζ => ‖z - ζ‖⁻¹)).sum := by
    intro z hz hfz
    have hz' : z ∈ Metric.ball (0 : ℂ) R' := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢; linarith
    rw [hlogDeriv z hz' hfz]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    clear hz hz' hfz hlogDeriv hs hg hf
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_inv]
  let γ : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hγ_ball : ∀ θ : ℝ, γ θ ∈ Metric.ball (0 : ℂ) R' := fun θ => by
    rw [Metric.mem_ball, dist_zero_right, hγ_norm]; exact hR'
  have hγ_sub_nz : ∀ ζ ∈ s, ∀ θ : ℝ, γ θ - ζ ≠ 0 := by
    intro ζ hζ θ h0
    have heq : γ θ = ζ := sub_eq_zero.mp h0
    have hlt : ‖γ θ‖ < 1 := heq ▸ hs ζ hζ
    rw [hγ_norm] at hlt
    exact lt_irrefl 1 hlt
  have hfγ_nz : ∀ θ : ℝ, f (γ θ) ≠ 0 := by
    intro θ
    rw [hf (γ θ) (hγ_ball θ)]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    intro h0
    obtain ⟨ζ, hζ, hsub0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
    exact hγ_sub_nz ζ hζ θ hsub0
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ θ * Complex.I) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    exact h1.cexp
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun θ => (hγ_deriv θ).continuousAt
  have hgγ_cont : Continuous (fun θ => (deriv g (γ θ) * (γ θ * Complex.I)).im) := by
    have hdg : ContinuousOn (deriv g) (Metric.ball 0 R') :=
      (hg.deriv Metric.isOpen_ball).continuousOn
    exact Complex.continuous_im.comp
      ((hdg.comp_continuous hγ_cont hγ_ball).mul (hγ_cont.mul continuous_const))
  let Fζ : ℂ → ℝ → ℝ := fun ζ θ => ((γ θ * Complex.I) / (γ θ - ζ)).im
  have hterm_cont : ∀ ζ ∈ s, Continuous (Fζ ζ) :=
    fun ζ hζ => (zeta_circle_integral_2pi (hs ζ hζ)).1
  have hzeta_nonneg : ∀ ζ ∈ s, ∀ θ : ℝ, 0 ≤ Fζ ζ θ :=
    fun ζ hζ => (zeta_circle_integral_2pi (hs ζ hζ)).2.1
  have hzeta_2pi : ∀ ζ ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), Fζ ζ θ = 2 * Real.pi :=
    fun ζ hζ => (zeta_circle_integral_2pi (hs ζ hζ)).2.2
  have hint_eq : (fun θ : ℝ =>
      ((deriv f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) /
        f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) =
      fun θ : ℝ => (deriv g (γ θ) * (γ θ * Complex.I)).im +
        (s.map (fun ζ => Fζ ζ θ)).sum := by
    ext θ
    have h1 : ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = γ θ := by simp [γ]
    rw [h1]
    have hld := hlogDeriv (γ θ) (hγ_ball θ) (hfγ_nz θ)
    have hmul : deriv f (γ θ) * (γ θ * Complex.I) / f (γ θ) =
        deriv g (γ θ) * (γ θ * Complex.I) +
          (s.map (fun ζ => (γ θ * Complex.I) / (γ θ - ζ))).sum := by
      calc deriv f (γ θ) * (γ θ * Complex.I) / f (γ θ)
          = (deriv f (γ θ) / f (γ θ)) * (γ θ * Complex.I) := by ring
        _ = (deriv g (γ θ) + (s.map (fun ζ => (γ θ - ζ)⁻¹)).sum) * (γ θ * Complex.I) := by
            rw [hld]
        _ = deriv g (γ θ) * (γ θ * Complex.I) +
            (s.map (fun ζ => (γ θ - ζ)⁻¹)).sum * (γ θ * Complex.I) := by ring
        _ = deriv g (γ θ) * (γ θ * Complex.I) +
            (s.map (fun ζ => (γ θ * Complex.I) / (γ θ - ζ))).sum := by
            congr 1
            rw [multiset_sum_mul]
            congr 1
            exact Multiset.map_congr rfl fun ζ _ => by ring
    rw [hmul, Complex.add_im, multiset_sum_im]
  have harg_split : ∀ a b : ℝ,
      argChange f 1 a b = ((g (γ b)).im - (g (γ a)).im) +
        (s.map (fun ζ => ∫ θ in a..b, Fζ ζ θ)).sum := by
    intro a b
    change ∫ θ in a..b, _ = _
    rw [hint_eq]
    have hg_int : IntervalIntegrable (fun θ => (deriv g (γ θ) * (γ θ * Complex.I)).im) volume a b :=
      hgγ_cont.intervalIntegrable a b
    obtain ⟨_, hs_int, hs_eq⟩ := multiset_map_sum_integral_props s Fζ hterm_cont a b
    rw [intervalIntegral.integral_add hg_int hs_int, hs_eq]
    congr 1
    have hg_deriv : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ => (g (γ t)).im) (deriv g (γ θ) * (γ θ * Complex.I)).im θ := by
      intro θ
      have hg_at : HasDerivAt g (deriv g (γ θ)) (γ θ) :=
        hg.hasDerivAt (Metric.isOpen_ball.mem_nhds (hγ_ball θ))
      have hc : HasDerivAt (fun t : ℝ => g (γ t)) (deriv g (γ θ) * (γ θ * Complex.I)) θ := by
        have hcomp := hg_at.scomp θ (hγ_deriv θ)
        rwa [smul_eq_mul, mul_comm] at hcomp
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hc
      all_goals rfl
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg_deriv θ) hg_int
  have hconj1 : argChange f 1 0 (2 * Real.pi) = 2 * Real.pi * (s.card : ℝ) := by
    rw [harg_split 0 (2 * Real.pi)]
    have hγ2pi : γ (2 * Real.pi) = 1 := by
      dsimp [γ]; push_cast; exact Complex.exp_two_pi_mul_I
    have hγ0 : γ 0 = 1 := by dsimp [γ]; simp
    rw [hγ2pi, hγ0, sub_self, zero_add]
    have hsum : (s.map (fun ζ => ∫ θ in (0 : ℝ)..(2 * Real.pi), Fζ ζ θ)).sum =
        (s.map (fun _ => 2 * Real.pi)).sum := by
      congr 1
      exact Multiset.map_congr rfl fun ζ hζ => hzeta_2pi ζ hζ
    rw [hsum, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  have hS_bdd : BddAbove {x : ℝ | ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * Real.pi ∧ x = argChange f 1 a b} := by
    let phi : ℝ → ℝ := fun θ =>
      ((deriv f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) /
        f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im
    have hphi_cont : Continuous phi := by
      have heq_phi : phi = fun θ => (deriv g (γ θ) * (γ θ * Complex.I)).im +
          (s.map (fun ζ => Fζ ζ θ)).sum := hint_eq
      rw [heq_phi]
      exact hgγ_cont.add (multiset_map_sum_integral_props s Fζ hterm_cont 0 0).1
    have hphi_per : Function.Periodic phi (2 * Real.pi) := by
      intro θ
      dsimp [phi]
      have hexp_per : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp_per]
    obtain ⟨C0, hC0⟩ := isCompact_Icc.bddAbove_image hphi_cont.continuousOn
    let C : ℝ := max C0 0
    have hphi_le : ∀ θ : ℝ, phi θ ≤ C := by
      intro θ
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc 0 (2 * Real.pi) := by
        have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul1 : (k : ℝ) * (2 * Real.pi) ≤ θ := by
          nlinarith [Real.pi_pos, (le_div_iff₀ Real.two_pi_pos).mp h1]
        have hmul2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := by
          exact (div_lt_iff₀ Real.two_pi_pos).mp h2
        exact ⟨by linarith, by linarith⟩
      have hper_k : phi θ = phi θ' := by
        have heq : θ = θ' + (k : ℤ) • (2 * Real.pi) := by
          dsimp [θ']; rw [zsmul_eq_mul]; ring
        rw [heq, (hphi_per.zsmul k) θ']
      rw [hper_k]
      exact (hC0 ⟨θ', hθ'_mem, rfl⟩).trans (le_max_left _ _)
    refine ⟨C * (2 * Real.pi), ?_⟩
    rintro x ⟨a, b, hab, hba, rfl⟩
    change ∫ θ in a..b, phi θ ≤ C * (2 * Real.pi)
    have hint_le : ∫ θ in a..b, phi θ ≤ ∫ _θ in a..b, C :=
      intervalIntegral.integral_mono_on hab (hphi_cont.intervalIntegrable a b)
        intervalIntegrable_const (fun θ _ => hphi_le θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) C] at hint_le
    have hC_nn : 0 ≤ C := le_max_right _ _
    exact hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
  have hconj2 : 2 * Real.pi * (s.card : ℝ) ≤ argOsc f 1 := by
    rw [← hconj1]
    exact le_csSup hS_bdd ⟨0, 2 * Real.pi, by positivity, by linarith, rfl⟩
  have hconj3 : ∀ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ z₂ ∈ Metric.sphere (0 : ℂ) 1,
      (g z₂).im - (g z₁).im ≤ argOsc f 1 := by
    intro z₁ hz₁ z₂ hz₂
    rw [Metric.mem_sphere, dist_zero_right] at hz₁ hz₂
    let a : ℝ := z₁.arg
    let b : ℝ := if z₁.arg ≤ z₂.arg then z₂.arg else z₂.arg + 2 * Real.pi
    have ha1 := Complex.neg_pi_lt_arg z₁
    have ha2 := Complex.arg_le_pi z₁
    have hb1 := Complex.neg_pi_lt_arg z₂
    have hb2 := Complex.arg_le_pi z₂
    have hab : a ≤ b := by
      dsimp [a, b]
      split_ifs with h
      · exact h
      · linarith
    have hba : b ≤ a + 2 * Real.pi := by
      dsimp [a, b]
      split_ifs with h
      · linarith
      · linarith
    have hγa : γ a = z₁ := by
      have h := Complex.norm_mul_exp_arg_mul_I z₁
      rw [hz₁, Complex.ofReal_one, one_mul] at h
      exact h
    have hγb : γ b = z₂ := by
      have h := Complex.norm_mul_exp_arg_mul_I z₂
      rw [hz₂, Complex.ofReal_one, one_mul] at h
      dsimp [γ, b]
      split_ifs
      · exact h
      · rw [show ((z₂.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (z₂.arg : ℂ) * Complex.I + 2 * ↑Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact h
    have hsum_nn : 0 ≤ (s.map (fun ζ => ∫ θ in a..b, Fζ ζ θ)).sum := by
      clear harg_split hint_eq hconj1 hconj2 hS_bdd hlogDeriv hconj4 hzeta_2pi hterm_cont hγ_sub_nz hfγ_nz hγ_ball hgγ_cont hγ_deriv hγ_cont hg hf
      induction s using Multiset.induction_on with
      | empty => simp
      | cons c t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hc : 0 ≤ ∫ θ in a..b, Fζ c θ :=
          intervalIntegral.integral_nonneg hab fun θ _ => hzeta_nonneg c (Multiset.mem_cons_self c t) θ
        have ht := ih (fun ζ hζ => hs ζ (Multiset.mem_cons_of_mem hζ))
          (fun ζ hζ θ => hzeta_nonneg ζ (Multiset.mem_cons_of_mem hζ) θ)
        exact add_nonneg hc ht
    calc (g z₂).im - (g z₁).im
        = (g (γ b)).im - (g (γ a)).im := by rw [hγa, hγb]
      _ ≤ ((g (γ b)).im - (g (γ a)).im) +
            (s.map (fun ζ => ∫ θ in a..b, Fζ ζ θ)).sum :=
          le_add_of_nonneg_right hsum_nn
      _ = argChange f 1 a b := (harg_split a b).symm
      _ ≤ argOsc f 1 := le_csSup hS_bdd ⟨a, b, hab, hba, rfl⟩
  exact ⟨hconj1, hconj2, hconj3, hconj4⟩

/-- Cauchy imaginary-part gradient bound: if `g` is holomorphic on `ball 0 R'` (`R' > 1`) and
`Im g` has oscillation at most `M` on `sphere 0 1`, then `‖deriv g z‖ ≤ M / δ` for every
`z ∈ ball 0 (1 - δ)`. -/
lemma norm_deriv_le_of_im_osc {R' δ M : ℝ} (hR' : 1 < R') (hδ : 0 < δ) (hM : 0 ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hosc : ∀ w₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ w₂ ∈ Metric.sphere (0 : ℂ) 1,
      (g w₂).im - (g w₁).im ≤ M) :
    ∀ z ∈ Metric.ball (0 : ℂ) (1 - δ), ‖deriv g z‖ ≤ M / δ := by
  have _ := hM
  have hsp_sub : Metric.sphere (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right, hw]
    exact hR'
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have him_cont : ContinuousOn (fun w => (g w).im) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_im.comp_continuousOn (hg.continuousOn.mono hsp_sub)
  have hsp_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hsp_ne him_cont
  obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hsp_ne him_cont
  let c : ℝ := ((g w_min).im + (g w_max).im) / 2
  let h : ℂ → ℂ := fun w => g w - ((c : ℂ) * Complex.I)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R') :=
    hg.sub (differentiableOn_const _)
  have hh_im_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, |(h w).im| ≤ M / 2 := by
    intro w hw
    have him_eq : (h w).im = (g w).im - c := by
      simp [h]
    have h1 : (g w_min).im ≤ (g w).im := hw_min hw
    have h2 : (g w).im ≤ (g w_max).im := hw_max hw
    have hosc_mm : (g w_max).im - (g w_min).im ≤ M := hosc w_min hw_min_mem w_max hw_max_mem
    rw [him_eq, abs_le]
    constructor <;> dsimp [c] <;> linarith
  have hh_im_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |(h w).im| ≤ M / 2 := by
    let E₁ : ℂ → ℂ := fun w => Complex.exp (-Complex.I * h w)
    let E₂ : ℂ → ℂ := fun w => Complex.exp (Complex.I * h w)
    have hE₁_diff : DiffContOnCl ℂ E₁ (Metric.ball 0 1) := by
      have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' :=
        Metric.ball_subset_ball hR'.le
      have hE₁_ball : DifferentiableOn ℂ E₁ (Metric.ball 0 R') :=
        ((differentiableOn_const (-Complex.I)).mul hh_diff).cexp
      refine ⟨hE₁_ball.mono hball, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact hE₁_ball.continuousOn.mono hcb_sub
    have hE₂_diff : DiffContOnCl ℂ E₂ (Metric.ball 0 1) := by
      have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' :=
        Metric.ball_subset_ball hR'.le
      have hE₂_ball : DifferentiableOn ℂ E₂ (Metric.ball 0 R') :=
        ((differentiableOn_const Complex.I).mul hh_diff).cexp
      refine ⟨hE₂_ball.mono hball, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact hE₂_ball.continuousOn.mono hcb_sub
    have hE₁_norm : ∀ w : ℂ, ‖E₁ w‖ = Real.exp ((h w).im) := by
      intro w
      have heq : -Complex.I * h w = (-h w) * Complex.I := by ring
      dsimp [E₁]
      rw [heq, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    have hE₂_norm : ∀ w : ℂ, ‖E₂ w‖ = Real.exp (-(h w).im) := by
      intro w
      have heq : Complex.I * h w = h w * Complex.I := by ring
      dsimp [E₂]
      rw [heq, Complex.norm_exp_mul_I]
    have hE₁_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖E₁ w‖ ≤ Real.exp (M / 2) := by
      intro w hw
      rw [frontier_ball 0 one_ne_zero] at hw
      rw [hE₁_norm, Real.exp_le_exp]
      exact (abs_le.mp (hh_im_sphere w hw)).2
    have hE₂_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖E₂ w‖ ≤ Real.exp (M / 2) := by
      intro w hw
      rw [frontier_ball 0 one_ne_zero] at hw
      rw [hE₂_norm, Real.exp_le_exp]
      linarith [(abs_le.mp (hh_im_sphere w hw)).1]
    intro w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball 0 one_ne_zero]
    have hm1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hE₁_diff hE₁_front hw_cl
    have hm2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hE₂_diff hE₂_front hw_cl
    rw [hE₁_norm, Real.exp_le_exp] at hm1
    rw [hE₂_norm, Real.exp_le_exp] at hm2
    exact abs_le.mpr ⟨by linarith, hm1⟩
  intro z hz
  have hcb_z : Metric.closedBall z δ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ δ + ‖z‖ := add_le_add_left hw _
      _ ≤ 1 := by linarith
  have hh_cb_z : DifferentiableOn ℂ h (Metric.closedBall z δ) :=
    hh_diff.mono (hcb_z.trans hcb_sub)
  have hci_deriv := DifferentiableOn.deriv_eq_smul_circleIntegral hδ hh_cb_z
  have hci_zero : ∮ w in C(z, δ), h w = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hδ.le Set.countable_empty
      hh_cb_z.continuousOn (fun w hw => hh_cb_z.differentiableAt (Metric.closedBall_mem_nhds_of_mem hw.1))
  have hderiv_int : (2 * ↑Real.pi * Complex.I) * deriv h z =
      (Complex.I / (δ : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have h1 : ∮ w in C(z, δ), (1 / (w - z) ^ 2) • h w =
        (Complex.I / (δ : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcm : circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm0 : circleMap 0 δ θ = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      rw [hcm, hcm0]
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      have hexp_inv : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hexp_inv]
      have hexp_nz : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [← h1, hci_deriv, smul_eq_mul]
  have hzero_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at hci_zero
    have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        circleMap 0 δ θ * Complex.I * h (circleMap z δ θ)) =
        ((δ : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [circleMap, zero_add]
      ring
    rw [hpull] at hci_zero
    have hc_nz : (δ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') Complex.I_ne_zero
    exact (mul_eq_zero.mp hci_zero).resolve_left hc_nz
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (h (circleMap z δ θ)) * Complex.exp (-(θ : ℂ) * Complex.I) = 0 := by
    have hconj_comm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I))
      (μ := volume) ?_
    · change (∫ x in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (h (circleMap z δ x) * Complex.exp ((x : ℂ) * Complex.I))) =
          starRingEnd ℂ (∫ x in (0 : ℝ)..(2 * Real.pi),
            h (circleMap z δ x) * Complex.exp ((x : ℂ) * Complex.I)) at hconj_comm
      rw [hzero_int, map_zero] at hconj_comm
      rw [← hconj_comm]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hexp_conj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, hexp_conj]
    · have hcont_cm : Continuous (fun θ => circleMap z δ θ) := continuous_circleMap z δ
      have hsub_cm : ∀ θ : ℝ, circleMap z δ θ ∈ Metric.closedBall z δ := fun θ => by
        rw [Metric.mem_closedBall, dist_eq_norm, show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hcont_h : Continuous (fun θ => h (circleMap z δ θ)) :=
        hh_cb_z.continuousOn.comp_continuous hcont_cm hsub_cm
      exact (hcont_h.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 (2 * Real.pi)
  have hint_sub :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hcont_cm : Continuous (fun θ => circleMap z δ θ) := continuous_circleMap z δ
    have hsub_cm : ∀ θ : ℝ, circleMap z δ θ ∈ Metric.closedBall z δ := fun θ => by
      rw [Metric.mem_closedBall, dist_eq_norm, show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcont_h : Continuous (fun θ => h (circleMap z δ θ)) :=
      hh_cb_z.continuousOn.comp_continuous hcont_cm hsub_cm
    have hcont_e : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
    have hint1 : IntervalIntegrable (fun θ => h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (hcont_h.mul hcont_e).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun θ => starRingEnd ℂ (h (circleMap z δ θ)) * Complex.exp (-(θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      ((Complex.continuous_conj.comp hcont_h).mul hcont_e).intervalIntegrable 0 (2 * Real.pi)
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [hconj_int, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← sub_mul, Complex.sub_conj]
  rw [hint_sub] at hderiv_int
  have hderiv_eq : deriv g z =
      (((2 * Real.pi * δ : ℝ) : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hdh : deriv h z = deriv g z := by
      dsimp [h]; exact deriv_sub_const _
    rw [← hdh]
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2piI
    rw [hderiv_int]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [hderiv_eq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * δ)]
  have hbound_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)‖ ≤
      M * (2 * Real.pi) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := M) (f := fun θ =>
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) ?_
    · simpa [abs_of_nonneg Real.two_pi_pos.le] using hle
    · intro θ _
      have hmem_cb : circleMap z δ θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        apply hcb_z
        rw [Metric.mem_closedBall, dist_eq_norm,
          show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have him_bd := hh_im_cb _ hmem_cb
      have hexp_n : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, hexp_n, mul_one, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  calc (2 * Real.pi * δ)⁻¹ *
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi * δ)⁻¹ * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = M / δ := by field_simp

/- ### Section 4: Measure bounds and NPS05 induction (Lemma 2.6 & Theorem 2.3) -/

/-- Circle integral lower bound via `ρ(t) = max (cos t) 0` and 1D FTC: if `2π * K ≤ argOsc f r`,
then `∫_{(-π, π) ∩ {Re f(r e^{iθ}) > 0}} r ‖f'/f‖ dθ ≥ 2 K`. -/
lemma circle_pos_logDeriv_lower_bound {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) r, f z ≠ 0)
    (K : ℕ) (hK : 2 * Real.pi * (K : ℝ) ≤ argOsc f r) :
    ENNReal.ofReal (2 * (K : ℝ)) ≤
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        Set.indicator {θ : ℝ | 0 < (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re}
          (fun θ => ENNReal.ofReal (r *
            ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)) θ := by
  sorry

/-- Radial rearrangement bound for `‖z - ζ‖⁻¹` on any finite-measure measurable set `E ⊂ ℂ`. -/
lemma radial_rearrangement_inv_norm {E : Set ℂ} (hE : MeasurableSet E)
    (hEfin : volume E ≠ ⊤) (ζ : ℂ) :
    ∫⁻ z in E, ENNReal.ofReal ‖z - ζ‖⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.pi * (volume E).toReal)) := by
  sorry

/-- NPS05 Lemma 2.6: on an annulus `{1 - 2δ < ‖z‖ < 1 - δ}` where every zero-free circle has
`argOsc f r ≥ 2π * 2^(k-1)`, the positive set `{Re f > 0}` has area at least `(1/25) * δ^2`. -/
lemma nps_annulus_lower_bound {k : ℕ} (hk : 1 ≤ k) {R δ : ℝ} (hR : 1 < R)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hf0 : f 0 = 0)
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0)
    (hosc : argOsc f 1 ≤ 2 * Real.pi * (2 : ℝ) ^ k)
    (hann : ∀ r ∈ Set.Ioo (1 - 2 * δ) (1 - δ),
      (∀ z ∈ Metric.sphere (0 : ℂ) r, f z ≠ 0) →
      2 * Real.pi * (2 : ℝ) ^ (k - 1) ≤ argOsc f r) :
    ENNReal.ofReal ((1 / 25 : ℝ) * δ ^ 2) ≤
      volume {z : ℂ | 1 - 2 * δ < ‖z‖ ∧ ‖z‖ < 1 - δ ∧ 0 < (f z).re} := by
  sorry

/-- NPS05 Theorem 2.3 (induction on `k ≥ 1`): if `f` is holomorphic on `ball 0 R` (`R > 1`),
`f 0 = 0`, `f ≠ 0` on `sphere 0 1`, and `argOsc f 1 ≤ 2π * 2^k`, then
`volume {z ∈ ball 0 1 | 0 < (f z).re} ≥ 1 / (100 * k)`. -/
lemma nps_osc_area_bound {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hf0 : f 0 = 0)
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0)
    (hosc : argOsc f 1 ≤ 2 * Real.pi * (2 : ℝ) ^ k) :
    ENNReal.ofReal (1 / (100 * (k : ℝ))) ≤ volume {z : ℂ | ‖z‖ < 1 ∧ 0 < (f z).re} := by
  sorry

/- ### Final theorem (`Erdos116.erdos_116.variants.log`) -/

/-- Erdős 116 `variants.log` ([KLR25], Theorem 1): for every `n ≥ 2` and zeros `z i` in the
closed unit disc, the lemniscate `{w : ℂ | ‖∏ i, (w - z i)‖ < 1}` has area at least
`(1 / 12800) / Real.log n`. -/
theorem erdos_116_log :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  refine ⟨1 / 12800, by norm_num, ?_⟩
  intro n hn z hz
  set m : ℕ := 5 * n
  obtain ⟨ξ, hξ, hpush⟩ := zero_push_to_circle z hz
  have hm1 : 1 ≤ m := by omega
  let F : ℂ → ℂ := fun w => - ∑ j : Fin m, Complex.log (1 - w * starRingEnd ℂ (ξ j))
  obtain ⟨hFdiff, hF0, hFpos, r, ⟨hr1, hr2⟩, hFrnz⟩ := circle_poly_holomorphic_log hm1 ξ hξ
  have hr0 : 0 < r := by linarith
  have hr1' : r < 1 := by linarith
  obtain ⟨Z, hZcard, hZmem⟩ := circle_poly_re_zero_count hm1 ξ hξ hr0 hr1'
  let f : ℂ → ℂ := fun w => F ((r : ℂ) * w)
  have hR : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1'
  have hfdiff : DifferentiableOn ℂ f (Metric.ball 0 r⁻¹) := by
    refine hFdiff.comp (differentiableOn_const (r : ℂ) |>.mul differentiableOn_id) ?_
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw hr0
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hf0 : f 0 = 0 := by simp [f, F]
  have hoscZ : argOsc f 1 ≤ Real.pi * ((Z.card : ℝ) + 1) :=
    argOsc_le_of_re_zeros hR hfdiff hFrnz Z hZmem
  set k : ℕ := Nat.log 2 m + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hm_lt : m < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) m
  have hpow_le : 2 ^ (k - 1) ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hosc_k : argOsc f 1 ≤ 2 * Real.pi * (2 : ℝ) ^ k := by
    have hZle : (Z.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hZcard
    have hmlt' : (m : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hm_lt
    calc argOsc f 1 ≤ Real.pi * ((Z.card : ℝ) + 1) := hoscZ
      _ ≤ Real.pi * (2 * (m : ℝ) + 1) := by nlinarith [Real.pi_pos]
      _ ≤ 2 * Real.pi * (2 : ℝ) ^ k := by nlinarith [Real.pi_pos]
  have harea_f : ENNReal.ofReal (1 / (100 * (k : ℝ))) ≤
      volume {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re} :=
    nps_osc_area_bound hk1 hR hfdiff hf0 hFrnz hosc_k
  -- Scale `{w | ‖w‖ < 1 ∧ 0 < (f w).re}` by `r` into `{w | ‖∏ i, (w - z i)‖ < 1}`.
  have hsub : ((r : ℝ) • {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re}) ⊆
      {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
    rintro _ ⟨w, ⟨hw1, hfw⟩, rfl⟩
    have hrw_lt : ‖(r : ℝ) • w‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      calc r * ‖w‖ < (1 / 2) * 1 := mul_lt_mul'' hr2 hw1 hr0.le (norm_nonneg w)
        _ = 1 / 2 := mul_one _
    have hrw_ball : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right]
      rw [← Complex.real_smul]
      linarith
    have hq_lt : ‖∏ j : Fin m, ((r : ℝ) • w - ξ j)‖ < 1 := by
      rw [Complex.real_smul]
      exact (hFpos ((r : ℂ) * w) hrw_ball).mp hfw
    have hpow5 : ‖∏ i, ((r : ℝ) • w - z i)‖ ^ 5 < 1 :=
      lt_of_le_of_lt (hpush _ hrw_lt) hq_lt
    change ‖∏ i, ((r : ℝ) • w - z i)‖ < 1
    by_contra hge
    have hge' : 1 ≤ ‖∏ i, ((r : ℝ) • w - z i)‖ := le_of_not_gt hge
    have : (1 : ℝ) ≤ ‖∏ i, ((r : ℝ) • w - z i)‖ ^ 5 := one_le_pow₀ hge'
    linarith
  have hvol_smul : volume ((r : ℝ) • {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re}) =
      ENNReal.ofReal (r ^ 2) * volume {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re} := by
    rw [Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg r)]
  -- Compare `(1 / 12800) / Real.log n` with `r^2 * (1 / (100 * k))`.
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n)
  have hk_le : (k : ℝ) ≤ 8 * Real.log (n : ℝ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog5_lt : Real.log 5 < 3 * Real.log 2 := by
      have : (5 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
      calc Real.log 5 < Real.log ((2 : ℝ) ^ (3 : ℕ)) := Real.log_lt_log (by norm_num) this
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; ring
    have hpow_log : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      calc ((k - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (k - 1)) := by
            rw [Real.log_pow]
        _ ≤ Real.log (m : ℝ) := Real.log_le_log hpos (by exact_mod_cast hpow_le)
    have hm_log : Real.log (m : ℝ) = Real.log 5 + Real.log (n : ℝ) := by
      have hm_eq : (m : ℝ) = 5 * (n : ℝ) := by exact_mod_cast rfl
      rw [hm_eq, Real.log_mul (by norm_num) (by exact_mod_cast (by omega : n ≠ 0))]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hlog2_gt : (5 / 8 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hk_log2 : (k : ℝ) * Real.log 2 ≤ 5 * Real.log (n : ℝ) := by
      nlinarith [hk_cast, hpow_log, hm_log, hlog2_le, hlog5_lt]
    nlinarith [hk_log2, hlog2_gt, hlogn_pos]
  have hconst_le : (1 / 12800 : ℝ) / Real.log (n : ℝ) ≤ r ^ 2 * (1 / (100 * (k : ℝ))) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr2_ge : (1 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
    have h1 : 1 / (800 * Real.log (n : ℝ)) ≤ 1 / (100 * (k : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    calc (1 / 12800 : ℝ) / Real.log (n : ℝ)
        = (1 / 16 : ℝ) * (1 / (800 * Real.log (n : ℝ))) := by ring
      _ ≤ r ^ 2 * (1 / (100 * (k : ℝ))) := by
          exact mul_le_mul hr2_ge h1 (by positivity) (by positivity)
  calc ENNReal.ofReal ((1 / 12800 : ℝ) / Real.log (n : ℝ))
      ≤ ENNReal.ofReal (r ^ 2 * (1 / (100 * (k : ℝ)))) := ENNReal.ofReal_le_ofReal hconst_le
    _ = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (1 / (100 * (k : ℝ))) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (r ^ 2) * volume {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re} :=
        mul_le_mul_right harea_f _
    _ = volume ((r : ℝ) • {w : ℂ | ‖w‖ < 1 ∧ 0 < (f w).re}) := hvol_smul.symm
    _ ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := measure_mono hsub

end Erdos116Log
