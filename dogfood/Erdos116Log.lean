import FormalConjectures.ErdosProblems.«116»

/-!
次: Work 節 2（`dogfood/Erdos116Log.lean` の `circle_poly_holomorphic_log`,
`circle_poly_re_zero_count`, `exists_smooth_arg_on_circle`, `argOsc_le_of_re_zeros`）を証明する。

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
  sorry

/-- For `ξ : Fin m → ℂ` on the unit circle (`m ≥ 1`) and `r ∈ (0, 1)`, the real part of
`z ↦ - ∑ j, Complex.log (1 - (r * z) * conj (ξ j))` vanishes at most `2 * m` times on
`sphere 0 1`. -/
lemma circle_poly_re_zero_count {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ Z : Finset ℂ, Z.card ≤ 2 * m ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        (- ∑ j : Fin m, Complex.log (1 - ((r : ℂ) * z) * starRingEnd ℂ (ξ j))).re = 0 →
        z ∈ Z := by
  sorry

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
  sorry

/-- If `Re f` has at most `Z.card` zeros on `sphere 0 1`, then `argOsc f 1 ≤ π * (Z.card + 1)`. -/
lemma argOsc_le_of_re_zeros {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (f z).re = 0 → z ∈ Z) :
    argOsc f 1 ≤ Real.pi * ((Z.card : ℝ) + 1) := by
  sorry

/- ### Section 3: Holomorphic factorization, Argument Principle, and Cauchy gradient bound -/

/-- Every nonvanishing holomorphic function on an open ball `ball 0 R` admits a holomorphic
logarithm on `ball 0 R`. -/
lemma exists_holomorphic_log_on_ball {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hhnz : ∀ z ∈ Metric.ball (0 : ℂ) R, h z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (g z) = h z := by
  sorry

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
  sorry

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
  sorry

/-- Cauchy imaginary-part gradient bound: if `g` is holomorphic on `ball 0 R'` (`R' > 1`) and
`Im g` has oscillation at most `M` on `sphere 0 1`, then `‖deriv g z‖ ≤ M / δ` for every
`z ∈ ball 0 (1 - δ)`. -/
lemma norm_deriv_le_of_im_osc {R' δ M : ℝ} (hR' : 1 < R') (hδ : 0 < δ) (hM : 0 ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hosc : ∀ w₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ w₂ ∈ Metric.sphere (0 : ℂ) 1,
      (g w₂).im - (g w₁).im ≤ M) :
    ∀ z ∈ Metric.ball (0 : ℂ) (1 - δ), ‖deriv g z‖ ≤ M / δ := by
  sorry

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
