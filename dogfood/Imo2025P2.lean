/-
Statement from Compfiles (Imo2025P2.lean, Apache-2.0, author Joseph Myers; imported from
jsm28/IMOLean), restated with `theorem` and `import Mathlib` so that the Aquifer `check` tool can
elaborate it. Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12, by coordinates.
-/
import Mathlib

/-!
# International Mathematical Olympiad 2025, Problem 2

Let Ω and Γ be circles with centres M and N, respectively, such that
the radius of Ω is less than the radius of Γ. Suppose Ω and Γ intersect
at two distinct points A and B. Line MN intersects Ω at C and Γ at D,
so that C, M, N, D lie on MN in that order. Let P be the circumcentre
of triangle ACD. Line AP meets Ω again at E ≠ A and meets Γ again at
F ≠ A. Let H be the orthocentre of triangle PMN.

Prove that the line through H parallel to AP is tangent to the circumcircle
of triangle BEF.
-/

/-
Proof sketch (coordinates).
1. Take MN as the x-axis and the foot O of A on MN as the origin: A = (0, a), M = (m, 0),
   N = (n, 0) with a > 0, m < n (`exists_plane_coords` gives the orthonormal frame).
2. B is the reflection of A: B = (0, -a). Put s = r - m and t = R - n (r, R the radii); then
   m = (a² - s²)/2s, r = (a² + s²)/2s and likewise for n, R. The order C, M, N, D and r < R give
   t < s and st < a².
3. Every point is rational in a, s, t: C = (-s, 0), D = (a²/t, 0),
   P = ((a² - st)/2t, a(t - s)/2t), E = A + λ(P - A), F = A + μ(P - A) with
   λ = 2t(a² + st)/(s(a² + t²)), μ = 2(a² + st)/(a² + s²), H = (x_P, a(t - s)/2s), and the
   circumcenter of BEF is Q = ((a² - st)(s + t)/4st, -(a² + st)²/4ast) (`alg`).
4. B, E, F are not collinear (`alg_det`), and the distance from Q to the line through H
   parallel to AP equals QB (`alg_identity`). The tangency point is the foot T of Q on that line.
-/

open scoped RealInnerProductSpace
open Affine EuclideanGeometry Module

namespace Imo2025P2Dogfood

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]

/-- In a two-dimensional real inner product space, every unit vector `e₁` has a unit vector
`e₂` orthogonal to it, and `e₁, e₂` are coordinates: every vector is
`⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂`. Use it to turn a plane geometry problem into coordinates. -/
theorem exists_plane_coords (e₁ : V) (h₁ : ‖e₁‖ = 1) :
    ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ∀ v : V, v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  have hK : finrank ℝ (ℝ ∙ e₁)ᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁)
    have hne : e₁ ≠ 0 := by rintro rfl; simp at h₁
    rw [finrank_span_singleton hne, Fact.out (p := finrank ℝ V = 2)] at h
    omega
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ e₁)ᗮ, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot
    (by intro h; rw [h] at hK; simp at hK)
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  set e₂ := ‖w‖⁻¹ • w with he₂
  have h₂ : ‖e₂‖ = 1 := by rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  have h₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [he₂, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]
  refine ⟨e₂, h₂, h₁₂, fun v => ?_⟩
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁₂, real_inner_comm e₁ e₂, h₁, h₂]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp [Fact.out (p := finrank ℝ V = 2)])
  let b := OrthonormalBasis.mk hon hsp.ge
  have := b.sum_repr' v
  simp only [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  rw [real_inner_comm v e₁, real_inner_comm v e₂] at this
  exact this.symm


/-- A homogeneous 2×2 linear system with nonzero determinant has only the zero solution. -/
theorem eq_zero_of_two_linear {α₁ β₁ α₂ β₂ x y : ℝ} (h₁ : α₁ * x + β₁ * y = 0)
    (h₂ : α₂ * x + β₂ * y = 0) (hd : α₁ * β₂ - β₁ * α₂ ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : x * (α₁ * β₂ - β₁ * α₂) = 0 := by linear_combination β₂ * h₁ - β₁ * h₂
  have hy : y * (α₁ * β₂ - β₁ * α₂) = 0 := by linear_combination α₁ * h₂ - α₂ * h₁
  exact ⟨(mul_eq_zero.1 hx).resolve_right hd, (mul_eq_zero.1 hy).resolve_right hd⟩

/-- The circumcenter of `BEF` and the tangency identity of IMO 2025 P2 in the coordinates of
`alg` (`A = (0, a)`, `B = (0, -a)`). -/
theorem alg_tangent (a s t xQ yQ : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < a ^ 2 - s * t) (hst : 0 < s - t)
    (h1 : xQ ^ 2 + (yQ + a) ^ 2 =
      (xQ - (a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2))) ^ 2 +
      (yQ + a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) ^ 2)
    (h2 : xQ ^ 2 + (yQ + a) ^ 2 =
      (xQ - (a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2))) ^ 2 +
      (yQ + a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) ^ 2) :
    xQ = (a ^ 2 - s * t) * (s + t) / (4 * s * t) ∧ yQ = -(a ^ 2 + s * t) ^ 2 / (4 * a * s * t) := by
  have ha2 : 0 < a ^ 2 + s ^ 2 := by positivity
  have ha3 : 0 < a ^ 2 + t ^ 2 := by positivity
  -- linear equations: (E - B) · (Q - Q₀) = 0, (F - B) · (Q - Q₀) = 0
  have l1 : (a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) *
        (xQ - (a ^ 2 - s * t) * (s + t) / (4 * s * t)) +
      (a - a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) *
        (yQ - -(a ^ 2 + s * t) ^ 2 / (4 * a * s * t)) = 0 := by
    linear_combination (norm := skip) h1 / 2
    field_simp; ring
  have l2 : (a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2)) *
        (xQ - (a ^ 2 - s * t) * (s + t) / (4 * s * t)) +
      (a - a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) *
        (yQ - -(a ^ 2 + s * t) ^ 2 / (4 * a * s * t)) = 0 := by
    linear_combination (norm := skip) h2 / 2
    field_simp; ring
  have hdet : (a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) *
        (a - a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) -
      (a - a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) *
        ((a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2))) ≠ 0 := by
    rw [show (a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) *
        (a - a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) -
      (a - a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) *
        ((a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2))) =
      -(2 * a * (a ^ 2 - s * t) ^ 2 * (a ^ 2 + s * t) * (s - t) /
        (s * t * (a ^ 2 + s ^ 2) * (a ^ 2 + t ^ 2))) by field_simp; ring, neg_ne_zero]
    positivity
  obtain ⟨hx, hy⟩ := eq_zero_of_two_linear l1 l2 hdet
  exact ⟨sub_eq_zero.1 hx, sub_eq_zero.1 hy⟩

/-- `B, E, F` of IMO 2025 P2 are not collinear (coordinates as in `alg_tangent`). -/
theorem alg_det (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < a ^ 2 - s * t) (hst : 0 < s - t) :
    ((a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) - 0) *
        (-(a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) - -a) -
      (-(a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) - -a) *
        ((a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2)) - 0) ≠ 0 := by
  have ha2 : 0 < a ^ 2 + s ^ 2 := by positivity
  have ha3 : 0 < a ^ 2 + t ^ 2 := by positivity
  rw [show ((a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) - 0) *
        (-(a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) - -a) -
      (-(a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) - -a) *
        ((a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2)) - 0) =
      -(2 * a * (a ^ 2 - s * t) ^ 2 * (a ^ 2 + s * t) * (s - t) /
        (s * t * (a ^ 2 + s ^ 2) * (a ^ 2 + t ^ 2))) by field_simp; ring, neg_ne_zero]
  positivity

/-- The tangency identity of IMO 2025 P2: the distance from the circumcenter `Q` of `BEF` to the
line through `H` parallel to `AP` equals the circumradius (squared, times `‖P - A‖²`). -/
theorem alg_identity (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    (-((a ^ 2 - s * t) * (s + t) / (4 * s * t) - (a ^ 2 - s * t) / (2 * t)) *
        (a * (t - s) / (2 * t) - a) +
      (-(a ^ 2 + s * t) ^ 2 / (4 * a * s * t) - a * (t - s) / (2 * s)) *
        ((a ^ 2 - s * t) / (2 * t))) ^ 2 =
    (((a ^ 2 - s * t) / (2 * t)) ^ 2 + (a * (t - s) / (2 * t) - a) ^ 2) *
      (((a ^ 2 - s * t) * (s + t) / (4 * s * t)) ^ 2 +
        (-(a ^ 2 + s * t) ^ 2 / (4 * a * s * t) + a) ^ 2) := by
  field_simp
  ring


set_option maxHeartbeats 1000000 in
/-- Coordinates of IMO 2025 P2 (origin at the foot of `AB` on `MN`, `MN` the x-axis,
`A = (0, a)`), solved: the points are rational in `a`, `s = r - m`, `t = R - n`. -/
theorem alg (a m n r R xB yB xC xD xP yP lam mu xH yH : ℝ)
    (ha : 0 < a) (hmn : m < n) (hrR : r < R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hAM : m ^ 2 + a ^ 2 = r ^ 2) (hAN : n ^ 2 + a ^ 2 = R ^ 2)
    (hBM : (xB - m) ^ 2 + yB ^ 2 = r ^ 2) (hBN : (xB - n) ^ 2 + yB ^ 2 = R ^ 2)
    (hBA : ¬ (xB = 0 ∧ yB = a))
    (hC : (xC - m) ^ 2 = r ^ 2) (hCM : xC < m) (hD : (xD - n) ^ 2 = R ^ 2) (hDN : n < xD)
    (hP1 : (xP - xC) ^ 2 + yP ^ 2 = xP ^ 2 + (yP - a) ^ 2)
    (hP2 : (xP - xD) ^ 2 + yP ^ 2 = (xP - xC) ^ 2 + yP ^ 2)
    (hE : (lam * xP - m) ^ 2 + (a + lam * (yP - a)) ^ 2 = r ^ 2) (hlam : lam ≠ 0)
    (hF : (mu * xP - n) ^ 2 + (a + mu * (yP - a)) ^ 2 = R ^ 2) (hmu : mu ≠ 0)
    (hH1 : xH = xP) (hH2 : (xH - m) * (xP - n) + yH * yP = 0) :
    xB = 0 ∧ yB = -a ∧ 0 < xP ^ 2 + (yP - a) ^ 2 ∧
    (lam * xP - xB) * (a + mu * (yP - a) - yB) - (a + lam * (yP - a) - yB) * (mu * xP - xB) ≠ 0 ∧
    ∀ xQ yQ : ℝ,
      (xQ - xB) ^ 2 + (yQ - yB) ^ 2 = (xQ - lam * xP) ^ 2 + (yQ - (a + lam * (yP - a))) ^ 2 →
      (xQ - xB) ^ 2 + (yQ - yB) ^ 2 = (xQ - mu * xP) ^ 2 + (yQ - (a + mu * (yP - a))) ^ 2 →
      (-(xQ - xH) * (yP - a) + (yQ - yH) * xP) ^ 2 =
        (xP ^ 2 + (yP - a) ^ 2) * ((xQ - xB) ^ 2 + (yQ - yB) ^ 2) := by
  -- B is the reflection of A in MN
  have hxB : xB = 0 := by
    have : xB * (n - m) = 0 := by linear_combination (hBM - hBN - hAM + hAN) / 2
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by linarith)
  subst hxB
  have hyB : yB = -a := by
    have : (yB - a) * (yB + a) = 0 := by linear_combination hBM - hAM
    rcases mul_eq_zero.1 this with h | h
    · exact absurd ⟨rfl, by linarith⟩ hBA
    · linarith
  subst hyB
  -- parameters s = r - m, t = R - n
  obtain ⟨s, hs, rfl, rfl⟩ : ∃ s, 0 < s ∧ m = (a ^ 2 - s ^ 2) / (2 * s) ∧
      r = (a ^ 2 + s ^ 2) / (2 * s) := by
    have hrm : m < r := by nlinarith [sq_nonneg (r - m), sq_nonneg (r + m)]
    have hs : r - m ≠ 0 := by linarith
    refine ⟨r - m, by linarith, ?_, ?_⟩ <;> field_simp <;> linear_combination -hAM
  obtain ⟨t, ht, rfl, rfl⟩ : ∃ t, 0 < t ∧ n = (a ^ 2 - t ^ 2) / (2 * t) ∧
      R = (a ^ 2 + t ^ 2) / (2 * t) := by
    have hrn : n < R := by nlinarith [sq_nonneg (R - n), sq_nonneg (R + n)]
    have hs : R - n ≠ 0 := by linarith
    refine ⟨R - n, by linarith, ?_, ?_⟩ <;> field_simp <;> linear_combination -hAN
  have hts : t < s := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hmn
    have e : (s - t) * (2 * (a ^ 2 + s * t)) = (a ^ 2 - t ^ 2) * (2 * s) - (a ^ 2 - s ^ 2) * (2 * t) := by
      ring
    have : 0 < (s - t) * (2 * (a ^ 2 + s * t)) := by linarith
    have := (pos_iff_pos_of_mul_pos this).2 (by positivity)
    linarith
  have hast : s * t < a ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hrR
    have e : (s - t) * (2 * (a ^ 2 - s * t)) = (a ^ 2 + t ^ 2) * (2 * s) - (a ^ 2 + s ^ 2) * (2 * t) := by
      ring
    have : 0 < (s - t) * (2 * (a ^ 2 - s * t)) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 (by linarith)
    linarith
  have ha2 : 0 < a ^ 2 + s ^ 2 := by positivity
  have ha3 : 0 < a ^ 2 + t ^ 2 := by positivity
  -- C and D
  obtain rfl : xC = -s := by
    have h : (xC - (a ^ 2 - s ^ 2) / (2 * s) + (a ^ 2 + s ^ 2) / (2 * s)) *
        (xC - (a ^ 2 - s ^ 2) / (2 * s) - (a ^ 2 + s ^ 2) / (2 * s)) = 0 := by
      linear_combination hC
    rcases mul_eq_zero.1 h with h | h
    · rw [show xC = (a ^ 2 - s ^ 2) / (2 * s) - (a ^ 2 + s ^ 2) / (2 * s) by linarith]
      field_simp; ring
    · have : 0 < (a ^ 2 + s ^ 2) / (2 * s) := by positivity
      linarith
  obtain rfl : xD = a ^ 2 / t := by
    have h : (xD - (a ^ 2 - t ^ 2) / (2 * t) + (a ^ 2 + t ^ 2) / (2 * t)) *
        (xD - (a ^ 2 - t ^ 2) / (2 * t) - (a ^ 2 + t ^ 2) / (2 * t)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.1 h with h | h
    · have : 0 < (a ^ 2 + t ^ 2) / (2 * t) := by positivity
      linarith
    · rw [show xD = (a ^ 2 - t ^ 2) / (2 * t) + (a ^ 2 + t ^ 2) / (2 * t) by linarith]
      field_simp; ring
  -- P, the circumcenter of ACD
  obtain rfl : xP = (a ^ 2 - s * t) / (2 * t) := by
    have h : (a ^ 2 / t + s) * (2 * xP - (a ^ 2 / t - s)) = 0 := by linear_combination -hP2
    rcases mul_eq_zero.1 h with h | h
    · have : 0 < a ^ 2 / t + s := by positivity
      linarith
    · rw [show xP = (a ^ 2 / t - s) / 2 by linarith]
      field_simp
  obtain rfl : yP = a * (t - s) / (2 * t) := by
    rw [← mul_right_inj' (show (2 * a) ≠ 0 by positivity),
      show 2 * a * yP = a ^ 2 - s ^ 2 - 2 * s * ((a ^ 2 - s * t) / (2 * t)) by linear_combination hP1]
    field_simp; ring
  -- E and F, the second intersections of AP with the circles
  have hv : 0 < ((a ^ 2 - s * t) / (2 * t)) ^ 2 + (a * (t - s) / (2 * t) - a) ^ 2 := by
    rw [show a * (t - s) / (2 * t) - a = -(a * (s + t) / (2 * t)) by field_simp; ring, neg_sq]
    positivity
  obtain rfl : lam = 2 * t * (a ^ 2 + s * t) / (s * (a ^ 2 + t ^ 2)) := by
    have h : lam * (lam * (((a ^ 2 - s * t) / (2 * t)) ^ 2 + (a * (t - s) / (2 * t) - a) ^ 2)
        - 2 * ((a ^ 2 - s ^ 2) / (2 * s)) * ((a ^ 2 - s * t) / (2 * t))
        + 2 * a * (a * (t - s) / (2 * t) - a)) = 0 := by linear_combination hE - hAM
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hlam
    rw [← mul_right_inj' hv.ne', mul_comm _ lam, show lam * _ = 
      2 * ((a ^ 2 - s ^ 2) / (2 * s)) * ((a ^ 2 - s * t) / (2 * t))
        - 2 * a * (a * (t - s) / (2 * t) - a) by linear_combination h]
    field_simp; ring
  obtain rfl : mu = 2 * (a ^ 2 + s * t) / (a ^ 2 + s ^ 2) := by
    have h : mu * (mu * (((a ^ 2 - s * t) / (2 * t)) ^ 2 + (a * (t - s) / (2 * t) - a) ^ 2)
        - 2 * ((a ^ 2 - t ^ 2) / (2 * t)) * ((a ^ 2 - s * t) / (2 * t))
        + 2 * a * (a * (t - s) / (2 * t) - a)) = 0 := by linear_combination hF - hAN
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hmu
    rw [← mul_right_inj' hv.ne', mul_comm _ mu, show mu * _ = 
      2 * ((a ^ 2 - t ^ 2) / (2 * t)) * ((a ^ 2 - s * t) / (2 * t))
        - 2 * a * (a * (t - s) / (2 * t) - a) by linear_combination h]
    field_simp; ring
  -- H, the orthocenter of PMN
  subst hH1
  obtain rfl : yH = a * (t - s) / (2 * s) := by
    have hyP : a * (t - s) / (2 * t) ≠ 0 := div_ne_zero (mul_ne_zero ha.ne' (by linarith))
      (by positivity)
    rw [← mul_right_inj' hyP, mul_comm _ yH, show yH * _ = -(((a ^ 2 - s * t) / (2 * t) -
      (a ^ 2 - s ^ 2) / (2 * s)) * ((a ^ 2 - s * t) / (2 * t) - (a ^ 2 - t ^ 2) / (2 * t)))
      by linear_combination hH2]
    field_simp; ring
  have hu : 0 < a ^ 2 - s * t := by linarith
  have hst : 0 < s - t := by linarith
  refine ⟨rfl, rfl, hv, ?_⟩
  clear hE hF hAM hAN hBM hBN hC hD hCM hDN hP1 hP2 hmn hrR hr hR hBA hH2 hlam hmu hv
  have exE : 2 * t * (a ^ 2 + s * t) / (s * (a ^ 2 + t ^ 2)) * ((a ^ 2 - s * t) / (2 * t)) =
      (a ^ 4 - s ^ 2 * t ^ 2) / (s * (a ^ 2 + t ^ 2)) := by field_simp; ring
  have eyE : a + 2 * t * (a ^ 2 + s * t) / (s * (a ^ 2 + t ^ 2)) * (a * (t - s) / (2 * t) - a) =
      -(a * t * (a ^ 2 + s ^ 2) / (s * (a ^ 2 + t ^ 2))) := by field_simp; ring
  have exF : 2 * (a ^ 2 + s * t) / (a ^ 2 + s ^ 2) * ((a ^ 2 - s * t) / (2 * t)) =
      (a ^ 4 - s ^ 2 * t ^ 2) / (t * (a ^ 2 + s ^ 2)) := by field_simp; ring
  have eyF : a + 2 * (a ^ 2 + s * t) / (a ^ 2 + s ^ 2) * (a * (t - s) / (2 * t) - a) =
      -(a * s * (a ^ 2 + t ^ 2) / (t * (a ^ 2 + s ^ 2))) := by field_simp; ring
  rw [exE, eyE, exF, eyF]
  refine ⟨?_, fun xQ yQ h1 h2 => ?_⟩
  · exact alg_det a s t ha hs ht hu hst
  obtain ⟨rfl, rfl⟩ := alg_tangent a s t xQ yQ ha hs ht hu hst (by linear_combination h1)
    (by linear_combination h2)
  linear_combination alg_identity a s t ha hs ht

end Plane

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

theorem imo2025_p2 {M N A B C D P E F H : Pt} {Ω Γ : Sphere Pt}
    (Ω_center_eq_M : Ω.center = M) (Γ_center_eq_N : Γ.center = N)
    (Ω_radius_lt_Γ_radius : Ω.radius < Γ.radius)
    (A_mem_inter : A ∈ (Ω ∩ Γ : Set Pt)) (B_mem_inter : B ∈ (Ω ∩ Γ : Set Pt))
    (A_ne_B : A ≠ B) (M_ne_N : M ≠ N)
    (C_mem_inter : C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt))
    (D_mem_inter : D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt))
    (sbtw_C_M_N_D : [C, M, N, D].Sbtw ℝ)
    (affineIndependent_ACD : AffineIndependent ℝ ![A, C, D])
    (P_eq_circumcenter :
      P = (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).circumcenter)
    (E_mem_inter : E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt)) (E_ne_A : E ≠ A)
    (F_mem_inter : F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt)) (F_ne_A : F ≠ A)
    (affineIndependent_PMN : AffineIndependent ℝ ![P, M, N])
    (H_eq_orthocenter :
      H = Triangle.orthocenter (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt)) :
    ∃ affineIndependent_BEF : AffineIndependent ℝ ![B, E, F],
      (⟨_, affineIndependent_BEF⟩ : Triangle ℝ Pt).circumsphere.IsTangent
        (AffineSubspace.mk' H line[ℝ, A, P].direction) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  obtain ⟨hAΩ, hAΓ⟩ := A_mem_inter
  obtain ⟨hBΩ, hBΓ⟩ := B_mem_inter
  obtain ⟨hCl, hCΩ⟩ := C_mem_inter
  obtain ⟨hDl, hDΓ⟩ := D_mem_inter
  obtain ⟨hEl, hEΩ⟩ := E_mem_inter
  obtain ⟨hFl, hFΓ⟩ := F_mem_inter
  simp only [Metric.mem_sphere, Ω_center_eq_M, Γ_center_eq_N] at hAΩ hAΓ hBΩ hBΓ hCΩ hDΓ hEΩ hFΓ
  simp only [SetLike.mem_coe] at hCl hDl hEl hFl
  -- the coordinate system: e₁ along MN, origin O the foot of A on MN
  have hd : 0 < dist M N := dist_pos.2 M_ne_N
  set e₁ : V := (dist M N)⁻¹ • (N -ᵥ M) with he₁_def
  have hNM : N -ᵥ M = dist M N • e₁ := by
    rw [he₁_def, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have he₁ : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, ← dist_eq_norm_vsub V,
      dist_comm N M, inv_mul_cancel₀ hd.ne']
  clear_value e₁
  obtain ⟨f₂, hf₂, h1f, hcoF⟩ := exists_plane_coords e₁ he₁
  set O : Pt := ⟪A -ᵥ M, e₁⟫ • e₁ +ᵥ M with hO
  obtain ⟨e₂, he₂, h12, hco, hApos⟩ : ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      (∀ v : V, v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂) ∧ 0 ≤ ⟪A -ᵥ O, e₂⟫ := by
    rcases le_total 0 ⟪A -ᵥ O, f₂⟫ with h | h
    · exact ⟨f₂, hf₂, h1f, hcoF, h⟩
    · refine ⟨-f₂, by rw [norm_neg, hf₂], by rw [inner_neg_right, h1f, neg_zero],
        fun v => ?_, by rw [inner_neg_right]; linarith⟩
      rw [inner_neg_right, neg_smul, smul_neg, neg_neg]
      exact hcoF v
  set X : Pt → ℝ := fun p => ⟪p -ᵥ O, e₁⟫ with hX
  set Y : Pt → ℝ := fun p => ⟪p -ᵥ O, e₂⟫ with hY
  have hXv : ∀ p q : Pt, ⟪p -ᵥ q, e₁⟫ = X p - X q := fun p q => by
    rw [← vsub_sub_vsub_cancel_right p q O, inner_sub_left]
  have hYv : ∀ p q : Pt, ⟪p -ᵥ q, e₂⟫ = Y p - Y q := fun p q => by
    rw [← vsub_sub_vsub_cancel_right p q O, inner_sub_left]
  have hvs : ∀ p q : Pt, p -ᵥ q = (X p - X q) • e₁ + (Y p - Y q) • e₂ := fun p q => by
    rw [← hXv, ← hYv]; exact hco _
  have hinner : ∀ u v : V, ⟪u, v⟫ = ⟪u, e₁⟫ * ⟪v, e₁⟫ + ⟪u, e₂⟫ * ⟪v, e₂⟫ := fun u v => by
    conv_lhs => rw [hco u, hco v]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h12,
      real_inner_comm e₁ e₂, real_inner_self_eq_norm_sq, he₁, he₂, RCLike.conj_to_real]
    ring
  have hin : ∀ p q p' q' : Pt, ⟪p -ᵥ q, p' -ᵥ q'⟫ =
      (X p - X q) * (X p' - X q') + (Y p - Y q) * (Y p' - Y q') := fun p q p' q' => by
    rw [hinner, hXv, hXv, hYv, hYv]
  have hdist : ∀ p q : Pt, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := fun p q => by
    rw [dist_eq_norm_vsub V, ← real_inner_self_eq_norm_sq, hin]; ring
  have hext : ∀ p q : Pt, X p = X q → Y p = Y q → p = q := fun p q h1 h2 => by
    rw [← vsub_eq_zero_iff_eq, hvs, h1, h2]; simp
  have hline : ∀ p q x : Pt, x ∈ line[ℝ, p, q] →
      ∃ τ : ℝ, X x = X p + τ * (X q - X p) ∧ Y x = Y p + τ * (Y q - Y p) := by
    intro p q x hx
    obtain ⟨τ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hx
    refine ⟨τ, ?_, ?_⟩
    · rw [← sub_eq_iff_eq_add', ← hXv, AffineMap.lineMap_vsub_left, inner_smul_left, hXv]; rfl
    · rw [← sub_eq_iff_eq_add', ← hYv, AffineMap.lineMap_vsub_left, inner_smul_left, hYv]; rfl
  have hlm : ∀ (p q : Pt) (τ : ℝ), X (AffineMap.lineMap p q τ) = X p + τ * (X q - X p) ∧
      Y (AffineMap.lineMap p q τ) = Y p + τ * (Y q - Y p) := fun p q τ => by
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_iff_eq_add', ← hXv, AffineMap.lineMap_vsub_left, inner_smul_left, hXv]; rfl
    · rw [← sub_eq_iff_eq_add', ← hYv, AffineMap.lineMap_vsub_left, inner_smul_left, hYv]; rfl
  -- coordinates of A, M, N
  have hXA : X A = 0 := by
    show ⟪A -ᵥ O, e₁⟫ = 0
    rw [hO, vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁]
    ring
  have hYM : Y M = 0 := by
    show ⟪M -ᵥ O, e₂⟫ = 0
    rw [hO, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, inner_neg_left, real_inner_smul_left, h12]
    ring
  have hYN : Y N = 0 := by
    have h := hYv N M
    rw [hNM, real_inner_smul_left, h12, hYM] at h
    linarith
  have hXN : X N = X M + dist M N := by
    have h := hXv N M
    rw [hNM, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁] at h
    linarith
  have hmn : X M < X N := by linarith
  -- B is the reflection of A; A is off the line MN
  have hBM : (X B - X M) ^ 2 + Y B ^ 2 = Ω.radius ^ 2 := by
    have h := hdist B M; rw [hBΩ, hYM] at h; linear_combination -h
  have hBN : (X B - X N) ^ 2 + Y B ^ 2 = Γ.radius ^ 2 := by
    have h := hdist B N; rw [hBΓ, hYN] at h; linear_combination -h
  have hAM : X M ^ 2 + Y A ^ 2 = Ω.radius ^ 2 := by
    have h := hdist A M; rw [hAΩ, hYM, hXA] at h; linear_combination -h
  have hAN : X N ^ 2 + Y A ^ 2 = Γ.radius ^ 2 := by
    have h := hdist A N; rw [hAΓ, hYN, hXA] at h; linear_combination -h
  have hBA : ¬ (X B = 0 ∧ Y B = Y A) := fun ⟨h1, h2⟩ => A_ne_B (hext _ _ (by rw [hXA, h1]) h2.symm)
  have ha : 0 < Y A := by
    refine lt_of_le_of_ne hApos fun (h0 : 0 = Y A) => hBA ?_
    have hxB : X B * (X N - X M) = 0 := by linear_combination (hBM - hBN - hAM + hAN) / 2
    have hxB := (mul_eq_zero.1 hxB).resolve_right (by linarith)
    refine ⟨hxB, ?_⟩
    rw [hxB] at hBM
    have : Y B ^ 2 = 0 := by rw [← h0] at hAM; linear_combination hBM - hAM
    rw [← h0]; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  -- C and D on the line MN, in the order C, M, N, D
  have hYC : Y C = 0 := by
    obtain ⟨τ, -, h⟩ := hline M N C hCl; rw [h, hYM, hYN]; ring
  have hYD : Y D = 0 := by
    obtain ⟨τ, -, h⟩ := hline M N D hDl; rw [h, hYM, hYN]; ring
  obtain ⟨hCMN, -, -, hMND⟩ := List.sbtw_four.1 sbtw_C_M_N_D
  have hCM : X C < X M := by
    obtain ⟨⟨τ, ⟨h0, h1⟩, hτ⟩, hMC, -⟩ := hCMN
    have hx := (hlm C N τ).1
    rw [hτ] at hx
    have hne : X C ≠ X M := fun h => hMC (hext _ _ h.symm (by rw [hYM, hYC]))
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exfalso
      by_cases hNC : 0 ≤ X N - X C
      · have : 0 ≤ τ * (X N - X C) := mul_nonneg h0 hNC
        linarith
      · have : (1 - τ) * (X N - X C) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
  have hDN : X N < X D := by
    obtain ⟨⟨τ, ⟨h0, h1⟩, hτ⟩, -, hND⟩ := hMND
    have hx := (hlm M D τ).1
    rw [hτ] at hx
    have hne : X N ≠ X D := fun h => hND (hext _ _ h (by rw [hYN, hYD]))
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exfalso
      by_cases hDM : X D - X M ≤ 0
      · have : τ * (X D - X M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hDM
        linarith
      · have : 0 ≤ (1 - τ) * (X D - X M) := mul_nonneg (by linarith) (by linarith)
        linarith
  have hC : (X C - X M) ^ 2 = Ω.radius ^ 2 := by
    have h := hdist C M; rw [hCΩ, hYM, hYC] at h; linear_combination -h
  have hD : (X D - X N) ^ 2 = Γ.radius ^ 2 := by
    have h := hdist D N; rw [hDΓ, hYN, hYD] at h; linear_combination -h
  -- P, the circumcenter of ACD
  have hPi : ∀ i, dist (![A, C, D] i) P =
      (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).circumradius := fun i => by
    rw [P_eq_circumcenter]
    exact (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius i
  have hPA : dist A P = _ := hPi 0
  have hPC : dist C P = _ := hPi 1
  have hPD : dist D P = _ := hPi 2
  have hP1 : (X P - X C) ^ 2 + Y P ^ 2 = X P ^ 2 + (Y P - Y A) ^ 2 := by
    have h1 := hdist A P
    have h2 := hdist C P
    rw [hPA, hXA] at h1; rw [hPC, hYC] at h2
    linear_combination h1 - h2
  have hP2 : (X P - X D) ^ 2 + Y P ^ 2 = (X P - X C) ^ 2 + Y P ^ 2 := by
    have h1 := hdist C P
    have h2 := hdist D P
    rw [hPC, hYC] at h1; rw [hPD, hYD] at h2
    linear_combination h1 - h2
  -- E and F on the line AP
  obtain ⟨lam, hXE, hYE⟩ := hline A P E hEl
  obtain ⟨mu, hXF, hYF⟩ := hline A P F hFl
  rw [hXA] at hXE hXF
  have hlam : lam ≠ 0 := by
    rintro rfl; exact E_ne_A (hext _ _ (by rw [hXE, hXA]; ring) (by rw [hYE]; ring))
  have hmu : mu ≠ 0 := by
    rintro rfl; exact F_ne_A (hext _ _ (by rw [hXF, hXA]; ring) (by rw [hYF]; ring))
  have hE : (lam * X P - X M) ^ 2 + (Y A + lam * (Y P - Y A)) ^ 2 = Ω.radius ^ 2 := by
    have h := hdist E M; rw [hEΩ, hXE, hYE, hYM] at h; linear_combination -h
  have hF : (mu * X P - X N) ^ 2 + (Y A + mu * (Y P - Y A)) ^ 2 = Γ.radius ^ 2 := by
    have h := hdist F N; rw [hFΓ, hXF, hYF, hYN] at h; linear_combination -h
  -- H, the orthocenter of PMN
  have hH1 : X H = X P := by
    have h : ⟪N -ᵥ M, H -ᵥ P⟫ = 0 := by
      have hHa := Triangle.orthocenter_mem_altitude (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt) (i₁ := 0)
      have hPa := (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt).mem_altitude 0
      rw [← H_eq_orthocenter] at hHa
      refine ((⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt).vectorSpan_isOrtho_altitude_direction
        0).inner_eq ?_ (AffineSubspace.vsub_mem_direction hHa hPa)
      exact vsub_mem_vectorSpan ℝ ⟨2, by decide, rfl⟩ ⟨1, by decide, rfl⟩
    rw [hin, hYN, hYM] at h
    have h' : (X H - X P) * (X N - X M) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 h').resolve_right (by linarith)]
  have hH2 : (X H - X M) * (X P - X N) + Y H * Y P = 0 := by
    have h : ⟪N -ᵥ P, H -ᵥ M⟫ = 0 := by
      have hHa := Triangle.orthocenter_mem_altitude (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt) (i₁ := 1)
      have hMa := (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt).mem_altitude 1
      rw [← H_eq_orthocenter] at hHa
      refine ((⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt).vectorSpan_isOrtho_altitude_direction
        1).inner_eq ?_ (AffineSubspace.vsub_mem_direction hHa hMa)
      exact vsub_mem_vectorSpan ℝ ⟨2, by decide, rfl⟩ ⟨0, by decide, rfl⟩
    rw [hin, hYN, hYM] at h
    linear_combination -h
  -- the computation
  obtain ⟨hxB, hyB, hv, hdet, hQ⟩ := alg (Y A) (X M) (X N) Ω.radius Γ.radius (X B) (Y B) (X C)
    (X D) (X P) (Y P) lam mu (X H) (Y H) ha hmn Ω_radius_lt_Γ_radius (hAΩ ▸ dist_nonneg)
    (hAΓ ▸ dist_nonneg) hAM hAN hBM hBN hBA hC hCM hD hDN hP1 hP2 hE hlam hF hmu hH1 hH2
  have hXE' : X E = lam * X P := by rw [hXE]; ring
  have hXF' : X F = mu * X P := by rw [hXF]; ring
  -- B, E, F form a triangle
  have hind : AffineIndependent ℝ ![B, E, F] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    obtain ⟨w, hw⟩ := (collinear_iff_of_mem (p₀ := B) (by simp)).1 hcol
    obtain ⟨μ₁, hE'⟩ := hw E (by simp)
    obtain ⟨μ₂, hF'⟩ := hw F (by simp)
    have h1 : X E - X B = μ₁ * ⟪w, e₁⟫ := by rw [← hXv, hE', vadd_vsub, real_inner_smul_left]
    have h2 : Y E - Y B = μ₁ * ⟪w, e₂⟫ := by rw [← hYv, hE', vadd_vsub, real_inner_smul_left]
    have h3 : X F - X B = μ₂ * ⟪w, e₁⟫ := by rw [← hXv, hF', vadd_vsub, real_inner_smul_left]
    have h4 : Y F - Y B = μ₂ * ⟪w, e₂⟫ := by rw [← hYv, hF', vadd_vsub, real_inner_smul_left]
    apply hdet
    rw [← hXE', ← hYE, ← hXF', ← hYF, h1, h2, h3, h4]
    ring
  refine ⟨hind, ?_⟩
  -- Q, the circumcenter of BEF
  have hQi : ∀ i, dist (![B, E, F] i)
      (⟨_, hind⟩ : Triangle ℝ Pt).circumcenter = (⟨_, hind⟩ : Triangle ℝ Pt).circumradius :=
    (⟨_, hind⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius
  set Q := (⟨_, hind⟩ : Triangle ℝ Pt).circumcenter with hQdef
  set ρ := (⟨_, hind⟩ : Triangle ℝ Pt).circumradius with hρdef
  have hQB : dist B Q = ρ := hQi 0
  have hQE : dist E Q = ρ := hQi 1
  have hQF : dist F Q = ρ := hQi 2
  have hρ : (X Q - X B) ^ 2 + (Y Q - Y B) ^ 2 = ρ ^ 2 := by
    have h := hdist B Q; rw [hQB] at h; linear_combination -h
  have key := hQ (X Q) (Y Q)
    (by have h1 := hdist B Q; have h2 := hdist E Q
        rw [hQB] at h1; rw [hQE, hXE', hYE] at h2; linear_combination h2 - h1)
    (by have h1 := hdist B Q; have h2 := hdist F Q
        rw [hQB] at h1; rw [hQF, hXF', hYF] at h2; linear_combination h2 - h1)
  -- the tangency point T = Q - k w, w = (-(Y P - Y A), X P) perpendicular to AP
  set k := (-(X Q - X H) * (Y P - Y A) + (Y Q - Y H) * X P) / (X P ^ 2 + (Y P - Y A) ^ 2)
    with hk
  set T : Pt := ((X Q + k * (Y P - Y A)) • e₁ + (Y Q - k * X P) • e₂) +ᵥ O with hT
  have hXT : X T = X Q + k * (Y P - Y A) := by
    show ⟪T -ᵥ O, e₁⟫ = _
    rw [hT, vadd_vsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁, real_inner_comm, h12]
    ring
  have hYT : Y T = Y Q - k * X P := by
    show ⟪T -ᵥ O, e₂⟫ = _
    rw [hT, vadd_vsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₂, h12]
    ring
  refine ⟨T, ?_, ?_, ?_⟩
  · -- T is on the circumcircle
    rw [mem_sphere, Simplex.circumsphere_center, Simplex.circumsphere_radius]
    have hρ0 : 0 ≤ ρ := hQB ▸ dist_nonneg
    refine (sq_eq_sq₀ dist_nonneg hρ0).1 ?_
    rw [hdist, hXT, hYT, ← hρ]
    have e : (X Q + k * (Y P - Y A) - X Q) ^ 2 + (Y Q - k * X P - Y Q) ^ 2 =
        (-(X Q - X H) * (Y P - Y A) + (Y Q - Y H) * X P) ^ 2 / (X P ^ 2 + (Y P - Y A) ^ 2) := by
      rw [hk]; field_simp; ring
    rw [e, key]
    field_simp
  · -- T is on the line through H parallel to AP
    rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton]
    refine ⟨-((X Q - X H) * X P + (Y Q - Y H) * (Y P - Y A)) / (X P ^ 2 + (Y P - Y A) ^ 2), ?_⟩
    rw [hvs, hvs, smul_add, smul_smul, smul_smul, hXT, hYT, hXA, hk]
    congr 2 <;> field_simp <;> ring
  · -- the line is perpendicular to QT
    intro x hx
    rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton] at hx
    obtain ⟨c, hc⟩ := hx
    have hxX : X x = X H + c * (X A - X P) := by
      have h := congrArg (fun u => ⟪u, e₁⟫) hc
      simp only [real_inner_smul_left, hXv] at h
      linarith
    have hxY : Y x = Y H + c * (Y A - Y P) := by
      have h := congrArg (fun u => ⟪u, e₂⟫) hc
      simp only [real_inner_smul_left, hYv] at h
      linarith
    rw [Sphere.mem_orthRadius_iff_inner_left, Simplex.circumsphere_center, hin, hxX, hxY, hXT,
      hYT, hXA, hk]
    field_simp
    ring
