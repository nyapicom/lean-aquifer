/-
Memo entries for plane geometry by coordinates (Aquifer dogfooding, 2026-12).
From the IMO 2025 P2 and Bulgaria 1998 P2 proofs (dogfood/). Apache-2.0.
-/
import Mathlib

open scoped RealInnerProductSpace
open Module

namespace AquiferMemo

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

end Plane

section Frame

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

/-- Cartesian coordinates for plane geometry: for two distinct points `A`, `B` of a Euclidean
plane there are coordinate functions `X`, `Y` with `A = (0, 0)`, `B = (dist A B, 0)` and a chosen
point `Q` in the upper half plane (`0 ≤ Y Q`). Inner products of differences are computed from
coordinates, coordinates are affine along `lineMap`, and a point is determined by its
coordinates. Use it to turn a plane geometry problem with a distinguished segment `AB` into
algebra. From the Bulgaria 1998 P2 proof (dogfood/Bulgaria1998P2.lean). -/
theorem exists_plane_frame (A B Q : Pt) (hAB : A ≠ B) :
    ∃ X Y : Pt → ℝ, X A = 0 ∧ Y A = 0 ∧ X B = dist A B ∧ Y B = 0 ∧ 0 ≤ Y Q ∧
      (∀ p q p' q' : Pt, ⟪p -ᵥ q, p' -ᵥ q'⟫ =
        (X p - X q) * (X p' - X q') + (Y p - Y q) * (Y p' - Y q')) ∧
      (∀ (p q : Pt) (τ : ℝ), X (AffineMap.lineMap p q τ) = X p + τ * (X q - X p) ∧
        Y (AffineMap.lineMap p q τ) = Y p + τ * (Y q - Y p)) ∧
      (∀ p q : Pt, X p = X q → Y p = Y q → p = q) := by
  have hd : 0 < dist A B := dist_pos.2 hAB
  set e₁ : V := (dist A B)⁻¹ • (B -ᵥ A) with he₁_def
  have hBA : B -ᵥ A = dist A B • e₁ := by
    rw [he₁_def, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have he₁ : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd, ← dist_eq_norm_vsub V,
      dist_comm B A, inv_mul_cancel₀ hd.ne']
  clear_value e₁
  obtain ⟨f₂, hf₂, h1f, hcoF⟩ := exists_plane_coords e₁ he₁
  obtain ⟨e₂, he₂, h12, hco, hQpos⟩ : ∃ e₂ : V, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      (∀ v : V, v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂) ∧ 0 ≤ ⟪Q -ᵥ A, e₂⟫ := by
    rcases le_total 0 ⟪Q -ᵥ A, f₂⟫ with h | h
    · exact ⟨f₂, hf₂, h1f, hcoF, h⟩
    · refine ⟨-f₂, by rw [norm_neg, hf₂], by rw [inner_neg_right, h1f, neg_zero],
        fun v => ?_, by rw [inner_neg_right]; linarith⟩
      rw [inner_neg_right, neg_smul, smul_neg, neg_neg]
      exact hcoF v
  refine ⟨fun p => ⟪p -ᵥ A, e₁⟫, fun p => ⟪p -ᵥ A, e₂⟫, ?_, ?_, ?_, ?_, hQpos, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp only [hBA, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
  · simp only [hBA, real_inner_smul_left, h12]; ring
  · intro p q p' q'
    have hv : ∀ (p q : Pt) (e : V), ⟪p -ᵥ q, e⟫ = ⟪p -ᵥ A, e⟫ - ⟪q -ᵥ A, e⟫ := fun p q e => by
      rw [← vsub_sub_vsub_cancel_right p q A, inner_sub_left]
    have hinner : ∀ u v : V, ⟪u, v⟫ = ⟪u, e₁⟫ * ⟪v, e₁⟫ + ⟪u, e₂⟫ * ⟪v, e₂⟫ := fun u v => by
      conv_lhs => rw [hco u, hco v]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h12,
        real_inner_comm e₁ e₂, real_inner_self_eq_norm_sq, he₁, he₂, RCLike.conj_to_real]
      ring
    rw [hinner, hv p q, hv p q, hv p' q', hv p' q']
  · intro p q τ
    have hv : ∀ (e : V), ⟪AffineMap.lineMap p q τ -ᵥ A, e⟫ =
        ⟪p -ᵥ A, e⟫ + τ * (⟪q -ᵥ A, e⟫ - ⟪p -ᵥ A, e⟫) := fun e => by
      rw [← vsub_add_vsub_cancel (AffineMap.lineMap p q τ) p A, AffineMap.lineMap_vsub_left,
        inner_add_left, real_inner_smul_left, ← vsub_sub_vsub_cancel_right q p A, inner_sub_left]
      ring
    exact ⟨hv e₁, hv e₂⟩
  · intro p q h1 h2
    rw [← vsub_left_cancel_iff (p := A), hco (p -ᵥ A), hco (q -ᵥ A)]
    simp only at h1 h2
    rw [h1, h2]

end Frame

section DistanceGeometry

/-- The 3×3 Gram determinant (scaled by 8) of four points with pairwise squared distances
`d01, d02, d03, d12, d13, d23`; equivalently (up to sign and constant factor) the 4-point
Cayley–Menger determinant. Use with `cayleyMengerPoly_eq_zero` to obtain a polynomial relation
among the six pairwise squared distances of any four points in `ℝ²`. -/
def cayleyMengerPoly (d01 d02 d03 d12 d13 d23 : ℝ) : ℝ :=
  let g11 := 2 * d01
  let g22 := 2 * d02
  let g33 := 2 * d03
  let g12 := d01 + d02 - d12
  let g13 := d01 + d03 - d13
  let g23 := d02 + d03 - d23
  g11 * (g22 * g33 - g23 * g23) - g12 * (g12 * g33 - g23 * g13) + g13 * (g12 * g23 - g22 * g13)

/-- Planar Cayley–Menger determinant identity: the six pairwise squared distances of any four
points in `ℝ²` satisfy `cayleyMengerPoly = 0`. Use in plane distance geometry (e.g. few-distance
sets or rigidity) to constrain realizable 4-point distance matrices. -/
theorem cayleyMengerPoly_eq_zero (p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)) :
    cayleyMengerPoly (dist p0 p1 ^ 2) (dist p0 p2 ^ 2) (dist p0 p3 ^ 2)
      (dist p1 p2 ^ 2) (dist p1 p3 ^ 2) (dist p2 p3 ^ 2) = 0 := by
  have hdist : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  dsimp only [cayleyMengerPoly]
  rw [hdist, hdist, hdist, hdist, hdist, hdist]
  set x1 := p1 0 - p0 0
  set y1 := p1 1 - p0 1
  set x2 := p2 0 - p0 0
  set y2 := p2 1 - p0 1
  set x3 := p3 0 - p0 0
  set y3 := p3 1 - p0 1
  have h11 : 2 * ((p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2) = 2 * (x1 * x1 + y1 * y1) := by ring
  have h22 : 2 * ((p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2) = 2 * (x2 * x2 + y2 * y2) := by ring
  have h33 : 2 * ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) = 2 * (x3 * x3 + y3 * y3) := by ring
  have h12 : (p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2 + ((p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2) -
      ((p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2) = 2 * (x1 * x2 + y1 * y2) := by ring
  have h13 : (p0 0 - p1 0) ^ 2 + (p0 1 - p1 1) ^ 2 + ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) -
      ((p1 0 - p3 0) ^ 2 + (p1 1 - p3 1) ^ 2) = 2 * (x1 * x3 + y1 * y3) := by ring
  have h23 : (p0 0 - p2 0) ^ 2 + (p0 1 - p2 1) ^ 2 + ((p0 0 - p3 0) ^ 2 + (p0 1 - p3 1) ^ 2) -
      ((p2 0 - p3 0) ^ 2 + (p2 1 - p3 1) ^ 2) = 2 * (x2 * x3 + y2 * y3) := by ring
  rw [h11, h22, h33, h12, h13, h23]
  ring

/-- Squared-distance Heron identity in `ℝ²`: four times the squared 2×2 determinant (twice the
signed area) of a triangle `(a, b, c)` equals
`4 * d(a, b)² * d(a, c)² - (d(a, b)² + d(a, c)² - d(b, c)²)²`.
Use to prove non-collinearity (`det ≠ 0`) directly from pairwise squared distances. -/
theorem four_mul_plane_det_sq (a b c : EuclideanSpace ℝ (Fin 2)) :
    4 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) ^ 2 =
      4 * (dist a b ^ 2 * dist a c ^ 2) - (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) ^ 2 := by
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq, hsq, hsq]
  ring

/-- Trilateration uniqueness in `ℝ²`: two points with equal squared distances to three
non-collinear points `a, b, c` (nonzero 2×2 determinant) must coincide.
Use whenever a point in the plane is uniquely determined by its distances to three non-collinear
anchor points. -/
theorem eq_of_dist_sq_eq_three {a b c u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0)
    (ha : dist u a ^ 2 = dist v a ^ 2)
    (hb : dist u b ^ 2 = dist v b ^ 2)
    (hc : dist u c ^ 2 = dist v c ^ 2) :
    u = v := by
  have hsq : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq, hsq] at ha hb hc
  have hlin1 : (b 0 - a 0) * (u 0 - v 0) + (b 1 - a 1) * (u 1 - v 1) = 0 := by
    have hid : 2 * ((b 0 - a 0) * (u 0 - v 0) + (b 1 - a 1) * (u 1 - v 1)) =
        ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) - ((u 0 - b 0) ^ 2 + (u 1 - b 1) ^ 2) -
        ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) + ((v 0 - b 0) ^ 2 + (v 1 - b 1) ^ 2) := by ring
    linarith
  have hlin2 : (c 0 - a 0) * (u 0 - v 0) + (c 1 - a 1) * (u 1 - v 1) = 0 := by
    have hid : 2 * ((c 0 - a 0) * (u 0 - v 0) + (c 1 - a 1) * (u 1 - v 1)) =
        ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) - ((u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2) -
        ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) + ((v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2) := by ring
    linarith
  have ⟨hx, hy⟩ := eq_zero_of_two_linear hlin1 hlin2 hdet
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

/-- Planar similarity extension: two indexed families `p, q : ι → ℝ²` with proportional pairwise
distances `dist (q i) (q j) = c * dist (p i) (p j)` (`c > 0`) and three non-collinear points
`p i0, p i1, p i2` (nonzero 2×2 determinant) are related by a global similarity
`f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)` with `f (p i) = q i` for all `i`.
Use to prove two planar point configurations are similar from their distance matrices. -/
theorem exists_dilationEquiv_of_dist_mul {ι : Type*}
    (p q : ι → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i j : ι, dist (q i) (q j) = c * dist (p i) (p j))
    {i0 i1 i2 : ι}
    (hdet :
      (p i1 0 - p i0 0) * (p i2 1 - p i0 1) -
      (p i1 1 - p i0 1) * (p i2 0 - p i0 0) ≠ 0) :
    ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2), ∀ i : ι, f (p i) = q i := by
  let p0 := p i0; let p1 := p i1; let p2 := p i2
  let q0 := q i0; let q1 := q i1; let q2 := q i2
  let u1x := p1 0 - p0 0; let u1y := p1 1 - p0 1
  let u2x := p2 0 - p0 0; let u2y := p2 1 - p0 1
  let v1x := q1 0 - q0 0; let v1y := q1 1 - q0 1
  let v2x := q2 0 - q0 0; let v2y := q2 1 - q0 1
  let D := u1x * u2y - u1y * u2x
  let Dv := v1x * v2y - v1y * v2x
  have hD : D ≠ 0 := hdet
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  have hdist_sq : ∀ i j : ι,
      (q i 0 - q j 0) ^ 2 + (q i 1 - q j 1) ^ 2 =
        c ^ 2 * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by
    intro i j
    rw [← hsq, ← hsq, hdist i j, mul_pow]
  have hv1 : v1x ^ 2 + v1y ^ 2 = c ^ 2 * (u1x ^ 2 + u1y ^ 2) := hdist_sq i1 i0
  have hv2 : v2x ^ 2 + v2y ^ 2 = c ^ 2 * (u2x ^ 2 + u2y ^ 2) := hdist_sq i2 i0
  have hvdot : v1x * v2x + v1y * v2y = c ^ 2 * (u1x * u2x + u1y * u2y) := by
    have h12 := hdist_sq i1 i2
    have hid_v : 2 * (v1x * v2x + v1y * v2y) =
        (v1x ^ 2 + v1y ^ 2) + (v2x ^ 2 + v2y ^ 2) -
        ((q1 0 - q2 0) ^ 2 + (q1 1 - q2 1) ^ 2) := by
      dsimp only [v1x, v1y, v2x, v2y]; ring
    have hid_u : 2 * (u1x * u2x + u1y * u2y) =
        (u1x ^ 2 + u1y ^ 2) + (u2x ^ 2 + u2y ^ 2) -
        ((p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2) := by
      dsimp only [u1x, u1y, u2x, u2y]; ring
    have h2 : 2 * (v1x * v2x + v1y * v2y) = c ^ 2 * (2 * (u1x * u2x + u1y * u2y)) := by
      rw [hid_v, hv1, hv2, h12, hid_u]; ring
    linarith
  have hDv : Dv ≠ 0 := by
    intro h0
    have hlag_v : Dv ^ 2 = (v1x ^ 2 + v1y ^ 2) * (v2x ^ 2 + v2y ^ 2) -
        (v1x * v2x + v1y * v2y) ^ 2 := by
      dsimp only [Dv]; ring
    have hlag_u : D ^ 2 = (u1x ^ 2 + u1y ^ 2) * (u2x ^ 2 + u2y ^ 2) -
        (u1x * u2x + u1y * u2y) ^ 2 := by
      dsimp only [D]; ring
    have hpos : 0 < c ^ 4 * D ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hD)
    have heq : Dv ^ 2 = c ^ 4 * D ^ 2 := by
      rw [hlag_v, hv1, hv2, hvdot, hlag_u]; ring
    rw [h0] at heq
    linarith
  let fFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x =>
    let α := ((x 0 - p0 0) * u2y - (x 1 - p0 1) * u2x) / D
    let β := (u1x * (x 1 - p0 1) - u1y * (x 0 - p0 0)) / D
    WithLp.toLp 2 ![q0 0 + α * v1x + β * v2x, q0 1 + α * v1y + β * v2y]
  let fInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    let α := ((y 0 - q0 0) * v2y - (y 1 - q0 1) * v2x) / Dv
    let β := (v1x * (y 1 - q0 1) - v1y * (y 0 - q0 0)) / Dv
    WithLp.toLp 2 ![p0 0 + α * u1x + β * u2x, p0 1 + α * u1y + β * u2y]
  have hleft : Function.LeftInverse fInv fFun := by
    intro x
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hright : Function.RightInverse fInv fFun := by
    intro y
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hf_dist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (fFun x) (fFun y) = c * dist x y := by
    intro x y
    have hsq_eq : dist (fFun x) (fFun y) ^ 2 = (c * dist x y) ^ 2 := by
      rw [mul_pow, hsq, hsq]
      set dα := ((x 0 - y 0) * u2y - (x 1 - y 1) * u2x) / D
      set dβ := (u1x * (x 1 - y 1) - u1y * (x 0 - y 0)) / D
      have hfx0 : fFun x 0 - fFun y 0 = dα * v1x + dβ * v2x := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_zero, dα, dβ]
        ring
      have hfx1 : fFun x 1 - fFun y 1 = dα * v1y + dβ * v2y := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, dα, dβ]
        ring
      have hux : dα * u1x + dβ * u2x = x 0 - y 0 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      have huy : dα * u1y + dβ * u2y = x 1 - y 1 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      rw [hfx0, hfx1, ← hux, ← huy]
      calc (dα * v1x + dβ * v2x) ^ 2 + (dα * v1y + dβ * v2y) ^ 2
          = dα ^ 2 * (v1x ^ 2 + v1y ^ 2) + 2 * dα * dβ * (v1x * v2x + v1y * v2y) +
            dβ ^ 2 * (v2x ^ 2 + v2y ^ 2) := by ring
        _ = c ^ 2 * (dα ^ 2 * (u1x ^ 2 + u1y ^ 2) + 2 * dα * dβ * (u1x * u2x + u1y * u2y) +
            dβ ^ 2 * (u2x ^ 2 + u2y ^ 2)) := by rw [hv1, hv2, hvdot]; ring
        _ = c ^ 2 * ((dα * u1x + dβ * u2x) ^ 2 + (dα * u1y + dβ * u2y) ^ 2) := by ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)).mp hsq_eq
  let r : NNReal := ⟨c, hc.le⟩
  have hr : r ≠ 0 := by
    intro h
    have : c = 0 := congrArg NNReal.toReal h
    linarith
  let f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2) :=
    DilationEquiv.mk ⟨fFun, fInv, hleft, hright⟩ ⟨r, hr, fun x y => by
      rw [edist_dist, edist_dist, hf_dist x y, ENNReal.ofReal_mul hc.le]
      congr 1
      exact ENNReal.ofReal_eq_coe_nnreal hc.le⟩
  have hf0 : f p0 = q0 := by
    change fFun p0 = q0
    ext k
    fin_cases k <;> simp [fFun]
  have hf1 : f p1 = q1 := by
    change fFun p1 = q1
    ext k
    fin_cases k
    · change q0 0 + (u1x * u2y - u1y * u2x) / D * v1x + (u1x * u1y - u1y * u1x) / D * v2x = q1 0
      field_simp [hD]
      dsimp only [D, v1x]
      ring
    · change q0 1 + (u1x * u2y - u1y * u2x) / D * v1y + (u1x * u1y - u1y * u1x) / D * v2y = q1 1
      field_simp [hD]
      dsimp only [D, v1y]
      ring
  have hf2 : f p2 = q2 := by
    change fFun p2 = q2
    ext k
    fin_cases k
    · change q0 0 + (u2x * u2y - u2y * u2x) / D * v1x + (u1x * u2y - u1y * u2x) / D * v2x = q2 0
      field_simp [hD]
      dsimp only [D, v2x]
      ring
    · change q0 1 + (u2x * u2y - u2y * u2x) / D * v1y + (u1x * u2y - u1y * u2x) / D * v2y = q2 1
      field_simp [hD]
      dsimp only [D, v2y]
      ring
  refine ⟨f, fun i => ?_⟩
  have hwd : ∀ j : ι, dist (f (p i)) (f (p j)) ^ 2 = dist (q i) (q j) ^ 2 := by
    intro j
    change dist (fFun (p i)) (fFun (p j)) ^ 2 = _
    rw [hf_dist, hdist]
  exact eq_of_dist_sq_eq_three hDv
    (by have h := hwd i0; rw [show f (p i0) = q0 from hf0] at h; exact h)
    (by have h := hwd i1; rw [show f (p i1) = q1 from hf1] at h; exact h)
    (by have h := hwd i2; rw [show f (p i2) = q2 from hf2] at h; exact h)

end DistanceGeometry

end AquiferMemo
