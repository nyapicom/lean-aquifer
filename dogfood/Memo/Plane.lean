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

section DistanceScalingAndAffine

/-- `cayleyMengerPoly` is homogeneous of degree 3 in all six squared distances:
`cayleyMengerPoly (c * d₀₁) ... = c ^ 3 * cayleyMengerPoly d₀₁ ...`. Use when rescaling all
pairwise distances of a 4-point configuration. -/
theorem cayleyMengerPoly_scale (c d01 d02 d03 d12 d13 d23 : ℝ) :
    cayleyMengerPoly (c * d01) (c * d02) (c * d03) (c * d12) (c * d13) (c * d23) =
      c ^ 3 * cayleyMengerPoly d01 d02 d03 d12 d13 d23 := by
  simp only [cayleyMengerPoly]; ring

/-- Affine squared-distance identity in a real inner product space: if
`q₃ = a • q₀ + b • q₁ + c • q₂` with `a + b + c = 1`, then for every point `p`,
`dist p q₃ ^ 2` equals `a * dist p q₀ ^ 2 + b * dist p q₁ ^ 2 + c * dist p q₂ ^ 2` plus a
constant independent of `p`. Use to derive linear relations among squared distances to four
points from an affine dependence. -/
theorem affine_sq_dist_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : ℝ} (habc : a + b + c = 1) {q0 q1 q2 q3 : V}
    (hq3 : q3 = a • q0 + b • q1 + c • q2) (p : V) :
    dist p q3 ^ 2 =
      a * dist p q0 ^ 2 + b * dist p q1 ^ 2 + c * dist p q2 ^ 2 +
        (‖q3‖ ^ 2 - a * ‖q0‖ ^ 2 - b * ‖q1‖ ^ 2 - c * ‖q2‖ ^ 2) := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
    norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hq3]
  simp only [inner_add_right, inner_smul_right]
  linear_combination -‖p‖ ^ 2 * habc

end DistanceScalingAndAffine

section DiameterGraph

/-- Twice the signed area (2×2 determinant) of three points in `ℝ²`:
`(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)`. Positive iff `(a, b, c)` is
oriented counterclockwise, zero iff `a, b, c` are collinear. -/
def planeOrient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Cauchy–Binet identity for `planeOrient`: the product of two determinants sharing `(a, b)`
equals the Gram determinant of `(b - a, c - a)` and `(b - a, d - a)`. -/
private lemma planeOrient_mul_eq_inner (a b c d : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c * planeOrient a b d =
      inner ℝ (b -ᵥ a) (b -ᵥ a) * inner ℝ (c -ᵥ a) (d -ᵥ a) -
        inner ℝ (b -ᵥ a) (c -ᵥ a) * inner ℝ (b -ᵥ a) (d -ᵥ a) := by
  simp only [planeOrient, vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply,
    PiLp.sub_apply]
  ring

/-- Pure real-algebra core of `diam_orient_neg`: in a frame with `a = (0, 0)` and `b = (D, 0)`,
if `c = (xc, yc)` and `d = (xd, yd)` are distinct from `a, b`, at distance `≤ D` from `a, b`,
and at distance `D` from each other, then `yc * yd < 0`. -/
private lemma diam_frame_y_neg {D xc yc xd yd : ℝ} (hD : 0 < D)
    (hac_pos : 0 < xc ^ 2 + yc ^ 2) (had_pos : 0 < xd ^ 2 + yd ^ 2)
    (hbc_pos : 0 < (D - xc) ^ 2 + yc ^ 2) (hbd_pos : 0 < (D - xd) ^ 2 + yd ^ 2)
    (hac_le : xc ^ 2 + yc ^ 2 ≤ D ^ 2) (had_le : xd ^ 2 + yd ^ 2 ≤ D ^ 2)
    (hbc_le : (D - xc) ^ 2 + yc ^ 2 ≤ D ^ 2) (hbd_le : (D - xd) ^ 2 + yd ^ 2 ≤ D ^ 2)
    (hcd_eq : (xc - xd) ^ 2 + (yc - yd) ^ 2 = D ^ 2) :
    yc * yd < 0 := by
  have hXc_pos : 0 < xc := by nlinarith only [hD, hac_pos, hbc_le]
  have hXc_lt : xc < D := by nlinarith only [hD, hbc_pos, hac_le]
  have hXd_pos : 0 < xd := by nlinarith only [hD, had_pos, hbd_le]
  have hXd_lt : xd < D := by nlinarith only [hD, hbd_pos, had_le]
  by_contra hge
  push Not at hge
  have hy : (yc - yd) ^ 2 ≤ yc ^ 2 ∨ (yc - yd) ^ 2 ≤ yd ^ 2 := by
    rcases le_or_gt yc yd with hcdY | hdcY
    · rcases le_or_gt 0 yc with h0 | h0
      · right; nlinarith only [hcdY, h0]
      · left; nlinarith only [hge, hcdY, h0]
    · rcases le_or_gt 0 yd with h0 | h0
      · left; nlinarith only [hdcY, h0]
      · right; nlinarith only [hge, hdcY, h0]
  rcases hy with hy | hy
  · rcases le_or_gt xc xd with hx | hx
    · nlinarith only [hXc_lt, hXd_lt, hx, hy, hbc_le, hcd_eq]
    · nlinarith only [hXd_pos, hx, hy, hac_le, hcd_eq]
  · rcases le_or_gt xc xd with hx | hx
    · nlinarith only [hXc_pos, hx, hy, had_le, hcd_eq]
    · nlinarith only [hXc_lt, hXd_lt, hx, hy, hbd_le, hcd_eq]

/-- For two vertex-disjoint diameter segments `(a, b)` and `(c, d)` of length `D > 0` in `ℝ²`
with all cross distances `≤ D`, `c` and `d` lie on strictly opposite sides of the line `ab`
(`planeOrient a b c * planeOrient a b d < 0`). Use as the core orientation step for planar
diameter-graph crossing and cycle obstructions. -/
theorem diam_orient_neg {a b c d : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    planeOrient a b c * planeOrient a b d < 0 := by
  have hab : a ≠ b := fun h => by rw [h, dist_self] at hdab; linarith
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, Y, hXa, hYa, hXb, hYb, _, hinner, _, _⟩ :=
    exists_plane_frame a b c hab
  have hdist_sq : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
    ring
  have horient : planeOrient a b c * planeOrient a b d = D ^ 2 * (Y c * Y d) := by
    rw [planeOrient_mul_eq_inner, hinner b a b a, hinner c a d a, hinner b a c a, hinner b a d a,
      hXa, hYa, hXb, hYb, hdab]
    ring
  rw [horient]
  have hac_pos : 0 < X c ^ 2 + Y c ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hac)
    rw [hdist_sq, hXa, hYa] at h; linarith
  have had_pos : 0 < X d ^ 2 + Y d ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr had)
    rw [hdist_sq, hXa, hYa] at h; linarith
  have hbc_pos : 0 < (D - X c) ^ 2 + Y c ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hbc)
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hbd_pos : 0 < (D - X d) ^ 2 + Y d ^ 2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hbd)
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hac_le : X c ^ 2 + Y c ^ 2 ≤ D ^ 2 := by
    have h : dist a c ^ 2 ≤ D ^ 2 := by nlinarith only [hdac, dist_nonneg (x := a) (y := c)]
    rw [hdist_sq, hXa, hYa] at h; linarith
  have had_le : X d ^ 2 + Y d ^ 2 ≤ D ^ 2 := by
    have h : dist a d ^ 2 ≤ D ^ 2 := by nlinarith only [hdad, dist_nonneg (x := a) (y := d)]
    rw [hdist_sq, hXa, hYa] at h; linarith
  have hbc_le : (D - X c) ^ 2 + Y c ^ 2 ≤ D ^ 2 := by
    have h : dist b c ^ 2 ≤ D ^ 2 := by nlinarith only [hdbc, dist_nonneg (x := b) (y := c)]
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hbd_le : (D - X d) ^ 2 + Y d ^ 2 ≤ D ^ 2 := by
    have h : dist b d ^ 2 ≤ D ^ 2 := by nlinarith only [hdbd, dist_nonneg (x := b) (y := d)]
    rw [hdist_sq, hXb, hYb, hdab] at h; linarith
  have hcd_eq : (X c - X d) ^ 2 + (Y c - Y d) ^ 2 = D ^ 2 := by
    have h : dist c d ^ 2 = D ^ 2 := by rw [hdcd]
    rw [hdist_sq] at h; exact h
  have hYneg := diam_frame_y_neg hD hac_pos had_pos hbc_pos hbd_pos
    hac_le had_le hbc_le hbd_le hcd_eq
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hD) hYneg

/-- Two vertex-disjoint diameter segments `(a, b)` and `(c, d)` of length `D > 0` in `ℝ²`
(all cross distances `≤ D`) intersect strictly in their interiors. Use to rule out disjoint
non-crossing diameter edges in planar point sets. -/
theorem diam_edges_cross {a b c d : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d := by
  have hs := diam_orient_neg hD hac had hbc hbd hdab hdcd hdac hdad hdbc hdbd
  have ho := diam_orient_neg hD hac.symm hbc.symm had.symm hbd.symm hdcd hdab
    (by rw [dist_comm]; exact hdac) (by rw [dist_comm]; exact hdbc)
    (by rw [dist_comm]; exact hdad) (by rw [dist_comm]; exact hdbd)
  set s1 := planeOrient a b c
  set s2 := -planeOrient a b d
  set o1 := planeOrient c d a
  set o2 := -planeOrient c d b
  have hs_pos : 0 < s1 * s2 := by dsimp [s1, s2]; linarith
  have ho_pos : 0 < o1 * o2 := by dsimp [o1, o2]; linarith
  have hfrac : ∀ x y : ℝ, 0 < x * y → x + y ≠ 0 ∧ 0 < x / (x + y) ∧ x / (x + y) < 1 := by
    intro x y hxy
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy.ne') with hx | hx
    · have hy : y < 0 := by nlinarith
      refine ⟨by linarith, div_pos_of_neg_of_neg hx (by linarith), ?_⟩
      rw [← neg_div_neg_eq, div_lt_one (by linarith)]
      linarith
    · have hy : 0 < y := by nlinarith
      refine ⟨by linarith, div_pos hx (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith
  obtain ⟨hsum_s, hu0, hu1⟩ := hfrac s1 s2 hs_pos
  obtain ⟨hsum_o, ht0, ht1⟩ := hfrac o1 o2 ho_pos
  refine ⟨o1 / (o1 + o2), s1 / (s1 + s2), ht0, ht1, hu0, hu1, ?_⟩
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    field_simp [hsum_s, hsum_o] <;>
    dsimp only [s1, s2, o1, o2, planeOrient] <;>
    ring

/-- A diameter graph in `ℝ²` has no simple cycle of even length `2 * k ≥ 4`. Use to rule out
even cycles (and hence chords of odd cycles or two neighbors on an odd cycle) in planar
diameter graphs. -/
theorem diam_no_even_cycle {k : ℕ} (hk : 2 ≤ k) {v : Fin (2 * k) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hle : ∀ i j, dist (v i) (v j) ≤ D)
    (hcyc : ∀ i : Fin (2 * k),
      dist (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = D) : False := by
  let v0 := v ⟨0, by omega⟩
  let v1 := v ⟨1, by omega⟩
  let v2 := v ⟨2, by omega⟩
  let vm := v ⟨2 * k - 1, by omega⟩
  have h01 : v0 ≠ v1 := fun h => by
    have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hd01 : dist v0 v1 = D := by
    have h := hcyc ⟨0, by omega⟩
    have hmod : (0 + 1) % (2 * k) = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [v0, v1, hmod] using h
  have hd12 : dist v1 v2 = D := by
    have h := hcyc ⟨1, by omega⟩
    have hmod : (1 + 1) % (2 * k) = 2 := Nat.mod_eq_of_lt (by omega)
    simpa [v1, v2, hmod] using h
  have hdm0 : dist vm v0 = D := by
    have h := hcyc ⟨2 * k - 1, by omega⟩
    have hmod : (2 * k - 1 + 1) % (2 * k) = 0 := by
      have : 2 * k - 1 + 1 = 2 * k := by omega
      rw [this, Nat.mod_self]
    simpa [vm, v0, hmod] using h
  have hstep : ∀ (m : ℕ) (hm : m + 3 < 2 * k),
      planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩) < 0 := by
    intro m hm
    have hne : ∀ (a b : Fin (2 * k)), a.1 ≠ b.1 → v a ≠ v b := fun a b hab h =>
      hab (congrArg Fin.val (hinj h))
    have hdm : dist (v ⟨m + 2, by omega⟩) (v ⟨m + 3, hm⟩) = D := by
      have h := hcyc ⟨m + 2, by omega⟩
      have hmod : (m + 2 + 1) % (2 * k) = m + 3 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    exact diam_orient_neg hD
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      hd01 hdm (hle _ _) (hle _ _) (hle _ _) (hle _ _)
  have halt : ∀ (m : ℕ) (hm : m + 2 < 2 * k),
      0 < (-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 := hstep 0 (by omega)
      have hv2_ne : planeOrient v0 v1 v2 ≠ 0 := by
        intro hz
        dsimp only [v2] at hz
        rw [hz, zero_mul] at h0
        exact lt_irrefl 0 h0
      simp only [pow_zero, one_mul, v2]
      exact mul_self_pos.mpr hv2_ne
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hcur := hstep m hm
      have hm_ne : planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hcur; exact lt_irrefl 0 hcur
      have hsq : 0 < planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 := sq_pos_of_ne_zero hm_ne
      have hmul :
          0 < ((-1 : ℝ) ^ (m + 1) * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) *
            planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 := by
        have hprod :
            ((-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, by omega⟩))) *
              (planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩)) < 0 :=
          mul_neg_of_pos_of_neg hprev hcur
        have heq :
            ((-1 : ℝ) ^ (m + 1) * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) *
              planeOrient v0 v1 (v ⟨m + 2, by omega⟩) ^ 2 =
            - (((-1 : ℝ) ^ m * (planeOrient v0 v1 v2 * planeOrient v0 v1 (v ⟨m + 2, by omega⟩))) *
              (planeOrient v0 v1 (v ⟨m + 2, by omega⟩) * planeOrient v0 v1 (v ⟨m + 3, hm⟩))) := by
          rw [pow_succ]; ring
        linarith
      exact pos_of_mul_pos_left hmul hsq.le
  have horient_neg : planeOrient v0 v1 v2 * planeOrient v0 v1 vm < 0 := by
    have hlast := halt (2 * k - 3) (by omega)
    have hodd : (-1 : ℝ) ^ (2 * k - 3) = -1 := by
      have : 2 * k - 3 = 2 * (k - 2) + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hidx : (⟨2 * k - 3 + 2, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hodd, hidx] at hlast
    dsimp only [vm]
    linarith
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨X, Y, hX0, hY0, hX1, hY1, _, hinner, _, _⟩ :=
    exists_plane_frame v0 v1 v2 h01
  have hdist_sq : ∀ p q : EuclideanSpace ℝ (Fin 2), dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
    ring
  have horient_frame : planeOrient v0 v1 v2 * planeOrient v0 v1 vm = D ^ 2 * (Y v2 * Y vm) := by
    rw [planeOrient_mul_eq_inner, hinner v1 v0 v1 v0, hinner v2 v0 vm v0, hinner v1 v0 v2 v0,
      hinner v1 v0 vm v0, hX0, hY0, hX1, hY1, hd01]
    ring
  have hYneg : Y v2 * Y vm < 0 := by
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
    rw [horient_frame] at horient_neg
    nlinarith
  have hv20 : v2 ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hvm1 : vm ≠ v1 := fun h => by have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hd02_pos : 0 < dist v0 v2 ^ 2 := sq_pos_of_pos (dist_pos.mpr hv20.symm)
  have hd1m_pos : 0 < dist v1 vm ^ 2 := sq_pos_of_pos (dist_pos.mpr hvm1.symm)
  have hd12_sq : dist v1 v2 ^ 2 = D ^ 2 := by rw [hd12]
  have hdm0_sq : dist vm v0 ^ 2 = D ^ 2 := by rw [hdm0]
  have hd2m_le : dist v2 vm ^ 2 ≤ D ^ 2 := by
    have h := hle ⟨2, by omega⟩ ⟨2 * k - 1, by omega⟩
    nlinarith [dist_nonneg (x := v2) (y := vm)]
  rw [hdist_sq, hX0, hY0] at hd02_pos hdm0_sq
  rw [hdist_sq, hX1, hY1, hd01] at hd1m_pos hd12_sq
  rw [hdist_sq] at hd2m_le
  have hX2_pos : 0 < X v2 := by nlinarith
  have hXm_lt : X vm < D := by nlinarith
  nlinarith

/-- In a diameter graph in `ℝ²`, no diameter edge `(p, q)` is vertex-disjoint from an odd
cycle of diameter edges. Use to show that vertices outside an odd cycle in a planar diameter
graph form an independent set. -/
theorem diam_odd_cycle_outside_indep {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D)
    (hp : ∀ i, p ≠ v i) (hq : ∀ i, q ≠ v i)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    (hdpq : dist p q = D)
    (hle_p : ∀ i, dist p (v i) ≤ D) (hle_q : ∀ i, dist q (v i) ≤ D) : False := by
  let idx (m : ℕ) : Fin (2 * k + 1) := ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  let f (m : ℕ) : ℝ := planeOrient p q (v (idx m))
  have hidx_succ : ∀ m : ℕ, idx (m + 1) = idx m + 1 := by
    intro m
    ext
    change (m + 1) % (2 * k + 1) = (m % (2 * k + 1) + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
    have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
      show 1 % (2 * k + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    simp [Nat.add_mod]
  have hstep : ∀ m : ℕ, f m * f (m + 1) < 0 := by
    intro m
    dsimp only [f]
    rw [hidx_succ m]
    have hdist : dist (v (idx m)) (v (idx m + 1)) = D := hcyc (idx m)
    exact diam_orient_neg hD (hp _) (hp _) (hq _) (hq _) hdpq hdist
      (hle_p _) (hle_p _) (hle_q _) (hle_q _)
  have halt : ∀ m : ℕ, 0 < (-1 : ℝ) ^ m * (f 0 * f m) := by
    intro m
    induction m with
    | zero =>
      have h0 := hstep 0
      have hf0 : f 0 ≠ 0 := by intro hz; rw [hz, zero_mul] at h0; exact lt_irrefl 0 h0
      simp only [pow_zero, one_mul]
      exact mul_self_pos.mpr hf0
    | succ m ih =>
      have hcur := hstep m
      have hfm : f m ≠ 0 := by intro hz; rw [hz, zero_mul] at hcur; exact lt_irrefl 0 hcur
      have hsq : 0 < f m ^ 2 := sq_pos_of_ne_zero hfm
      have hmul : 0 < ((-1 : ℝ) ^ (m + 1) * (f 0 * f (m + 1))) * f m ^ 2 := by
        have hprod : ((-1 : ℝ) ^ m * (f 0 * f m)) * (f m * f (m + 1)) < 0 :=
          mul_neg_of_pos_of_neg ih hcur
        have heq :
            ((-1 : ℝ) ^ (m + 1) * (f 0 * f (m + 1))) * f m ^ 2 =
            - (((-1 : ℝ) ^ m * (f 0 * f m)) * (f m * f (m + 1))) := by
          rw [pow_succ]; ring
        linarith
      exact pos_of_mul_pos_left hmul hsq.le
  have hlast := halt (2 * k + 1)
  have hf_eq : f (2 * k + 1) = f 0 := by
    dsimp only [f, idx]
    congr 1
    ext
    simp
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  rw [hf_eq, hodd] at hlast
  nlinarith

/-- Helper: in `Fin (2 * k + 1)`, if `i ≠ j` then `(j - i).val + (i - j).val = 2 * k + 1`. -/
private lemma fin_sub_add_sub_val {k : ℕ} {i j : Fin (2 * k + 1)} (hij : i ≠ j) :
    (j - i).1 + (i - j).1 = 2 * k + 1 := by
  have h1 : 0 < (j - i).1 := by
    by_contra h
    have h0 : (j - i).1 = 0 := by omega
    have : j - i = 0 := Fin.ext h0
    exact hij (sub_eq_zero.mp this).symm
  have h2 : 0 < (i - j).1 := by
    by_contra h
    have h0 : (i - j).1 = 0 := by omega
    have : i - j = 0 := Fin.ext h0
    exact hij (sub_eq_zero.mp this)
  have hsum : ((j - i) + (i - j)).1 = 0 := by simp
  have hmod : ((j - i).1 + (i - j).1) % (2 * k + 1) = 0 := hsum
  have hlt1 : (j - i).1 < 2 * k + 1 := (j - i).2
  have hlt2 : (i - j).1 < 2 * k + 1 := (i - j).2
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq1 : q = 1 := by nlinarith
  nlinarith

/-- An odd cycle in a diameter graph in `ℝ²` has no chords: non-consecutive vertices on a
simple odd cycle of diameter edges have distance `< D`. -/
theorem diam_odd_cycle_no_chord {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hle : ∀ i j, dist (v i) (v j) ≤ D)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    {i j : Fin (2 * k + 1)} (hij : i ≠ j) (hji1 : j ≠ i + 1) (hij1 : i ≠ j + 1) :
    dist (v i) (v j) ≠ D := by
  intro hdist
  have hstep : ∀ a b : Fin (2 * k + 1),
      dist (v a) (v b) = D → 3 ≤ (b - a).1 → (b - a).1 % 2 = 1 → False := by
    intro a b hab hd3 hdodd
    set d := (b - a).1
    set m := (d + 1) / 2
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m = d + 1 := by omega
    have hdlt : d < 2 * k + 1 := (b - a).2
    let w : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun t => v (a + ⟨t.1, by omega⟩)
    refine diam_no_even_cycle hm2 hD (v := w) ?_ (fun _ _ => hle _ _) ?_
    · intro s t hst
      have h1 := add_left_cancel (hinj hst)
      have h2 := congrArg Fin.val h1
      exact Fin.ext h2
    · intro t
      dsimp only [w]
      by_cases ht : t.1 + 1 < 2 * m
      · have hmod : (t.1 + 1) % (2 * m) = t.1 + 1 := Nat.mod_eq_of_lt ht
        have heq : a + (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) =
            (a + ⟨t.1, by omega⟩) + 1 := by
          rw [add_assoc]
          congr 1
          ext
          change (t.1 + 1) % (2 * m) = (t.1 + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
          have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
            show 1 % (2 * k + 1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, hmod, Nat.mod_eq_of_lt (by omega)]
        rw [heq]
        exact hcyc _
      · have htlast : t.1 = d := by omega
        have hmod : (t.1 + 1) % (2 * m) = 0 := by
          have : t.1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
        have h1 : a + (⟨t.1, by omega⟩ : Fin (2 * k + 1)) = b := by
          have : (⟨t.1, by omega⟩ : Fin (2 * k + 1)) = b - a := by ext; exact htlast
          rw [this, add_sub_cancel]
        have h2 : a + (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) = a := by
          have : (⟨(t.1 + 1) % (2 * m), by omega⟩ : Fin (2 * k + 1)) = 0 := by ext; exact hmod
          rw [this, add_zero]
        rw [h1, h2, dist_comm]
        exact hab
  have hsum := fin_sub_add_sub_val hij
  have hne1 : (j - i).1 ≠ 1 := by
    intro h1
    apply hji1
    have : j - i = 1 := by
      ext; rw [h1]; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact eq_add_of_sub_eq' this
  have hne2 : (i - j).1 ≠ 1 := by
    intro h1
    apply hij1
    have : i - j = 1 := by
      ext; rw [h1]; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact eq_add_of_sub_eq' this
  have hne01 : 0 < (j - i).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).1 = 0))).symm
  have hne02 : 0 < (i - j).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (i - j).1 = 0)))
  by_cases hodd : (j - i).1 % 2 = 1
  · exact hstep i j hdist (by omega) hodd
  · exact hstep j i (by rw [dist_comm]; exact hdist) (by omega) (by omega)

/-- A point outside an odd cycle in a diameter graph in `ℝ²` has at most one neighbor on the
cycle. Use together with `diam_odd_cycle_outside_indep` to extend an independent set from the
complement of an odd cycle to one vertex on the cycle. -/
theorem diam_odd_cycle_outside_unique {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
    (hu : ∀ i, u ≠ v i)
    (hle_v : ∀ i j, dist (v i) (v j) ≤ D) (hle_u : ∀ i, dist u (v i) ≤ D)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    {i j : Fin (2 * k + 1)} (hi : dist u (v i) = D) (hj : dist u (v j) = D) :
    i = j := by
  by_contra hij
  have hstep : ∀ a b : Fin (2 * k + 1),
      dist u (v a) = D → dist u (v b) = D → 2 ≤ (b - a).1 → (b - a).1 % 2 = 0 → False := by
    intro a b ha hb hd2 hdeven
    set d := (b - a).1
    set m := d / 2 + 1
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m = d + 2 := by omega
    have hdlt : d < 2 * k + 1 := (b - a).2
    let w : Fin (2 * m) → EuclideanSpace ℝ (Fin 2) := fun t =>
      if ht : t.1 = 0 then u else v (a + ⟨t.1 - 1, by omega⟩)
    refine diam_no_even_cycle hm2 hD (v := w) ?_ ?_ ?_
    · intro s t hst
      dsimp only [w] at hst
      split_ifs at hst with hs ht ht
      · exact Fin.ext (by omega)
      · exact absurd hst (hu _)
      · exact absurd hst.symm (hu _)
      · have h1 := congrArg Fin.val (add_left_cancel (hinj hst))
        dsimp at h1
        exact Fin.ext (by omega)
    · intro s t
      dsimp only [w]
      split_ifs with hs ht ht
      · rw [dist_self]; exact hD.le
      · exact hle_u _
      · rw [dist_comm]; exact hle_u _
      · exact hle_v _ _
    · intro t
      dsimp only [w]
      by_cases ht0 : t.1 = 0
      · have hmod : (0 + 1) % (2 * m) = 1 := Nat.mod_eq_of_lt (by omega)
        have hne0 : ¬ ((0 + 1) % (2 * m) = 0) := by rw [hmod]; decide
        simp only [ht0, hne0, ↓reduceDIte]
        have h0 : a + (⟨(0 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) = a := by
          have : (⟨(0 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) = 0 := by
            ext; dsimp; rw [hmod]
          rw [this, add_zero]
        rw [h0]
        exact ha
      · by_cases htlast : t.1 + 1 = 2 * m
        · have hmod : (t.1 + 1) % (2 * m) = 0 := by rw [htlast, Nat.mod_self]
          simp only [ht0, hmod, ↓reduceDIte]
          have hb' : a + (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)) = b := by
            have : (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)) = b - a := by ext; dsimp; omega
            rw [this, add_sub_cancel]
          rw [hb', dist_comm]
          exact hb
        · have hmod : (t.1 + 1) % (2 * m) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hne0 : ¬ ((t.1 + 1) % (2 * m) = 0) := by omega
          simp only [ht0, hne0, ↓reduceDIte]
          have heq : a + (⟨(t.1 + 1) % (2 * m) - 1, by omega⟩ : Fin (2 * k + 1)) =
              (a + ⟨t.1 - 1, by omega⟩) + 1 := by
            rw [add_assoc]
            congr 1
            ext
            change (t.1 + 1) % (2 * m) - 1 = (t.1 - 1 + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
            have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
              show 1 % (2 * k + 1) = 1
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1, hmod, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [heq]
          exact hcyc _
  have hsum := fin_sub_add_sub_val hij
  have hpos1 : 0 < (j - i).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (j - i).1 = 0))).symm
  have hpos2 : 0 < (i - j).1 := by
    by_contra h
    exact hij (sub_eq_zero.mp (Fin.ext (by omega : (i - j).1 = 0)))
  by_cases heven : (j - i).1 % 2 = 0
  · exact hstep i j hi hj (by omega) heven
  · exact hstep j i hj hi (by omega) (by omega)

end DiameterGraph

section SphereAndOrientation

/-- Strict convexity of the unit sphere: in a real inner product space, no three distinct points
with `‖a‖ = ‖b‖ = ‖c‖ = 1` satisfy `dist a b + dist b c = dist a c`. Use to distinguish
configurations containing collinear triples from circular configurations under similarities. -/
theorem not_dist_add_dist_eq_of_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {a b c : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c)
    (h : dist a b + dist b c = dist a c) : False := by
  let u : ℝ := dist b c
  let v : ℝ := dist a b
  have hu : 0 < u := dist_pos.mpr hbc
  have hv : 0 < v := dist_pos.mpr hab
  have hba : ‖b - a‖ = v := by rw [← dist_eq_norm, dist_comm]
  have hcb : ‖c - b‖ = u := by rw [← dist_eq_norm, dist_comm]
  have hinner : inner ℝ (b - a) (c - b) = v * u := by
    have h1 : ‖(b - a) + (c - b)‖ ^ 2 = (v + u) ^ 2 := by
      have : (b - a) + (c - b) = c - a := by abel
      rw [this, ← dist_eq_norm, dist_comm, ← h]
    rw [norm_add_sq_real, hba, hcb] at h1
    linarith
  have hcol : u • (b - a) - v • (c - b) = 0 := by
    rw [← norm_eq_zero]
    have h2 : ‖u • (b - a) - v • (c - b)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le, hba, hcb, hinner]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (u • (b - a) - v • (c - b))]
  have hcomb : (u + v) • b = u • a + v • c := by
    apply eq_of_sub_eq_zero
    calc (u + v) • b - (u • a + v • c)
        = u • (b - a) - v • (c - b) := by rw [add_smul, smul_sub, smul_sub]; abel
      _ = 0 := hcol
  have hnorm : ‖(u + v) • b‖ ^ 2 = ‖u • a + v • c‖ ^ 2 := by rw [hcomb]
  rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hb, one_pow, mul_one,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu.le,
    Real.norm_of_nonneg hv.le, ha, hc, mul_one, mul_one,
    inner_smul_left, inner_smul_right] at hnorm
  simp only [conj_trivial] at hnorm
  have hic : inner ℝ a c = 1 := by
    have hmul : u * v * (1 - inner ℝ a c) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with huv | h1
    · exact absurd huv (mul_pos hu hv).ne'
    · linarith
  have hac0 : ‖a - c‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ha, hc, hic]; norm_num
  have hac : a = c := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a - c)]))
  have h0 : dist a c = 0 := by rw [hac, dist_self]
  linarith [hu, hv, h, h0]

/-- Cyclic invariance of planar orientation: `planeOrient a b c = planeOrient b c a`.
Use to rotate the vertices of an oriented triangle. -/
theorem planeOrient_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c = planeOrient b c a := by
  unfold planeOrient; ring

/-- Swapping the first two points negates planar orientation:
`planeOrient a b c = -planeOrient b a c`. Use to reverse orientation of a base segment. -/
theorem planeOrient_swap_left (a b c : EuclideanSpace ℝ (Fin 2)) :
    planeOrient a b c = -planeOrient b a c := by
  unfold planeOrient; ring

/-- Coordinate formula for squared Euclidean distance in `ℝ²`:
`dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2`.
Use to rewrite planar distances into coordinate polynomials. -/
theorem dist_sq_plane_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Coordinate formula for squared norm in `ℝ²`:
`‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2`.
Use to convert norms in `EuclideanSpace ℝ (Fin 2)` to coordinate polynomials. -/
theorem norm_sq_plane_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← dist_zero_right, dist_sq_plane_eq]
  simp

/-- Coordinate formula for inner product in `ℝ²`:
`inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1`.
Use to expand planar inner products into coordinates. -/
theorem inner_plane_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- A positively oriented triple of points in `ℝ²` (`0 < planeOrient a b c`) is pairwise distinct
(`a ≠ b ∧ b ≠ c ∧ c ≠ a`). Use to discharge non-degeneracy side conditions from strict
orientation. -/
theorem ne_of_planeOrient_pos {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < planeOrient a b c) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; unfold planeOrient at h; linarith
  · rintro rfl; unfold planeOrient at h; linarith
  · rintro rfl; unfold planeOrient at h; linarith

/-- Disk-and-sector orientation lemma: if `A, B` lie on the circle of radius `D` around `O`
with `0 < planeOrient O A B`, and `P` lies in the closed disk of radius `D` around `O`
outside the sector `∠ AOB` (`planeOrient O A P < 0 ∨ 0 < planeOrient O B P`), then `P`
lies strictly on the `O`-side of the chord `AB` (`0 < planeOrient A B P`).
Use to establish strict convexity of polygons inscribed in or bounded by diameter disks. -/
theorem planeOrient_chord_pos_of_disk {O A B P : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hOA : dist O A = D) (hOB : dist O B = D) (hOP : dist O P ≤ D)
    (hOAB : 0 < planeOrient O A B)
    (hout : planeOrient O A P < 0 ∨ 0 < planeOrient O B P) :
    0 < planeOrient A B P := by
  set u₀ : ℝ := A.ofLp 0 - O.ofLp 0
  set u₁ : ℝ := A.ofLp 1 - O.ofLp 1
  set v₀ : ℝ := B.ofLp 0 - O.ofLp 0
  set v₁ : ℝ := B.ofLp 1 - O.ofLp 1
  set w₀ : ℝ := P.ofLp 0 - O.ofLp 0
  set w₁ : ℝ := P.ofLp 1 - O.ofLp 1
  have hu : u₀ ^ 2 + u₁ ^ 2 = D ^ 2 := by
    have h := dist_sq_plane_eq O A
    rw [hOA] at h
    linarith [show (O.ofLp 0 - A.ofLp 0) ^ 2 + (O.ofLp 1 - A.ofLp 1) ^ 2 = u₀ ^ 2 + u₁ ^ 2 by
      simp only [u₀, u₁]; ring]
  have hv : v₀ ^ 2 + v₁ ^ 2 = D ^ 2 := by
    have h := dist_sq_plane_eq O B
    rw [hOB] at h
    linarith [show (O.ofLp 0 - B.ofLp 0) ^ 2 + (O.ofLp 1 - B.ofLp 1) ^ 2 = v₀ ^ 2 + v₁ ^ 2 by
      simp only [v₀, v₁]; ring]
  have hD_nn : 0 ≤ D := hOA ▸ dist_nonneg
  have hw : w₀ ^ 2 + w₁ ^ 2 ≤ D ^ 2 := by
    have h := dist_sq_plane_eq O P
    have hsq : dist O P ^ 2 ≤ D ^ 2 := by nlinarith only [hOP, dist_nonneg (x := O) (y := P)]
    linarith only [h, hsq, show (O.ofLp 0 - P.ofLp 0) ^ 2 + (O.ofLp 1 - P.ofLp 1) ^ 2 = w₀ ^ 2 + w₁ ^ 2 by
      simp only [w₀, w₁]; ring]
  set Δ : ℝ := u₀ * v₁ - u₁ * v₀
  set α : ℝ := -(v₀ * w₁ - v₁ * w₀)
  set β : ℝ := u₀ * w₁ - u₁ * w₀
  have hΔ_pos : 0 < Δ := by simpa only [planeOrient, Δ, u₀, u₁, v₀, v₁] using hOAB
  have hD_pos : 0 < D := by
    by_contra hle
    have hD0 : D = 0 := le_antisymm (not_lt.mp hle) hD_nn
    rw [hD0] at hu
    have hu0 : u₀ = 0 := by nlinarith only [hu]
    have hu1 : u₁ = 0 := by nlinarith only [hu]
    have : Δ = 0 := by simp [Δ, hu0, hu1]
    linarith only [this, hΔ_pos]
  have hABP : planeOrient A B P = Δ - α - β := by
    simp only [planeOrient, Δ, α, β, u₀, u₁, v₀, v₁, w₀, w₁]; ring
  have hout' : β < 0 ∨ α < 0 := by
    rcases hout with h | h
    · left; simpa only [planeOrient, β, u₀, u₁, w₀, w₁] using h
    · right
      have h' : 0 < v₀ * w₁ - v₁ * w₀ := by simpa only [planeOrient, v₀, v₁, w₀, w₁] using h
      linarith only [h', show α = -(v₀ * w₁ - v₁ * w₀) from rfl]
  by_contra hle_zero
  have hΔ_le : Δ ≤ α + β := by linarith only [hABP, hle_zero]
  have hαβ_neg : α * β < 0 := by
    rcases hout' with hβ | hα
    · nlinarith only [hΔ_pos, hΔ_le, hβ]
    · nlinarith only [hΔ_pos, hΔ_le, hα]
  have hcramer0 : Δ * w₀ = α * u₀ + β * v₀ := by simp only [Δ, α, β]; ring
  have hcramer1 : Δ * w₁ = α * u₁ + β * v₁ := by simp only [Δ, α, β]; ring
  have hlag : (u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2 = D ^ 4 := by
    have hid : (u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) := by
      simp only [Δ]; ring
    rw [hid, hu, hv]; ring
  have hdot_lt : u₀ * v₀ + u₁ * v₁ < D ^ 2 := by
    nlinarith only [hlag, sq_pos_of_pos hΔ_pos, sq_pos_of_pos hD_pos]
  have hcross : 2 * α * β * D ^ 2 < 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by
    nlinarith only [hαβ_neg, hdot_lt]
  have hexp : Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2) =
      (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by
    calc Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2)
        = (Δ * w₀) ^ 2 + (Δ * w₁) ^ 2 := by ring
      _ = (α * u₀ + β * v₀) ^ 2 + (α * u₁ + β * v₁) ^ 2 := by rw [hcramer0, hcramer1]
      _ = α ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + β ^ 2 * (v₀ ^ 2 + v₁ ^ 2) +
            2 * α * β * (u₀ * v₀ + u₁ * v₁) := by ring
      _ = (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * (u₀ * v₀ + u₁ * v₁) := by rw [hu, hv]; ring
  have hle1 : Δ ^ 2 * (w₀ ^ 2 + w₁ ^ 2) ≤ Δ ^ 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left hw (sq_nonneg Δ)
  have hsq_le : Δ ^ 2 ≤ (α + β) ^ 2 := by nlinarith only [hΔ_pos, hΔ_le]
  have hle2 : Δ ^ 2 * D ^ 2 ≤ (α + β) ^ 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_right hsq_le (sq_nonneg D)
  have hexp2 : (α + β) ^ 2 * D ^ 2 = (α ^ 2 + β ^ 2) * D ^ 2 + 2 * α * β * D ^ 2 := by ring
  linarith only [hexp, hexp2, hcross, hle1, hle2]

/-- Coordinate formulas for `cos` and `sin` of `EuclideanGeometry.angle A O B` from positive
planar orientation `0 < planeOrient O A B`, together with `0 < ‖A - O‖`, `0 < ‖B - O‖`, and
`0 < EuclideanGeometry.angle A O B < π`. Use to compute trigonometric identities for oriented
planar angles. -/
theorem cos_sin_angle_of_planeOrient_pos {O A B : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < planeOrient O A B) :
    0 < ‖A - O‖ ∧ 0 < ‖B - O‖ ∧
    Real.cos (EuclideanGeometry.angle A O B) =
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) / (‖A - O‖ * ‖B - O‖) ∧
    Real.sin (EuclideanGeometry.angle A O B) = planeOrient O A B / (‖A - O‖ * ‖B - O‖) ∧
    0 < EuclideanGeometry.angle A O B ∧ EuclideanGeometry.angle A O B < Real.pi := by
  obtain ⟨hOA, _, hBO⟩ := ne_of_planeOrient_pos h
  have hu_pos : 0 < ‖A - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hOA.symm)
  have hv_pos : 0 < ‖B - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBO)
  have huv_pos : 0 < ‖A - O‖ * ‖B - O‖ := mul_pos hu_pos hv_pos
  have hcos : Real.cos (EuclideanGeometry.angle A O B) =
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) /
        (‖A - O‖ * ‖B - O‖) := by
    change Real.cos (InnerProductGeometry.angle (A - O) (B - O)) = _
    rw [InnerProductGeometry.cos_angle, inner_plane_eq]
  have hdet : planeOrient O A B =
      (A - O).ofLp 0 * (B - O).ofLp 1 - (A - O).ofLp 1 * (B - O).ofLp 0 := by
    unfold planeOrient; simp
  have hlag : planeOrient O A B ^ 2 +
      ((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) ^ 2 =
      (‖A - O‖ * ‖B - O‖) ^ 2 := by
    rw [hdet, mul_pow, norm_sq_plane_eq (A - O), norm_sq_plane_eq (B - O)]
    ring
  have hsin_sq : Real.sin (EuclideanGeometry.angle A O B) ^ 2 =
      (planeOrient O A B / (‖A - O‖ * ‖B - O‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (EuclideanGeometry.angle A O B)
    rw [hcos] at h1
    have hsum : (planeOrient O A B / (‖A - O‖ * ‖B - O‖)) ^ 2 +
        (((A - O).ofLp 0 * (B - O).ofLp 0 + (A - O).ofLp 1 * (B - O).ofLp 1) /
          (‖A - O‖ * ‖B - O‖)) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hlag, div_self (pow_ne_zero 2 huv_pos.ne')]
    linarith
  have hsin_nn : 0 ≤ Real.sin (EuclideanGeometry.angle A O B) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  have hrhs_pos : 0 < planeOrient O A B / (‖A - O‖ * ‖B - O‖) := div_pos h huv_pos
  have hsin : Real.sin (EuclideanGeometry.angle A O B) =
      planeOrient O A B / (‖A - O‖ * ‖B - O‖) := by nlinarith
  have hsin_pos : 0 < Real.sin (EuclideanGeometry.angle A O B) := by linarith
  have hgt0 : 0 < EuclideanGeometry.angle A O B := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) ?_
    intro h0; rw [← h0, Real.sin_zero] at hsin_pos; linarith
  have hltpi : EuclideanGeometry.angle A O B < Real.pi := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) ?_
    intro hpi; rw [hpi, Real.sin_pi] at hsin_pos; linarith
  exact ⟨hu_pos, hv_pos, hcos, hsin, hgt0, hltpi⟩

/-- Angle additivity from positive planar orientations: if `0 < planeOrient O A B`,
`0 < planeOrient O B C`, and `0 < planeOrient O A C`, then
`EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C = EuclideanGeometry.angle A O C`.
Use to add adjacent angles around a vertex (e.g., when triangulating convex polygons) without
`SameRay`/`Sbtw` boilerplate. -/
theorem angle_add_of_planeOrient_pos {O A B C : EuclideanSpace ℝ (Fin 2)}
    (hAB : 0 < planeOrient O A B) (hBC : 0 < planeOrient O B C)
    (hAC : 0 < planeOrient O A C) :
    EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C =
      EuclideanGeometry.angle A O C := by
  obtain ⟨hu_pos, hv_pos, hcos1, hsin1, h1_pos, h1_lt⟩ := cos_sin_angle_of_planeOrient_pos hAB
  obtain ⟨_, hw_pos, hcos2, hsin2, h2_pos, h2_lt⟩ := cos_sin_angle_of_planeOrient_pos hBC
  obtain ⟨_, _, hcos3, hsin3, h3_pos, h3_lt⟩ := cos_sin_angle_of_planeOrient_pos hAC
  set u₀ : ℝ := (A - O).ofLp 0
  set u₁ : ℝ := (A - O).ofLp 1
  set v₀ : ℝ := (B - O).ofLp 0
  set v₁ : ℝ := (B - O).ofLp 1
  set w₀ : ℝ := (C - O).ofLp 0
  set w₁ : ℝ := (C - O).ofLp 1
  have hdetAB : planeOrient O A B = u₀ * v₁ - u₁ * v₀ := by
    unfold planeOrient; simp [u₀, u₁, v₀, v₁]
  have hdetBC : planeOrient O B C = v₀ * w₁ - v₁ * w₀ := by
    unfold planeOrient; simp [v₀, v₁, w₀, w₁]
  have hdetAC : planeOrient O A C = u₀ * w₁ - u₁ * w₀ := by
    unfold planeOrient; simp [u₀, u₁, w₀, w₁]
  have hv_sq : v₀ ^ 2 + v₁ ^ 2 = ‖B - O‖ ^ 2 := (norm_sq_plane_eq (B - O)).symm
  have hcos_eq : Real.cos (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) =
      Real.cos (EuclideanGeometry.angle A O C) := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2, hcos3, hdetAB, hdetBC]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    rw [← hv_sq]
    ring
  have hsin_eq : Real.sin (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) =
      Real.sin (EuclideanGeometry.angle A O C) := by
    rw [Real.sin_add, hsin1, hcos2, hcos1, hsin2, hsin3, hdetAB, hdetBC, hdetAC]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    rw [← hv_sq]
    ring
  have hsin_pos : 0 < Real.sin (EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C) := by
    rw [hsin_eq, hsin3]
    exact div_pos hAC (mul_pos hu_pos hw_pos)
  have hsum_le : EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C ≤ Real.pi := by
    by_contra hnot
    have hgt : Real.pi < EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C :=
      lt_of_not_ge hnot
    have hsub_nn : 0 ≤ EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C - Real.pi := by
      linarith only [hgt]
    have hsub_le : EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C - Real.pi ≤
        Real.pi := by linarith only [h1_lt, h2_lt]
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_le
    rw [Real.sin_sub_pi] at hnn
    linarith only [hnn, hsin_pos]
  exact Real.injOn_cos ⟨by linarith only [h1_pos, h2_pos], hsum_le⟩ ⟨h3_pos.le, h3_lt.le⟩ hcos_eq

end SphereAndOrientation

section Collinearity

/-- Three points in `ℝ²` with zero planar orientation (`planeOrient a b c = 0`) are collinear
(`Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))`). Use to pass from a vanishing
2×2 determinant (`planeOrient` or `eq_of_dist_sq_eq_three` contrapositive) to Mathlib's
`Collinear`. -/
theorem collinear_of_planeOrient_eq_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : planeOrient a b c = 0) : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases hab : a = b
  · subst hab
    simpa [Set.pair_comm] using collinear_pair ℝ a c
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | hp
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [hp]
      have hne : b.ofLp 0 - a.ofLp 0 ≠ 0 ∨ b.ofLp 1 - a.ofLp 1 ≠ 0 := by
        by_contra hzero
        push Not at hzero
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hzero.1).symm
        · exact (sub_eq_zero.mp hzero.2).symm
      have hor : (b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
          (b.ofLp 1 - a.ofLp 1) * (c.ofLp 0 - a.ofLp 0) = 0 := h
      rcases hne with h0 | h1
      · refine ⟨(c.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0), ?_⟩
        ext i
        fin_cases i
        · change c.ofLp 0 = ((c.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0)) *
            (b.ofLp 0 - a.ofLp 0) + a.ofLp 0
          field_simp [h0]
          ring
        · change c.ofLp 1 = ((c.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0)) *
            (b.ofLp 1 - a.ofLp 1) + a.ofLp 1
          field_simp [h0]
          linarith
      · refine ⟨(c.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1), ?_⟩
        ext i
        fin_cases i
        · change c.ofLp 0 = ((c.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1)) *
            (b.ofLp 0 - a.ofLp 0) + a.ofLp 0
          field_simp [h1]
          linarith
        · change c.ofLp 1 = ((c.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1)) *
            (b.ofLp 1 - a.ofLp 1) + a.ofLp 1
          field_simp [h1]
          ring

/-- Perpendicular-bisector collinearity in `ℝ²`: any three points `a, b, c` equidistant from two
distinct points `x ≠ y` (`dist a x = dist a y`, `dist b x = dist b y`, `dist c x = dist c y`) are
collinear (`Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))`). Use in incidence and
distance-multiplicity arguments to bound the number of points equidistant from two fixed points. -/
theorem collinear_of_equidistant {x y a b c : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (ha : dist a x = dist a y) (hb : dist b x = dist b y) (hc : dist c x = dist c y) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hdet : planeOrient a b c = 0 := by
    by_contra hne
    apply hxy
    exact eq_of_dist_sq_eq_three hne
      (by rw [dist_comm x a, dist_comm y a, ha])
      (by rw [dist_comm x b, dist_comm y b, hb])
      (by rw [dist_comm x c, dist_comm y c, hc])
  exact collinear_of_planeOrient_eq_zero hdet

end Collinearity

section ConvexSeparation

/-- Strict linear separation from a convex hull: if a real linear functional `f : E →ₗ[ℝ] ℝ`
satisfies `f q < f p` for every `q ∈ s`, then `p ∉ convexHull ℝ s`. Use to establish
`ConvexIndep` or exclude a point from a convex hull by exhibiting an explicit separating
linear functional. -/
theorem not_mem_convexHull_of_linear_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {s : Set E} {p : E} (h : ∀ q ∈ s, f q < f p) :
    p ∉ convexHull ℝ s := by
  intro hp
  have hsub : convexHull ℝ s ⊆ {q | f q < f p} :=
    (convex_halfSpace_lt f.isLinear (f p)).convexHull_subset_iff.mpr h
  exact lt_irrefl (f p) (hsub hp)

end ConvexSeparation

section Rotation120

/-- Counterclockwise rotation by `2π/3` (`120°`) in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), given
explicitly in coordinates as `(x, y) ↦ ((-x - √3 * y) / 2, (√3 * x - y) / 2)`. Use when
constructing or analyzing 3-fold rotationally symmetric configurations in the plane. -/
noncomputable def rot120 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![(-p.ofLp 0 - Real.sqrt 3 * p.ofLp 1) / 2, (Real.sqrt 3 * p.ofLp 0 - p.ofLp 1) / 2]
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by
    ext i; fin_cases i <;> simp <;> ring

/-- First coordinate of `rot120 p`: `(rot120 p).ofLp 0 = (-p.ofLp 0 - √3 * p.ofLp 1) / 2`.
Use to unfold `rot120` in coordinate calculations. -/
theorem rot120_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (rot120 p).ofLp 0 = (-p.ofLp 0 - Real.sqrt 3 * p.ofLp 1) / 2 := rfl

/-- Second coordinate of `rot120 p`: `(rot120 p).ofLp 1 = (√3 * p.ofLp 0 - p.ofLp 1) / 2`.
Use to unfold `rot120` in coordinate calculations. -/
theorem rot120_one (p : EuclideanSpace ℝ (Fin 2)) :
    (rot120 p).ofLp 1 = (Real.sqrt 3 * p.ofLp 0 - p.ofLp 1) / 2 := rfl

/-- Order-3 periodicity of `2π/3` rotation in `ℝ²`: `rot120 (rot120 (rot120 p)) = p`. Use to
close 3-fold rotational orbits or invert `rot120` as `rot120 ∘ rot120`. -/
theorem rot120_cube (p : EuclideanSpace ℝ (Fin 2)) : rot120 (rot120 (rot120 p)) = p := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  ext i
  fin_cases i
  · change (rot120 (rot120 (rot120 p))).ofLp 0 = p.ofLp 0
    simp only [rot120_zero, rot120_one]; ring_nf; rw [h3, h3c]; ring
  · change (rot120 (rot120 (rot120 p))).ofLp 1 = p.ofLp 1
    simp only [rot120_zero, rot120_one]; ring_nf; rw [h3, h3c]; ring

/-- `rot120` preserves Euclidean distance in `ℝ²`: `dist (rot120 p) (rot120 q) = dist p q`.
Use to transport distance relations along 3-fold rotational symmetry. -/
theorem dist_rot120 (p q : EuclideanSpace ℝ (Fin 2)) : dist (rot120 p) (rot120 q) = dist p q := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (rot120 p) (rot120 q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_plane_eq, dist_sq_plane_eq]
    simp only [rot120_zero, rot120_one]
    ring_nf; rw [h3]; ring
  nlinarith [dist_nonneg (x := rot120 p) (y := rot120 q), dist_nonneg (x := p) (y := q)]

/-- Squared chord length under a `2π/3` rotation around the origin in `ℝ²`:
`dist p (rot120 p) ^ 2 = 3 * dist p 0 ^ 2`. Use to show a point and its `rot120` image are at
distance `√3 * ‖p‖` from each other. -/
theorem dist_sq_rot120 (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (rot120 p) ^ 2 = 3 * dist p 0 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_plane_eq, dist_sq_plane_eq]
  simp only [rot120_zero, rot120_one, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
  ring_nf; rw [h3]; ring

/-- Squared chord length under a `4π/3` rotation (`rot120 ∘ rot120`) around the origin in `ℝ²`:
`dist p (rot120 (rot120 p)) ^ 2 = 3 * dist p 0 ^ 2`. Use together with `dist_sq_rot120` for
equilateral triangles centered at the origin. -/
theorem dist_sq_rot120_sq (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (rot120 (rot120 p)) ^ 2 = 3 * dist p 0 ^ 2 := by
  have h1 : dist p (rot120 (rot120 p)) = dist (rot120 p) p := by
    calc dist p (rot120 (rot120 p))
        = dist (rot120 p) (rot120 (rot120 (rot120 p))) := (dist_rot120 _ _).symm
      _ = dist (rot120 p) p := by rw [rot120_cube]
  rw [h1, dist_comm, dist_sq_rot120]

/-- Injectivity of `rot120` on `ℝ²`. Use when transporting `Finset.card` or distinctness of point
configurations under `rot120`. -/
theorem rot120_injective : Function.Injective rot120 := fun p q h => by
  have := congrArg (fun x => rot120 (rot120 x)) h
  simpa only [rot120_cube] using this

end Rotation120

section ReflectionYAndUnitCircle

/-- Reflection across the y-axis in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): `(x, y) ↦ (-x, y)`.
Use to construct or transport bilaterally symmetric planar configurations. -/
noncomputable def reflY : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-p.ofLp 0, p.ofLp 1]
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by
    ext i; fin_cases i <;> simp

/-- First coordinate of `reflY p`: `(reflY p).ofLp 0 = -p.ofLp 0`.
Use to unfold `reflY` in coordinate calculations. -/
@[simp] theorem reflY_zero (p : EuclideanSpace ℝ (Fin 2)) : (reflY p).ofLp 0 = -p.ofLp 0 := rfl

/-- Second coordinate of `reflY p`: `(reflY p).ofLp 1 = p.ofLp 1`.
Use to unfold `reflY` in coordinate calculations. -/
@[simp] theorem reflY_one (p : EuclideanSpace ℝ (Fin 2)) : (reflY p).ofLp 1 = p.ofLp 1 := rfl

/-- Involution property of reflection across the y-axis in `ℝ²`: `reflY (reflY p) = p`.
Use to cancel double reflections when relating left and right halves of symmetric sets. -/
theorem reflY_reflY (p : EuclideanSpace ℝ (Fin 2)) : reflY (reflY p) = p := by
  ext i; fin_cases i <;> simp [reflY]

/-- Injectivity of `reflY` on `ℝ²`. Use when transporting `Finset.card` or distinctness of point
configurations under y-axis reflection. -/
theorem reflY_injective : Function.Injective reflY :=
  Function.LeftInverse.injective reflY_reflY

/-- `reflY` preserves Euclidean distance in `ℝ²`: `dist (reflY p) (reflY q) = dist p q`.
Use to transport distance relations across y-axis symmetry. -/
theorem dist_reflY (p q : EuclideanSpace ℝ (Fin 2)) : dist (reflY p) (reflY q) = dist p q := by
  have hsq : dist (reflY p) (reflY q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_plane_eq, dist_sq_plane_eq]
    simp only [reflY_zero, reflY_one]
    ring
  nlinarith [dist_nonneg (x := reflY p) (y := reflY q), dist_nonneg (x := p) (y := q)]

/-- Continuity of `reflY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`.
Use when proving continuity of parametrized y-symmetric planar constructions. -/
theorem continuous_reflY : Continuous (reflY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  reflY.continuous_of_finiteDimensional

/-- Rational stereographic unit vector `((1 - u²)/(1 + u²), 2u/(1 + u²))` in `ℝ²`.
Use to parametrize points at unit distance from a base point rationally without trig functions. -/
noncomputable def unitVec (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 - u ^ 2) / (1 + u ^ 2), 2 * u / (1 + u ^ 2)]

/-- Translating any point `p` in `ℝ²` by `unitVec u` places it at unit distance from `p`:
`dist (p + unitVec u) p = 1`. Use to certify unit-distance edges from rational stereographic steps. -/
theorem dist_add_unitVec (p : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : dist (p + unitVec u) p = 1 := by
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  have hsq : dist (p + unitVec u) p ^ 2 = 1 := by
    rw [dist_sq_plane_eq]
    simp only [WithLp.ofLp_add, Pi.add_apply, unitVec, WithLp.equiv_symm_apply, PiLp.toLp_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
    field_simp
    ring
  nlinarith [dist_nonneg (x := p + unitVec u) (y := p)]

/-- Continuity of the rational stereographic parametrization `unitVec : ℝ → EuclideanSpace ℝ (Fin 2)`.
Use in IVT or topological arguments over families of unit-distance configurations. -/
theorem continuous_unitVec : Continuous unitVec := by
  have hden : ∀ u : ℝ, (1 : ℝ) + u ^ 2 ≠ 0 := fun u => by positivity
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.sub (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2)) hden
  · exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) hden

/-- One of the two intersection points of the unit circles centered at `p` and `q` in `ℝ²`:
`((p + q)/2) + √(1/‖q - p‖² - 1/4) · (q_y - p_y, -(q_x - p_x))`.
Use to construct a point at unit distance from both `p` and `q` whenever `0 < dist p q ^ 2 < 4`. -/
noncomputable def unitCircleInter (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let dx := q.ofLp 0 - p.ofLp 0
  let dy := q.ofLp 1 - p.ofLp 1
  let d2 := dx ^ 2 + dy ^ 2
  let h := Real.sqrt (1 / d2 - 1 / 4)
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![(p.ofLp 0 + q.ofLp 0) / 2 + dy * h, (p.ofLp 1 + q.ofLp 1) / 2 - dx * h]

/-- Distance from `unitCircleInter p q` to the first center `p` equals `1` when
`0 < dist p q ^ 2` and `dist p q ^ 2 < 4`. Use to certify the first unit-distance edge of a
two-circle intersection step. -/
theorem dist_unitCircleInter_left {p q : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dist p q ^ 2) (hlt : dist p q ^ 2 < 4) :
    dist (unitCircleInter p q) p = 1 := by
  rw [dist_sq_plane_eq] at hpos hlt
  have hd2pos : 0 < (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 := by linarith
  have hd2lt : (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 < 4 := by linarith
  have hrad : 0 ≤ 1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hd2pos]; linarith
  have hhsq : Real.sqrt (1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4) ^ 2 =
      1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4 := Real.sq_sqrt hrad
  have hsq : dist (unitCircleInter p q) p ^ 2 = 1 := by
    rw [dist_sq_plane_eq]
    simp only [unitCircleInter, WithLp.equiv_symm_apply, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    set dx := q.ofLp 0 - p.ofLp 0
    set dy := q.ofLp 1 - p.ofLp 1
    set h := Real.sqrt (1 / (dx ^ 2 + dy ^ 2) - 1 / 4)
    have hident :
        ((p.ofLp 0 + q.ofLp 0) / 2 + dy * h - p.ofLp 0) ^ 2 +
        ((p.ofLp 1 + q.ofLp 1) / 2 - dx * h - p.ofLp 1) ^ 2 =
        (dx ^ 2 + dy ^ 2) * (1 / 4 + h ^ 2) := by
      simp only [dx, dy]; ring
    rw [hident, hhsq]
    have hne : dx ^ 2 + dy ^ 2 ≠ 0 := ne_of_gt hd2pos
    field_simp
    ring
  nlinarith [dist_nonneg (x := unitCircleInter p q) (y := p)]

/-- Distance from `unitCircleInter p q` to the second center `q` equals `1` when
`0 < dist p q ^ 2` and `dist p q ^ 2 < 4`. Use to certify the second unit-distance edge of a
two-circle intersection step. -/
theorem dist_unitCircleInter_right {p q : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dist p q ^ 2) (hlt : dist p q ^ 2 < 4) :
    dist (unitCircleInter p q) q = 1 := by
  rw [dist_sq_plane_eq] at hpos hlt
  have hd2pos : 0 < (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 := by linarith
  have hd2lt : (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 < 4 := by linarith
  have hrad : 0 ≤ 1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hd2pos]; linarith
  have hhsq : Real.sqrt (1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4) ^ 2 =
      1 / ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) - 1 / 4 := Real.sq_sqrt hrad
  have hsq : dist (unitCircleInter p q) q ^ 2 = 1 := by
    rw [dist_sq_plane_eq]
    simp only [unitCircleInter, WithLp.equiv_symm_apply, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    set dx := q.ofLp 0 - p.ofLp 0
    set dy := q.ofLp 1 - p.ofLp 1
    set h := Real.sqrt (1 / (dx ^ 2 + dy ^ 2) - 1 / 4)
    have hident :
        ((p.ofLp 0 + q.ofLp 0) / 2 + dy * h - q.ofLp 0) ^ 2 +
        ((p.ofLp 1 + q.ofLp 1) / 2 - dx * h - q.ofLp 1) ^ 2 =
        (dx ^ 2 + dy ^ 2) * (1 / 4 + h ^ 2) := by
      simp only [dx, dy]; ring
    rw [hident, hhsq]
    have hne : dx ^ 2 + dy ^ 2 ≠ 0 := ne_of_gt hd2pos
    field_simp
    ring
  nlinarith [dist_nonneg (x := unitCircleInter p q) (y := q)]

/-- Continuity on `s` of `fun t => unitCircleInter (fp t) (fq t)` when `fp` and `fq` are
continuous on `s` and `0 < dist (fp t) (fq t) ^ 2` for all `t ∈ s`. Use in IVT arguments over
chains of unit-circle intersections. -/
theorem continuousOn_unitCircleInter {s : Set ℝ} {fp fq : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn fp s) (hq : ContinuousOn fq s)
    (hne : ∀ t ∈ s, 0 < dist (fp t) (fq t) ^ 2) :
    ContinuousOn (fun t => unitCircleInter (fp t) (fq t)) s := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hpx := hc0.comp_continuousOn hp
  have hpy := hc1.comp_continuousOn hp
  have hqx := hc0.comp_continuousOn hq
  have hqy := hc1.comp_continuousOn hq
  have hdx := hqx.sub hpx
  have hdy := hqy.sub hpy
  have hd2 := (hdx.pow 2).add (hdy.pow 2)
  have hd2ne : ∀ t ∈ s, ((fq t).ofLp 0 - (fp t).ofLp 0) ^ 2 +
      ((fq t).ofLp 1 - (fp t).ofLp 1) ^ 2 ≠ 0 := by
    intro t ht
    have h := hne t ht
    rw [dist_sq_plane_eq] at h
    linarith
  have hh : ContinuousOn
      (fun t => Real.sqrt (1 / (((fq t).ofLp 0 - (fp t).ofLp 0) ^ 2 +
        ((fq t).ofLp 1 - (fp t).ofLp 1) ^ 2) - 1 / 4)) s :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.div hd2 hd2ne).sub continuousOn_const)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousOn.comp
    (continuousOn_pi.mpr fun i => ?_) (Set.mapsTo_univ _ _)
  fin_cases i
  · exact ((hpx.add hqx).div_const 2).add (hdy.mul hh)
  · exact ((hpy.add hqy).div_const 2).sub (hdx.mul hh)

end ReflectionYAndUnitCircle

section CollinearityAndCocyclic

/-- Explicit 3×3 determinant of the matrix with rows `(x₁, y₁, z₁)`, `(x₂, y₂, z₂)`,
`(x₃, y₃, z₃)`. Use with `det3_eq_zero_of_cospherical` or polynomial avoidance arguments for
planar cocyclicity. -/
def det3 (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℝ) : ℝ :=
  x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)

/-- Three collinear points in `ℝ²` (`Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))`)
have zero planar orientation (`planeOrient a b c = 0`). Use as the converse of
`collinear_of_planeOrient_eq_zero` to rule out collinearity by showing `planeOrient a b c ≠ 0`. -/
theorem planeOrient_eq_zero_of_collinear {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    planeOrient a b c = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at h
  rcases h with ⟨v, hv⟩
  rcases hv b (by simp) with ⟨rb, rfl⟩
  rcases hv c (by simp) with ⟨rc, rfl⟩
  simp [planeOrient, vadd_eq_add]
  ring

/-- Four cospherical points `a, b, c, e ∈ ℝ²` have vanishing lifted paraboloid 3×3 determinant
`det3`. Use contrapositively (`det3 ≠ 0 → ¬ EuclideanGeometry.Cospherical {a, b, c, e}`) to prove
no four points in a planar configuration are concyclic. -/
theorem det3_eq_zero_of_cospherical {a b c e : EuclideanSpace ℝ (Fin 2)}
    (h : EuclideanGeometry.Cospherical ({a, b, c, e} : Set (EuclideanSpace ℝ (Fin 2)))) :
    det3
      (b.ofLp 0 - a.ofLp 0) (b.ofLp 1 - a.ofLp 1)
        ((b.ofLp 0 - a.ofLp 0) ^ 2 + (b.ofLp 1 - a.ofLp 1) ^ 2)
      (c.ofLp 0 - a.ofLp 0) (c.ofLp 1 - a.ofLp 1)
        ((c.ofLp 0 - a.ofLp 0) ^ 2 + (c.ofLp 1 - a.ofLp 1) ^ 2)
      (e.ofLp 0 - a.ofLp 0) (e.ofLp 1 - a.ofLp 1)
        ((e.ofLp 0 - a.ofLp 0) ^ 2 + (e.ofLp 1 - a.ofLp 1) ^ 2) = 0 := by
  rw [EuclideanGeometry.cospherical_def] at h
  rcases h with ⟨o, r, ho⟩
  have hsq (p : EuclideanSpace ℝ (Fin 2))
      (hp : p ∈ ({a, b, c, e} : Set (EuclideanSpace ℝ (Fin 2)))) :
      (p.ofLp 0 - a.ofLp 0) ^ 2 + (p.ofLp 1 - a.ofLp 1) ^ 2 =
        2 * (o.ofLp 0 - a.ofLp 0) * (p.ofLp 0 - a.ofLp 0) +
          2 * (o.ofLp 1 - a.ofLp 1) * (p.ofLp 1 - a.ofLp 1) := by
    have hpa : dist p o ^ 2 = dist a o ^ 2 := by
      rw [ho p hp, ho a (by simp)]
    rw [dist_sq_plane_eq, dist_sq_plane_eq] at hpa
    linear_combination hpa
  rw [hsq b (by simp), hsq c (by simp), hsq e (by simp)]
  simp only [det3]
  ring

end CollinearityAndCocyclic

section LinearConvexity

/-- Linear equivalences reflect `Collinear` on sets: if `e '' s` is collinear over a division
ring `𝕜`, then `s` is collinear. Use to pull non-collinearity (`NonTrilinear`) forward across
linear shears and equivalences. -/
theorem collinear_of_linearEquiv_image {𝕜 E F : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (e : E ≃ₗ[𝕜] F) {s : Set E} (h : Collinear 𝕜 (e '' s)) : Collinear 𝕜 s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  rcases h with ⟨p₀, v, hp⟩
  refine ⟨e.symm p₀, e.symm v, fun p hp_mem => ?_⟩
  rcases hp (e p) ⟨p, hp_mem, rfl⟩ with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have h' := congrArg e.symm hr
  simpa [vadd_eq_add, map_add, map_smul] using h'

/-- Linear equivalences preserve convex position: if `∀ a ∈ s, a ∉ convexHull ℝ (s \ {a})`, then
the same holds for `e '' s`. Use to transport `ConvexIndep` across linear equivalences. -/
theorem convexPosition_of_linearEquiv_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) {s : Set E}
    (hs : ∀ a ∈ s, a ∉ convexHull ℝ (s \ {a})) :
    ∀ b ∈ e '' s, b ∉ convexHull ℝ ((e '' s) \ {b}) := by
  rintro _ ⟨a, ha, rfl⟩ hmem
  have hdiff : e '' s \ {e a} = e '' (s \ {a}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h => hne (congrArg e h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hne (e.injective h)⟩
  have hmem' : (e : E →ₗ[ℝ] F) a ∈ (e : E →ₗ[ℝ] F) '' convexHull ℝ (s \ {a}) := by
    rw [LinearMap.image_convexHull]
    simpa [hdiff] using hmem
  rcases hmem' with ⟨b, hb, hba⟩
  exact hs a ha (e.injective hba ▸ hb)

/-- Vertical sandwich in `convexHull ℝ t`: if `q` and `r` both lie in `convexHull ℝ t` with the
same `x`-coordinate as `b` and `r.ofLp 1 < b.ofLp 1 < q.ofLp 1`, then `b ∈ convexHull ℝ t`. Use
with `exists_vertical_point_in_convexHull` to refute convex position (`ConvexIndep`) when one
point lies vertically between two chords of `t`. -/
theorem mem_convexHull_of_vertical_sandwich {t : Set (EuclideanSpace ℝ (Fin 2))}
    {b q r : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ convexHull ℝ t) (hr : r ∈ convexHull ℝ t)
    (hqx : q.ofLp 0 = b.ofLp 0) (hrx : r.ofLp 0 = b.ofLp 0)
    (hlow : r.ofLp 1 < b.ofLp 1) (hhigh : b.ofLp 1 < q.ofLp 1) :
    b ∈ convexHull ℝ t := by
  let u : ℝ := (b.ofLp 1 - r.ofLp 1) / (q.ofLp 1 - r.ofLp 1)
  have hden : 0 < q.ofLp 1 - r.ofLp 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
  have hu1 : 0 ≤ 1 - u := by
    have : u ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have heq : (1 - u) • r + u • q = b := by
    ext i
    fin_cases i
    · change (1 - u) * r.ofLp 0 + u * q.ofLp 0 = b.ofLp 0
      rw [hqx, hrx]
      ring
    · change (1 - u) * r.ofLp 1 + u * q.ofLp 1 = b.ofLp 1
      dsimp [u]
      field_simp [hden.ne']
      ring
  rw [← heq]
  exact convex_convexHull ℝ t hr hq hu1 hu0 (by ring)

/-- Vertical intersection on a chord in `convexHull ℝ t`: for `u, v ∈ t` with
`u.ofLp 0 < b.ofLp 0 < v.ofLp 0`, the point `w` on segment `uv` with `w.ofLp 0 = b.ofLp 0` lies in
`convexHull ℝ t` and satisfies `b.ofLp 1 - w.ofLp 1 = planeOrient u v b / (v.ofLp 0 - u.ofLp 0)`.
Use with `mem_convexHull_of_vertical_sandwich` to compare a point against chords above and below it. -/
theorem exists_vertical_point_in_convexHull {t : Set (EuclideanSpace ℝ (Fin 2))}
    {u v b : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ t) (hv : v ∈ t)
    (hub : u.ofLp 0 < b.ofLp 0) (hbv : b.ofLp 0 < v.ofLp 0) :
    ∃ w ∈ convexHull ℝ t, w.ofLp 0 = b.ofLp 0 ∧
      b.ofLp 1 - w.ofLp 1 = planeOrient u v b / (v.ofLp 0 - u.ofLp 0) := by
  let s : ℝ := (b.ofLp 0 - u.ofLp 0) / (v.ofLp 0 - u.ofLp 0)
  have hden : 0 < v.ofLp 0 - u.ofLp 0 := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : 0 ≤ 1 - s := by
    have : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  refine ⟨(1 - s) • u + s • v,
    convex_convexHull ℝ t (subset_convexHull ℝ t hu) (subset_convexHull ℝ t hv) hs1 hs0 (by ring),
    ?_, ?_⟩
  · change (1 - s) * u.ofLp 0 + s * v.ofLp 0 = b.ofLp 0
    dsimp [s]; field_simp [hden.ne']; ring
  · change b.ofLp 1 - ((1 - s) * u.ofLp 1 + s * v.ofLp 1) =
      planeOrient u v b / (v.ofLp 0 - u.ofLp 0)
    unfold planeOrient
    dsimp [s]; field_simp [hden.ne']; ring

end LinearConvexity

section CupsAndCaps

/-- Construct a point in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) from Cartesian coordinates `(x, y)`.
Use with `mkPt_zero` and `mkPt_one` when building explicit planar point configurations. -/
noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- First coordinate of `mkPt x y`: `(mkPt x y).ofLp 0 = x`.
Use to simplify `x`-coordinates of points built with `mkPt`. -/
@[simp] theorem mkPt_zero (x y : ℝ) : (mkPt x y).ofLp 0 = x := rfl

/-- Second coordinate of `mkPt x y`: `(mkPt x y).ofLp 1 = y`.
Use to simplify `y`-coordinates of points built with `mkPt`. -/
@[simp] theorem mkPt_one (x y : ℝ) : (mkPt x y).ofLp 1 = y := rfl

/-- Slope `(b.ofLp 1 - a.ofLp 1) / (b.ofLp 0 - a.ofLp 0)` of the segment between two points in
`ℝ²`. Use for planar cup/cap monotonicity and Erdős–Szekeres orientation calculations. -/
noncomputable def planeSlope (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b.ofLp 1 - a.ofLp 1) / (b.ofLp 0 - a.ofLp 0)

/-- A finite point set in `ℝ²` has pairwise distinct `x`-coordinates. Use as the standard
non-verticality hypothesis before sorting points by `x`-coordinate or forming cups and caps. -/
def XDistinct (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a.ofLp 0 = b.ofLp 0 → a = b

/-- A `k`-cup in `ℝ²`: `k` points with strictly increasing `x`-coordinates and strictly increasing
slopes (`planeSlope (f i) (f j) < planeSlope (f j) (f m)` for `i < j < m`). Use for Erdős–Szekeres
convex-position decompositions and upper/lower chain arguments. -/
def IsCup {k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i => (f i).ofLp 0) ∧
    ∀ i j m : Fin k, i < j → j < m → planeSlope (f i) (f j) < planeSlope (f j) (f m)

/-- A `k`-cap in `ℝ²`: `k` points with strictly increasing `x`-coordinates and strictly decreasing
slopes (`planeSlope (f j) (f m) < planeSlope (f i) (f j)` for `i < j < m`). Use for Erdős–Szekeres
convex-position decompositions and upper/lower chain arguments. -/
def IsCap {k : ℕ} (f : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i => (f i).ofLp 0) ∧
    ∀ i j m : Fin k, i < j → j < m → planeSlope (f j) (f m) < planeSlope (f i) (f j)

/-- A finite point set `P` in `ℝ²` contains a `k`-cup. Use with `cups_caps_theorem` and
`exists_cup_cap_free`. -/
def HasCup (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, f i ∈ P) ∧ IsCup f

/-- A finite point set `P` in `ℝ²` contains a `k`-cap. Use with `cups_caps_theorem` and
`exists_cup_cap_free`. -/
def HasCap (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, f i ∈ P) ∧ IsCap f

/-- Linear horizontal shear `(x, y) ↦ (x + t * y, y)` as a linear equivalence on `ℝ²`.
Use with `exists_shearX_xDistinct` to make a finite planar set `XDistinct` while preserving
collinearity and convex position. -/
noncomputable def shearX (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (p.ofLp 0 + t * p.ofLp 1) (p.ofLp 1)
  invFun p := mkPt (p.ofLp 0 - t * p.ofLp 1) (p.ofLp 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp [mkPt]; ring
    · simp [mkPt]
  map_smul' c p := by
    ext i; fin_cases i
    · simp [mkPt]; ring
    · simp [mkPt]
  left_inv p := by ext i; fin_cases i <;> simp [mkPt]
  right_inv p := by ext i; fin_cases i <;> simp [mkPt]

/-- Reflection `(x, y) ↦ (x, -y)` across the `x`-axis as a linear equivalence on `ℝ²`.
Use to dualize cups and caps or transport planar configurations across `x`-axis symmetry. -/
noncomputable def reflX :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (p.ofLp 0) (-p.ofLp 1)
  invFun p := mkPt (p.ofLp 0) (-p.ofLp 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp [mkPt]
    · simp [mkPt]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp [mkPt]
  left_inv p := by ext i; fin_cases i <;> simp [mkPt]
  right_inv p := by ext i; fin_cases i <;> simp [mkPt]

/-- For three points in `ℝ²` with `a.ofLp 0 < b.ofLp 0 < c.ofLp 0`, the sign of
`planeOrient a b c` matches `planeSlope a b < planeSlope b c` / `planeSlope b c < planeSlope a b` /
equality, and the chord slope `planeSlope a c` lies strictly between `planeSlope a b` and
`planeSlope b c`. Use to convert between orientation signs, collinearity, and slope ordering. -/
theorem planeOrient_and_planeSlope_between {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a.ofLp 0 < b.ofLp 0) (hbc : b.ofLp 0 < c.ofLp 0) :
    (0 < planeOrient a b c ↔ planeSlope a b < planeSlope b c) ∧
    (planeOrient a b c < 0 ↔ planeSlope b c < planeSlope a b) ∧
    (planeOrient a b c = 0 ↔ planeSlope a b = planeSlope b c) ∧
    (planeSlope a b < planeSlope b c →
      planeSlope a b < planeSlope a c ∧ planeSlope a c < planeSlope b c) ∧
    (planeSlope b c < planeSlope a b →
      planeSlope b c < planeSlope a c ∧ planeSlope a c < planeSlope a b) := by
  have hdx1 : 0 < b.ofLp 0 - a.ofLp 0 := sub_pos.mpr hab
  have hdx2 : 0 < c.ofLp 0 - b.ofLp 0 := sub_pos.mpr hbc
  have hdx12 : 0 < c.ofLp 0 - a.ofLp 0 := by linarith
  have hprod : 0 < (b.ofLp 0 - a.ofLp 0) * (c.ofLp 0 - b.ofLp 0) := mul_pos hdx1 hdx2
  have horient : planeOrient a b c =
      (b.ofLp 0 - a.ofLp 0) * (c.ofLp 0 - b.ofLp 0) * (planeSlope b c - planeSlope a b) := by
    unfold planeOrient planeSlope
    field_simp
    ring
  have hdiff1 : planeSlope a c - planeSlope a b =
      ((c.ofLp 0 - b.ofLp 0) / (c.ofLp 0 - a.ofLp 0)) * (planeSlope b c - planeSlope a b) := by
    unfold planeSlope
    field_simp
    ring
  have hdiff2 : planeSlope b c - planeSlope a c =
      ((b.ofLp 0 - a.ofLp 0) / (c.ofLp 0 - a.ofLp 0)) * (planeSlope b c - planeSlope a b) := by
    unfold planeSlope
    field_simp
    ring
  have hw1 : 0 < (c.ofLp 0 - b.ofLp 0) / (c.ofLp 0 - a.ofLp 0) := div_pos hdx2 hdx12
  have hw2 : 0 < (b.ofLp 0 - a.ofLp 0) / (c.ofLp 0 - a.ofLp 0) := div_pos hdx1 hdx12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
  · rw [horient, mul_eq_zero, or_iff_right hprod.ne', sub_eq_zero, eq_comm]
  · intro h; constructor <;> nlinarith
  · intro h; constructor <;> nlinarith

private lemma cup_slope_bounds {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        planeSlope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩)) :
    ∀ d i : ℕ, ∀ (hi : i + d + 1 < k),
      planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) ≤
          planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ∧
        planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          planeSlope (f ⟨i + d, by omega⟩) (f ⟨i + d + 1, hi⟩)
  | 0, i, hi => ⟨le_rfl, le_rfl⟩
  | d + 1, i, hi => by
      have ih := cup_slope_bounds hx hadj d i (by omega)
      have h_adj := hadj (i + d) (by omega)
      have h_lt : planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, by omega⟩) <
          planeSlope (f ⟨i + d + 1, by omega⟩) (f ⟨i + d + 2, hi⟩) :=
        lt_of_le_of_lt ih.2 h_adj
      have hx1 : (f ⟨i, by omega⟩).ofLp 0 < (f ⟨i + d + 1, by omega⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hx2 : (f ⟨i + d + 1, by omega⟩).ofLp 0 < (f ⟨i + d + 2, hi⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hbet := (planeOrient_and_planeSlope_between hx1 hx2).2.2.2.1 h_lt
      exact ⟨le_trans ih.1 hbet.1.le, hbet.2.le⟩

/-- Adjacent slope strict monotonicity implies the full all-triples `IsCup` condition. Use when
extending a cup by one point so only the new adjacent triple needs checking. -/
theorem isCup_of_adj {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        planeSlope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩)) :
    IsCup f := by
  refine ⟨hx, fun i j m hij hjm => ?_⟩
  have h1 := (cup_slope_bounds hx hadj (j.val - i.val - 1) i.val (by omega)).2
  have h2 := (cup_slope_bounds hx hadj (m.val - j.val - 1) j.val (by omega)).1
  have h_adj := hadj (j.val - 1) (by omega)
  have hj1 : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj2 : (⟨i.val + (j.val - i.val - 1), by omega⟩ : Fin k) = ⟨j.val - 1, by omega⟩ := by
    ext; simp; omega
  have hj3 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj4 : (⟨j.val - 1 + 2, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := by
    ext; simp; omega
  have hm1 : (⟨j.val + (m.val - j.val - 1) + 1, by omega⟩ : Fin k) = m := by
    ext; simp; omega
  rw [hj1, hj2] at h1
  rw [hm1] at h2
  rw [hj3, hj4] at h_adj
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h_adj h2)

private lemma cap_slope_bounds {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      planeSlope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩) <
        planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) :
    ∀ d i : ℕ, ∀ (hi : i + d + 1 < k),
      planeSlope (f ⟨i + d, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ∧
        planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)
  | 0, i, hi => ⟨le_rfl, le_rfl⟩
  | d + 1, i, hi => by
      have ih := cap_slope_bounds hx hadj d i (by omega)
      have h_adj := hadj (i + d) (by omega)
      have h_lt : planeSlope (f ⟨i + d + 1, by omega⟩) (f ⟨i + d + 2, hi⟩) <
          planeSlope (f ⟨i, by omega⟩) (f ⟨i + d + 1, by omega⟩) :=
        lt_of_lt_of_le h_adj ih.1
      have hx1 : (f ⟨i, by omega⟩).ofLp 0 < (f ⟨i + d + 1, by omega⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hx2 : (f ⟨i + d + 1, by omega⟩).ofLp 0 < (f ⟨i + d + 2, hi⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hbet := (planeOrient_and_planeSlope_between hx1 hx2).2.2.2.2 h_lt
      exact ⟨hbet.1.le, le_trans hbet.2.le ih.2⟩

/-- Adjacent slope strict antitonicity implies the full all-triples `IsCap` condition. Use when
extending a cap by one point so only the new adjacent triple needs checking. -/
theorem isCap_of_adj {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      planeSlope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩) <
        planeSlope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) :
    IsCap f := by
  refine ⟨hx, fun i j m hij hjm => ?_⟩
  have h1 := (cap_slope_bounds hx hadj (j.val - i.val - 1) i.val (by omega)).1
  have h2 := (cap_slope_bounds hx hadj (m.val - j.val - 1) j.val (by omega)).2
  have h_adj := hadj (j.val - 1) (by omega)
  have hj1 : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj2 : (⟨i.val + (j.val - i.val - 1), by omega⟩ : Fin k) = ⟨j.val - 1, by omega⟩ := by
    ext; simp; omega
  have hj3 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj4 : (⟨j.val - 1 + 2, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := by
    ext; simp; omega
  have hm1 : (⟨j.val + (m.val - j.val - 1) + 1, by omega⟩ : Fin k) = m := by
    ext; simp; omega
  rw [hj1, hj2] at h1
  rw [hm1] at h2
  rw [hj3, hj4] at h_adj
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le h_adj h1)

/-- Every finite point set `P` in `ℝ²` can be horizontally sheared via `shearX t` so that
`P.image (shearX t)` is `XDistinct`. Combine with `collinear_of_linearEquiv_image` and
`convexPosition_of_linearEquiv_image` to reduce general finite planar configurations to `XDistinct`
ones without losing collinearity or convex position. -/
theorem exists_shearX_xDistinct (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ t : ℝ, XDistinct (P.image (shearX t)) := by
  classical
  let bad : Finset ℝ :=
    (P ×ˢ P).image (fun ab => -(ab.1.ofLp 0 - ab.2.ofLp 0) / (ab.1.ofLp 1 - ab.2.ofLp 1))
  let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  have ht : t ∉ bad := by
    intro hmem
    have hne : bad.Nonempty := ⟨t, hmem⟩
    have hle := Finset.le_max' bad t hmem
    dsimp [t] at hle
    simp only [hne, ↓reduceDIte] at hle
    linarith
  refine ⟨t, fun u hu v hv huv => ?_⟩
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  have hx_eq : a.ofLp 0 + t * a.ofLp 1 = b.ofLp 0 + t * b.ofLp 1 := by
    simpa [shearX] using huv
  by_cases hy : a.ofLp 1 = b.ofLp 1
  · have hx : a.ofLp 0 = b.ofLp 0 := by rw [hy] at hx_eq; linarith
    have hab : a = b := by
      ext i; fin_cases i <;> [exact hx; exact hy]
    rw [hab]
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    have hne : a.ofLp 1 - b.ofLp 1 ≠ 0 := sub_ne_zero.mpr hy
    field_simp
    linarith

/-- Every `k`-cup is in convex position: `p ∉ convexHull ℝ (Set.range f \ {p})` for all
`p ∈ Set.range f`. Use to turn an `IsCup` sequence into a convex `k`-gon (`ConvexIndep`). -/
theorem not_mem_convexHull_sdiff_of_isCup {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCup f) :
    ∀ p ∈ Set.range f, p ∉ convexHull ℝ (Set.range f \ {p}) := by
  rintro _ ⟨i, rfl⟩ hmem
  by_cases hi0 : i.val = 0
  · let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun p => -p.ofLp 0
        map_add' := fun p q => by simp; ring
        map_smul' := fun c p => by simp }
    refine not_mem_convexHull_of_linear_lt L ?_ hmem
    rintro q ⟨⟨j, rfl⟩, hne⟩
    have hij : i < j := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (fun heq => hne (congrArg f heq.symm))
    exact neg_lt_neg (h.1 hij)
  · by_cases hik : i.val + 1 = k
    · let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        { toFun := fun p => p.ofLp 0
          map_add' := fun p q => by simp
          map_smul' := fun c p => by simp }
      refine not_mem_convexHull_of_linear_lt L ?_ hmem
      rintro q ⟨⟨j, rfl⟩, hne⟩
      have hji : j < i := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (fun heq => hne (congrArg f heq))
      exact h.1 hji
    · let iM : Fin k := ⟨i.val - 1, by omega⟩
      let iP : Fin k := ⟨i.val + 1, by omega⟩
      have hiMi : iM < i := Fin.lt_def.mpr (by simp [iM]; omega)
      have hiiP : i < iP := Fin.lt_def.mpr (by simp [iP])
      let sM : ℝ := planeSlope (f iM) (f i)
      let sP : ℝ := planeSlope (f i) (f iP)
      have hsMP : sM < sP := h.2 iM i iP hiMi hiiP
      let m : ℝ := (sM + sP) / 2
      have hmM : sM < m := by dsimp [m]; linarith
      have hmP : m < sP := by dsimp [m]; linarith
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        { toFun := fun p => m * p.ofLp 0 - p.ofLp 1
          map_add' := fun p q => by simp; ring
          map_smul' := fun c p => by simp; ring }
      refine not_mem_convexHull_of_linear_lt L ?_ hmem
      rintro q ⟨⟨j, rfl⟩, hne⟩
      have hji_or_ij : j < i ∨ i < j := lt_or_gt_of_ne (fun heq => hne (congrArg f heq))
      rcases hji_or_ij with hji | hij
      · have hslope_le : planeSlope (f j) (f i) ≤ sM := by
          by_cases hjM : j = iM
          · subst hjM; exact le_rfl
          · have hjM_lt : j < iM := lt_of_le_of_ne (Fin.le_def.mpr (by simp [iM]; omega)) hjM
            have hbet := (planeOrient_and_planeSlope_between (h.1 hjM_lt) (h.1 hiMi)).2.2.2.1
              (h.2 j iM i hjM_lt hiMi)
            exact hbet.2.le
        have hdx : 0 < (f i).ofLp 0 - (f j).ofLp 0 := sub_pos.mpr (h.1 hji)
        have hdy : (f i).ofLp 1 - (f j).ofLp 1 =
            planeSlope (f j) (f i) * ((f i).ofLp 0 - (f j).ofLp 0) := by
          unfold planeSlope; field_simp [hdx.ne']
        have hlt : (f i).ofLp 1 - (f j).ofLp 1 < m * ((f i).ofLp 0 - (f j).ofLp 0) := by
          rw [hdy]
          exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hslope_le hmM) hdx
        dsimp [L]
        linarith
      · have hslope_ge : sP ≤ planeSlope (f i) (f j) := by
          by_cases hjP : j = iP
          · subst hjP; exact le_rfl
          · have hiPj_lt : iP < j := lt_of_le_of_ne (Fin.le_def.mpr (by simp [iP]; omega)) (Ne.symm hjP)
            have hbet := (planeOrient_and_planeSlope_between (h.1 hiiP) (h.1 hiPj_lt)).2.2.2.1
              (h.2 i iP j hiiP hiPj_lt)
            exact hbet.1.le
        have hdx : 0 < (f j).ofLp 0 - (f i).ofLp 0 := sub_pos.mpr (h.1 hij)
        have hdy : (f j).ofLp 1 - (f i).ofLp 1 =
            planeSlope (f i) (f j) * ((f j).ofLp 0 - (f i).ofLp 0) := by
          unfold planeSlope; field_simp [hdx.ne']
        have hlt : m * ((f j).ofLp 0 - (f i).ofLp 0) < (f j).ofLp 1 - (f i).ofLp 1 := by
          rw [hdy]
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hmP hslope_ge) hdx
        dsimp [L]
        linarith

/-- Every `k`-cap is in convex position: `p ∉ convexHull ℝ (Set.range f \ {p})` for all
`p ∈ Set.range f`, proved by reflecting across the `x`-axis via `reflX` to a cup. Use to turn an
`IsCap` sequence into a convex `k`-gon (`ConvexIndep`). -/
theorem not_mem_convexHull_sdiff_of_isCap {k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : IsCap f) :
    ∀ p ∈ Set.range f, p ∉ convexHull ℝ (Set.range f \ {p}) := by
  let g : Fin k → EuclideanSpace ℝ (Fin 2) := fun i => reflX (f i)
  have hg : IsCup g := by
    refine ⟨fun i j hij => by simpa [g, reflX] using h.1 hij, fun i j m hij hjm => ?_⟩
    have hsl : ∀ a b, planeSlope (reflX a) (reflX b) = -planeSlope a b := by
      intro a b
      unfold planeSlope
      simp [reflX]
      ring
    dsimp [g]
    rw [hsl, hsl]
    exact neg_lt_neg (h.2 i j m hij hjm)
  have hconv := not_mem_convexHull_sdiff_of_isCup hg
  have hrange : Set.range f = reflX.symm '' Set.range g := by
    ext p
    simp [g]
  rw [hrange]
  exact convexPosition_of_linearEquiv_image reflX.symm hconv

/-- Erdős–Szekeres Cups–Caps theorem: any `x`-distinct finite set `P` in `ℝ²` with no three
collinear points and `P.card ≥ (k + l - 4).choose (k - 2) + 1` (`k, l ≥ 2`) contains a `k`-cup or
an `l`-cap. Use as the combinatorial engine for Erdős–Szekeres upper bounds. -/
theorem cups_caps_theorem :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      XDistinct P →
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) →
      (k + l - 4).choose (k - 2) + 1 ≤ P.card →
      HasCup k P ∨ HasCap l P := by
  classical
  have two_pts : ∀ {P : Finset (EuclideanSpace ℝ (Fin 2))}, XDistinct P → 2 ≤ P.card →
      ∃ a ∈ P, ∃ b ∈ P, a.ofLp 0 < b.ofLp 0 := by
    intro P hX hcard
    rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨x, hx⟩
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (P.erase x).card) with ⟨y, hy⟩
    rw [Finset.mem_erase] at hy
    have hne : x.ofLp 0 ≠ y.ofLp 0 := fun h => hy.1 (hX x hx y hy.2 h).symm
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, hx, y, hy.2, hxy⟩
    · exact ⟨y, hy.2, x, hx, hyx⟩
  have base_cup : ∀ {l : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}, 2 ≤ l → XDistinct P →
      (2 + l - 4).choose (2 - 2) + 1 ≤ P.card → HasCup 2 P := by
    intro l P hl hX hcard
    have h2 : 2 ≤ P.card := by simpa using hcard
    rcases two_pts hX h2 with ⟨a, ha, b, hb, hab⟩
    refine ⟨![a, b], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j m hij hjm
      omega
  have base_cap : ∀ {k : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}, 2 ≤ k → XDistinct P →
      (k + 2 - 4).choose (k - 2) + 1 ≤ P.card → HasCap 2 P := by
    intro k P hk hX hcard
    have hEq : k + 2 - 4 = k - 2 := by omega
    have h2 : 2 ≤ P.card := by
      rw [hEq, Nat.choose_self] at hcard
      exact hcard
    rcases two_pts hX h2 with ⟨a, ha, b, hb, hab⟩
    refine ⟨![a, b], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j m hij hjm
      omega
  have main : ∀ s k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      XDistinct P →
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) →
      (k + l - 4).choose (k - 2) + 1 ≤ P.card →
      HasCup k P ∨ HasCap l P := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro k l hsum hk hl P hX hNT hcard
      by_cases hk2 : k = 2
      · subst hk2
        exact Or.inl (base_cup hl hX hcard)
      · by_cases hl2 : l = 2
        · subst hl2
          exact Or.inr (base_cap hk hX hcard)
        · have hk3 : 3 ≤ k := by omega
          have hl3 : 3 ≤ l := by omega
          let E : Finset (EuclideanSpace ℝ (Fin 2)) :=
            P.filter (fun p => ∃ f : Fin (k - 1) → EuclideanSpace ℝ (Fin 2),
              (∀ i, f i ∈ P) ∧ IsCup f ∧ f ⟨k - 2, by omega⟩ = p)
          let R : Finset (EuclideanSpace ℝ (Fin 2)) := P \ E
          have hEP : E ⊆ P := Finset.filter_subset _ P
          have hRP : R ⊆ P := Finset.sdiff_subset
          have hXR : XDistinct R := fun a ha b hb => hX a (hRP ha) b (hRP hb)
          have hXE : XDistinct E := fun a ha b hb => hX a (hEP ha) b (hEP hb)
          have hNTR : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a ≠ b → b ≠ c → a ≠ c →
              ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
            fun a ha b hb c hc => hNT a (hRP ha) b (hRP hb) c (hRP hc)
          have hNTE : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a ≠ b → b ≠ c → a ≠ c →
              ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
            fun a ha b hb c hc => hNT a (hEP ha) b (hEP hb) c (hEP hc)
          have hsplit : R.card + E.card = P.card := Finset.card_sdiff_add_card_eq_card hEP
          have hchoose : (k + l - 4).choose (k - 2) =
              (k + l - 5).choose (k - 3) + (k + l - 5).choose (k - 2) := by
            have h1 : k + l - 4 = (k + l - 5) + 1 := by omega
            have h2 : k - 2 = (k - 3) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          by_cases hR : (k + l - 5).choose (k - 3) + 1 ≤ R.card
          · have hR' : ((k - 1) + l - 4).choose ((k - 1) - 2) + 1 ≤ R.card := by
              have ha : (k - 1) + l - 4 = k + l - 5 := by omega
              have hb : (k - 1) - 2 = k - 3 := by omega
              rw [ha, hb]
              exact hR
            rcases ih (s - 1) (by omega) (k - 1) l (by omega) (by omega) hl R hXR hNTR hR' with
              ⟨f, hfR, hfcup⟩ | ⟨g, hgR, hgcap⟩
            · exfalso
              have hmemR : f ⟨k - 2, by omega⟩ ∈ R := hfR ⟨k - 2, by omega⟩
              have hnotE : f ⟨k - 2, by omega⟩ ∉ E := (Finset.mem_sdiff.mp hmemR).2
              apply hnotE
              refine Finset.mem_filter.mpr ⟨hRP hmemR, f, fun i => hRP (hfR i), hfcup, rfl⟩
            · exact Or.inr ⟨g, fun i => hRP (hgR i), hgcap⟩
          · have hE : (k + l - 5).choose (k - 2) + 1 ≤ E.card := by omega
            have hE' : (k + (l - 1) - 4).choose (k - 2) + 1 ≤ E.card := by
              have ha : k + (l - 1) - 4 = k + l - 5 := by omega
              rw [ha]
              exact hE
            rcases ih (s - 1) (by omega) k (l - 1) (by omega) hk (by omega) E hXE hNTE hE' with
              ⟨f, hfE, hfcup⟩ | ⟨g, hgE, hgcap⟩
            · exact Or.inl ⟨f, fun i => hEP (hfE i), hfcup⟩
            · have hbE : g ⟨0, by omega⟩ ∈ E := hgE ⟨0, by omega⟩
              rcases Finset.mem_filter.mp hbE with ⟨hbP, f, hfP, hfcup, hfeq⟩
              let a : EuclideanSpace ℝ (Fin 2) := f ⟨k - 3, by omega⟩
              let b : EuclideanSpace ℝ (Fin 2) := g ⟨0, by omega⟩
              let c : EuclideanSpace ℝ (Fin 2) := g ⟨1, by omega⟩
              have haP : a ∈ P := hfP ⟨k - 3, by omega⟩
              have hcP : c ∈ P := hEP (hgE ⟨1, by omega⟩)
              have hab_x : a.ofLp 0 < b.ofLp 0 := by
                have hlt : (⟨k - 3, by omega⟩ : Fin (k - 1)) < ⟨k - 2, by omega⟩ :=
                  Fin.lt_def.mpr (by simp; omega)
                simpa [a, b, hfeq] using hfcup.1 hlt
              have hbc_x : b.ofLp 0 < c.ofLp 0 := by
                have hlt : (⟨0, by omega⟩ : Fin (l - 1)) < ⟨1, by omega⟩ :=
                  Fin.lt_def.mpr (by simp)
                exact hgcap.1 hlt
              have hab : a ≠ b := fun h => by
                have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
                linarith
              have hbc : b ≠ c := fun h => by
                have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
                linarith
              have hac : a ≠ c := fun h => by
                have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
                linarith
              have hncol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
                hNT a haP b hbP c hcP hab hbc hac
              have hor : planeOrient a b c ≠ 0 :=
                fun h0 => hncol (collinear_of_planeOrient_eq_zero h0)
              have hne_slope : planeSlope a b ≠ planeSlope b c :=
                mt (planeOrient_and_planeSlope_between hab_x hbc_x).2.2.1.mpr hor
              rcases lt_or_gt_of_ne hne_slope with hsl | hsl
              · left
                let f' : Fin k → EuclideanSpace ℝ (Fin 2) := fun i =>
                  if hi : i.val < k - 1 then f ⟨i.val, hi⟩ else c
                refine ⟨f', fun i => ?_, isCup_of_adj ?_ ?_⟩
                · dsimp [f']
                  split_ifs <;> [exact hfP _; exact hcP]
                · intro i j hij
                  dsimp [f']
                  split_ifs with hi hj
                  · exact hfcup.1 (Fin.lt_def.mpr hij)
                  · have hle : (⟨i.val, hi⟩ : Fin (k - 1)) ≤ ⟨k - 2, by omega⟩ :=
                      Fin.le_def.mpr (by simp; omega)
                    have hxle : (f ⟨i.val, hi⟩).ofLp 0 ≤ b.ofLp 0 := by
                      simpa [b, hfeq] using hfcup.1.monotone hle
                    exact lt_of_le_of_lt hxle hbc_x
                  · omega
                  · omega
                · intro i hi
                  dsimp [f']
                  by_cases hik : i + 2 < k - 1
                  · have hi0 : i < k - 1 := by omega
                    have hi1 : i + 1 < k - 1 := by omega
                    simp only [hi0, hi1, hik, ↓reduceDIte]
                    exact hfcup.2 ⟨i, hi0⟩ ⟨i + 1, hi1⟩ ⟨i + 2, hik⟩
                      (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
                  · have hik0 : i < k - 1 := by omega
                    have hik1 : i + 1 < k - 1 := by omega
                    have hik2 : ¬ (i + 2 < k - 1) := hik
                    simp only [hik0, hik1, hik2, ↓reduceDIte]
                    have heq0 : (⟨i, hik0⟩ : Fin (k - 1)) = ⟨k - 3, by omega⟩ := by
                      ext; simp; omega
                    have heq1 : (⟨i + 1, hik1⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := by
                      ext; simp; omega
                    rw [heq0, heq1, hfeq]
                    exact hsl
              · right
                let g' : Fin l → EuclideanSpace ℝ (Fin 2) := fun i =>
                  if hi : i.val = 0 then a else g ⟨i.val - 1, by omega⟩
                refine ⟨g', fun i => ?_, isCap_of_adj ?_ ?_⟩
                · dsimp [g']
                  split_ifs <;> [exact haP; exact hEP (hgE _)]
                · intro i j hij
                  dsimp [g']
                  split_ifs with hi hj
                  · omega
                  · have hle : (⟨0, by omega⟩ : Fin (l - 1)) ≤ ⟨j.val - 1, by omega⟩ :=
                      Fin.le_def.mpr (by simp)
                    have hxle : b.ofLp 0 ≤ (g ⟨j.val - 1, by omega⟩).ofLp 0 := by
                      simpa [b] using hgcap.1.monotone hle
                    exact lt_of_lt_of_le hab_x hxle
                  · omega
                  · exact hgcap.1 (Fin.lt_def.mpr (by simp; omega))
                · intro i hi
                  by_cases hi0 : i = 0
                  · subst hi0
                    have h0 : g' ⟨0, by omega⟩ = a := by simp [g']
                    have h1 : g' ⟨0 + 1, by omega⟩ = g ⟨0, by omega⟩ := by simp [g']
                    have h2 : g' ⟨0 + 2, by omega⟩ = g ⟨1, by omega⟩ := by simp [g']
                    rw [h0, h1, h2]
                    exact hsl
                  · have h0 : g' ⟨i, by omega⟩ = g ⟨i - 1, by omega⟩ := by simp [g', hi0]
                    have h1 : g' ⟨i + 1, by omega⟩ = g ⟨i, by omega⟩ := by simp [g']
                    have h2 : g' ⟨i + 2, by omega⟩ = g ⟨i + 1, by omega⟩ := by simp [g']
                    rw [h0, h1, h2]
                    exact hgcap.2 ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ⟨i + 1, by omega⟩
                      (Fin.lt_def.mpr (by simp; omega)) (Fin.lt_def.mpr (by simp))
  exact fun k l hk hl P hX hNT hcard => main (k + l) k l rfl hk hl P hX hNT hcard

/-- Affine flattening and translation in `ℝ²`: any finite `XDistinct` set `P` can be affinely
mapped to a set `Q` inside the open box `(cx - δ, cx + δ) × (cy - δ, cy + δ)` with all pairwise
slopes in `(-ε, ε)`, preserving cardinality, `XDistinct`, non-collinearity of triples, `¬ HasCup`,
and `¬ HasCap`. Use when assembling separated flattened blocks in planar constructions. -/
theorem flatten_translate (P : Finset (EuclideanSpace ℝ (Fin 2))) (cx cy δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hx : XDistinct P) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = P.card ∧
      XDistinct Q ∧
      ((∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → b ≠ c → a ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ k, ¬ HasCup k P → ¬ HasCup k Q) ∧
      (∀ l, ¬ HasCap l P → ¬ HasCap l Q) ∧
      (∀ p ∈ Q, |p.ofLp 0 - cx| < δ ∧ |p.ofLp 1 - cy| < δ) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → |planeSlope p q| < ε) := by
  classical
  let Mx : ℝ := 1 + ∑ p ∈ P, |p.ofLp 0|
  let My : ℝ := 1 + ∑ p ∈ P, |p.ofLp 1|
  let Ms : ℝ := 1 + ∑ p ∈ P, ∑ q ∈ P, |planeSlope p q|
  have hMx : 0 < Mx := by
    have hnonneg : 0 ≤ ∑ p ∈ P, |p.ofLp 0| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hMy : 0 < My := by
    have hnonneg : 0 ≤ ∑ p ∈ P, |p.ofLp 1| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hMs : 0 < Ms := by
    have hnonneg : 0 ≤ ∑ p ∈ P, ∑ q ∈ P, |planeSlope p q| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hboundX : ∀ p ∈ P, |p.ofLp 0| < Mx := fun p hp => by
    have hle := Finset.single_le_sum (fun q _ => abs_nonneg (q.ofLp 0)) hp
    dsimp [Mx]
    linarith
  have hboundY : ∀ p ∈ P, |p.ofLp 1| < My := fun p hp => by
    have hle := Finset.single_le_sum (fun q _ => abs_nonneg (q.ofLp 1)) hp
    dsimp [My]
    linarith
  have hboundS : ∀ p ∈ P, ∀ q ∈ P, |planeSlope p q| < Ms := fun p hp q hq => by
    have hle1 : |planeSlope p q| ≤ ∑ q' ∈ P, |planeSlope p q'| :=
      Finset.single_le_sum (fun q' _ => abs_nonneg (planeSlope p q')) hq
    have hle2 : ∑ q' ∈ P, |planeSlope p q'| ≤ ∑ p' ∈ P, ∑ q' ∈ P, |planeSlope p' q'| :=
      Finset.single_le_sum (f := fun p' => ∑ q' ∈ P, |planeSlope p' q'|)
        (fun p' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hp
    dsimp [Ms]
    linarith
  let α : ℝ := δ / Mx
  let β : ℝ := min (δ / My) (ε * α / Ms)
  have hα : 0 < α := div_pos hδ hMx
  have hβ : 0 < β := lt_min (div_pos hδ hMy) (div_pos (mul_pos hε hα) hMs)
  have hβ_box : β ≤ δ / My := min_le_left _ _
  have hβ_slope : β ≤ ε * α / Ms := min_le_right _ _
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => mkPt (cx + α * p.ofLp 0) (cy + β * p.ofLp 1)
  let fInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => mkPt ((q.ofLp 0 - cx) / α) ((q.ofLp 1 - cy) / β)
  have hfInv_f : ∀ p : EuclideanSpace ℝ (Fin 2), fInv (f p) = p := by
    intro p
    ext i
    fin_cases i
    · dsimp [fInv, f]
      field_simp [hα.ne']; ring
    · dsimp [fInv, f]
      field_simp [hβ.ne']; ring
  have hf_inj : Function.Injective f := fun a b hab => by
    have := congrArg fInv hab
    rwa [hfInv_f, hfInv_f] at this
  have hslope_f : ∀ a b : EuclideanSpace ℝ (Fin 2),
      planeSlope (f a) (f b) = (β / α) * planeSlope a b := by
    intro a b
    unfold planeSlope
    dsimp [f]
    have hnum : (cy + β * b.ofLp 1) - (cy + β * a.ofLp 1) = β * (b.ofLp 1 - a.ofLp 1) := by ring
    have hden : (cx + α * b.ofLp 0) - (cx + α * a.ofLp 0) = α * (b.ofLp 0 - a.ofLp 0) := by ring
    rw [hnum, hden, div_mul_div_comm]
  have hslope_fInv : ∀ u v : EuclideanSpace ℝ (Fin 2),
      planeSlope (fInv u) (fInv v) = (α / β) * planeSlope u v := by
    intro u v
    unfold planeSlope
    dsimp [fInv]
    have hnum : (v.ofLp 1 - cy) / β - (u.ofLp 1 - cy) / β = (v.ofLp 1 - u.ofLp 1) / β := by
      ring
    have hden : (v.ofLp 0 - cx) / α - (u.ofLp 0 - cx) / α = (v.ofLp 0 - u.ofLp 0) / α := by
      ring
    rw [hnum, hden]
    field_simp [hα.ne', hβ.ne']
  refine ⟨P.image f, Finset.card_image_of_injective P hf_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hx_eq : cx + α * a.ofLp 0 = cx + α * b.ofLp 0 := by
      simpa [f] using huv
    have hx_ab : a.ofLp 0 = b.ofLp 0 := mul_left_cancel₀ hα.ne' (by linarith)
    rw [hx a ha b hb hx_ab]
  · intro hnt _ ha _ hb _ hc huv hvw huw hcol
    rcases Finset.mem_image.mp ha with ⟨a, ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b, hb', rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c, hc', rfl⟩
    have hab : a ≠ b := fun h => huv (congrArg f h)
    have hbc : b ≠ c := fun h => hvw (congrArg f h)
    have hac : a ≠ c := fun h => huw (congrArg f h)
    have hor_f : planeOrient (f a) (f b) (f c) = 0 :=
      planeOrient_eq_zero_of_collinear hcol
    have hor_eq : planeOrient (f a) (f b) (f c) =
        α * β * planeOrient a b c := by
      unfold planeOrient
      dsimp [f]
      ring
    have hor : planeOrient a b c = 0 := by
      rw [hor_eq, mul_eq_zero] at hor_f
      exact hor_f.resolve_left (mul_pos hα hβ).ne'
    exact hnt a ha' b hb' c hc' hab hbc hac (collinear_of_planeOrient_eq_zero hor)
  · rintro k hno ⟨g, hgQ, hgcup⟩
    apply hno
    refine ⟨fun i => fInv (g i), fun i => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp (hgQ i) with ⟨p, hp, hp_eq⟩
      dsimp only
      rw [← hp_eq, hfInv_f]
      exact hp
    · intro i j hij
      dsimp [fInv]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hgcup.1 hij) cx) hα
    · intro i j m hij hjm
      rw [hslope_fInv, hslope_fInv]
      exact mul_lt_mul_of_pos_left (hgcup.2 i j m hij hjm) (div_pos hα hβ)
  · rintro l hno ⟨g, hgQ, hgcap⟩
    apply hno
    refine ⟨fun i => fInv (g i), fun i => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp (hgQ i) with ⟨p, hp, hp_eq⟩
      dsimp only
      rw [← hp_eq, hfInv_f]
      exact hp
    · intro i j hij
      dsimp [fInv]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hgcap.1 hij) cx) hα
    · intro i j m hij hjm
      rw [hslope_fInv, hslope_fInv]
      exact mul_lt_mul_of_pos_left (hgcap.2 i j m hij hjm) (div_pos hα hβ)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    constructor
    · have hsub : (f a).ofLp 0 - cx = α * a.ofLp 0 := by
        dsimp [f]; ring
      rw [hsub, abs_mul, abs_of_pos hα]
      calc α * |a.ofLp 0| < α * Mx := mul_lt_mul_of_pos_left (hboundX a ha) hα
        _ = δ := by dsimp [α]; field_simp [hMx.ne']
    · have hsub : (f a).ofLp 1 - cy = β * a.ofLp 1 := by
        dsimp [f]; ring
      rw [hsub, abs_mul, abs_of_pos hβ]
      calc β * |a.ofLp 1| ≤ (δ / My) * |a.ofLp 1| := mul_le_mul_of_nonneg_right hβ_box (abs_nonneg _)
        _ < (δ / My) * My := mul_lt_mul_of_pos_left (hboundY a ha) (div_pos hδ hMy)
        _ = δ := by field_simp [hMy.ne']
  · intro p hp q hq _hpq
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    rw [hslope_f, abs_mul, abs_of_pos (div_pos hβ hα)]
    have hba : β / α ≤ ε / Ms := by
      rw [div_le_iff₀ hα]
      calc β ≤ ε * α / Ms := hβ_slope
        _ = (ε / Ms) * α := by ring
    calc (β / α) * |planeSlope a b| ≤ (ε / Ms) * |planeSlope a b| :=
          mul_le_mul_of_nonneg_right hba (abs_nonneg _)
      _ < (ε / Ms) * Ms := mul_lt_mul_of_pos_left (hboundS a ha b hb) (div_pos hε hMs)
      _ = ε := by field_simp [hMs.ne']

/-- Erdős–Szekeres `T(k, l)` construction: for all `k, l ≥ 2`, there exists an `XDistinct`
set `P` of `(k + l - 4).choose (k - 2)` points in `ℝ²` with no three collinear points, no `k`-cup,
and no `l`-cap. Use as building blocks in tight Erdős–Szekeres lower-bound constructions. -/
theorem exists_cup_cap_free :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = (k + l - 4).choose (k - 2) ∧
        XDistinct P ∧
        (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ¬ HasCup k P ∧
        ¬ HasCap l P := by
  classical
  have main : ∀ s k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = (k + l - 4).choose (k - 2) ∧
        XDistinct P ∧
        (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
          ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ¬ HasCup k P ∧
        ¬ HasCap l P := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro k l hsum hk hl
      by_cases hbase : k = 2 ∨ l = 2
      · have hch : (k + l - 4).choose (k - 2) = 1 := by
          rcases hbase with rfl | rfl
          · simp
          · have hEq : k + 2 - 4 = k - 2 := by omega
            rw [hEq, Nat.choose_self]
        refine ⟨{mkPt 0 0}, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hch]
        · intro a ha b hb _
          rw [Finset.mem_singleton] at ha hb
          rw [ha, hb]
        · intro a ha b hb _ _ hab
          rw [Finset.mem_singleton] at ha hb
          exact absurd (ha.trans hb.symm) hab
        · rintro ⟨f, hfP, hfcup⟩
          have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
          have hlt := hfcup.1 h01
          have h0 : f ⟨0, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨0, by omega⟩)
          have h1 : f ⟨1, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨1, by omega⟩)
          dsimp only at hlt
          rw [h0, h1] at hlt
          exact lt_irrefl _ hlt
        · rintro ⟨f, hfP, hfcap⟩
          have h01 : (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
          have hlt := hfcap.1 h01
          have h0 : f ⟨0, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨0, by omega⟩)
          have h1 : f ⟨1, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨1, by omega⟩)
          dsimp only at hlt
          rw [h0, h1] at hlt
          exact lt_irrefl _ hlt
      · push Not at hbase
        have hk3 : 3 ≤ k := by omega
        have hl3 : 3 ≤ l := by omega
        rcases ih (s - 1) (by omega) (k - 1) l (by omega) (by omega) hl with
          ⟨P₁, hcard₁, hX₁, hNT₁, hNoCup₁, hNoCap₁⟩
        rcases ih (s - 1) (by omega) k (l - 1) (by omega) hk (by omega) with
          ⟨P₂, hcard₂, hX₂, hNT₂, hNoCup₂, hNoCap₂⟩
        rcases flatten_translate P₁ 0 0 (1 / 4) (1 / 10) (by norm_num) (by norm_num) hX₁ with
          ⟨A, hAcard, hXA, hNTA_imp, hANoCup_imp, hANoCap_imp, hAbox, hAslope⟩
        rcases flatten_translate P₂ 1 1 (1 / 4) (1 / 10) (by norm_num) (by norm_num) hX₂ with
          ⟨B, hBcard, hXB, hNTB_imp, hBNoCup_imp, hBNoCap_imp, hBbox, hBslope⟩
        have hNTA := hNTA_imp hNT₁
        have hNTB := hNTB_imp hNT₂
        have hANoCup : ¬ HasCup (k - 1) A := hANoCup_imp (k - 1) hNoCup₁
        have hANoCap : ¬ HasCap l A := hANoCap_imp l hNoCap₁
        have hBNoCup : ¬ HasCup k B := hBNoCup_imp k hNoCup₂
        have hBNoCap : ¬ HasCap (l - 1) B := hBNoCap_imp (l - 1) hNoCap₂
        have hA_bounds : ∀ a ∈ A, (-1 / 4 < a.ofLp 0 ∧ a.ofLp 0 < 1 / 4) ∧
            (-1 / 4 < a.ofLp 1 ∧ a.ofLp 1 < 1 / 4) := fun a ha => by
          obtain ⟨hxA, hyA⟩ := hAbox a ha
          rw [sub_zero, abs_lt] at hxA hyA
          constructor <;> constructor <;> linarith
        have hB_bounds : ∀ b ∈ B, (3 / 4 < b.ofLp 0 ∧ b.ofLp 0 < 5 / 4) ∧
            (3 / 4 < b.ofLp 1 ∧ b.ofLp 1 < 5 / 4) := fun b hb => by
          obtain ⟨hxB, hyB⟩ := hBbox b hb
          rw [abs_lt] at hxB hyB
          constructor <;> constructor <;> linarith
        have hAB_x : ∀ a ∈ A, ∀ b ∈ B, a.ofLp 0 < b.ofLp 0 := fun a ha b hb => by
          have := (hA_bounds a ha).1.2
          have := (hB_bounds b hb).1.1
          linarith
        have hAB_slope : ∀ a ∈ A, ∀ b ∈ B, 1 / 3 < planeSlope a b := fun a ha b hb => by
          have hax := (hA_bounds a ha).1
          have hay := (hA_bounds a ha).2
          have hbx := (hB_bounds b hb).1
          have hby := (hB_bounds b hb).2
          have hdx : 0 < b.ofLp 0 - a.ofLp 0 := by linarith
          unfold planeSlope
          rw [lt_div_iff₀ hdx]
          linarith
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB => by
          linarith [hAB_x a haA a haB]
        have hXA_lt : ∀ p ∈ A ∪ B, p.ofLp 0 < 1 / 4 → p ∈ A := fun p hp hlt => by
          rcases Finset.mem_union.mp hp with hpA | hpB
          · exact hpA
          · exfalso; linarith [(hB_bounds p hpB).1.1]
        have hXB_gt : ∀ p ∈ A ∪ B, 3 / 4 < p.ofLp 0 → p ∈ B := fun p hp hgt => by
          rcases Finset.mem_union.mp hp with hpA | hpB
          · exfalso; linarith [(hA_bounds p hpA).1.2]
          · exact hpB
        refine ⟨A ∪ B, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, hcard₁, hcard₂]
          have ha1 : (k - 1) + l - 4 = k + l - 5 := by omega
          have ha2 : (k - 1) - 2 = k - 3 := by omega
          have hb1 : k + (l - 1) - 4 = k + l - 5 := by omega
          have hc1 : k + l - 4 = (k + l - 5) + 1 := by omega
          have hc2 : k - 2 = (k - 3) + 1 := by omega
          rw [ha1, ha2, hb1, hc1, hc2, Nat.choose_succ_succ]
        · intro u hu v hv huv
          rcases Finset.mem_union.mp hu with huA | huB <;>
            rcases Finset.mem_union.mp hv with hvA | hvB
          · exact hXA u huA v hvA huv
          · exfalso; linarith [hAB_x u huA v hvB]
          · exfalso; linarith [hAB_x v hvA u huB]
          · exact hXB u huB v hvB huv
        · have hX_union : XDistinct (A ∪ B) := by
            intro u hu v hv huv
            rcases Finset.mem_union.mp hu with huA | huB <;>
              rcases Finset.mem_union.mp hv with hvA | hvB
            · exact hXA u huA v hvA huv
            · exfalso; linarith [hAB_x u huA v hvB]
            · exfalso; linarith [hAB_x v hvA u huB]
            · exact hXB u huB v hvB huv
          have hord_ncol : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B,
              u.ofLp 0 < v.ofLp 0 → v.ofLp 0 < w.ofLp 0 →
              ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
            intro u hu v hv w hw huv hvw hcol
            have hor : planeOrient u v w = 0 :=
              planeOrient_eq_zero_of_collinear hcol
            have hsl_eq : planeSlope u v = planeSlope v w :=
              (planeOrient_and_planeSlope_between huv hvw).2.2.1.mp hor
            have hne_uv : u ≠ v := fun h => by rw [h] at huv; exact lt_irrefl _ huv
            have hne_vw : v ≠ w := fun h => by rw [h] at hvw; exact lt_irrefl _ hvw
            have hne_uw : u ≠ w := fun h => by rw [h] at huv; linarith
            rcases Finset.mem_union.mp hu with huA | huB
            · rcases Finset.mem_union.mp hv with hvA | hvB
              · rcases Finset.mem_union.mp hw with hwA | hwB
                · exact hNTA u huA v hvA w hwA hne_uv hne_vw hne_uw hcol
                · have hs1 : planeSlope u v < 1 / 10 := (abs_lt.mp (hAslope u huA v hvA hne_uv)).2
                  have hs2 : 1 / 3 < planeSlope v w := hAB_slope v hvA w hwB
                  linarith
              · have hwB : w ∈ B := hXB_gt w hw (by linarith [(hB_bounds v hvB).1.1])
                have hs1 : 1 / 3 < planeSlope u v := hAB_slope u huA v hvB
                have hs2 : planeSlope v w < 1 / 10 := (abs_lt.mp (hBslope v hvB w hwB hne_vw)).2
                linarith
            · have hvB : v ∈ B := hXB_gt v hv (by linarith [(hB_bounds u huB).1.1])
              have hwB : w ∈ B := hXB_gt w hw (by linarith [(hB_bounds v hvB).1.1])
              exact hNTB u huB v hvB w hwB hne_uv hne_vw hne_uw hcol
          intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23 h13 hcol
          have hx12 : p₁.ofLp 0 ≠ p₂.ofLp 0 := fun h => h12 (hX_union p₁ hp₁ p₂ hp₂ h)
          have hx23 : p₂.ofLp 0 ≠ p₃.ofLp 0 := fun h => h23 (hX_union p₂ hp₂ p₃ hp₃ h)
          have hx13 : p₁.ofLp 0 ≠ p₃.ofLp 0 := fun h => h13 (hX_union p₁ hp₁ p₃ hp₃ h)
          have sort3 : ∃ u ∈ A ∪ B, ∃ v ∈ A ∪ B, ∃ w ∈ A ∪ B,
              u.ofLp 0 < v.ofLp 0 ∧ v.ofLp 0 < w.ofLp 0 ∧
              ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = {p₁, p₂, p₃} := by
            rcases lt_or_gt_of_ne hx12 with h_12 | h_21
            · rcases lt_or_gt_of_ne hx23 with h_23 | h_32
              · exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h_12, h_23, rfl⟩
              · rcases lt_or_gt_of_ne hx13 with h_13 | h_31
                · refine ⟨p₁, hp₁, p₃, hp₃, p₂, hp₂, h_13, h_32, ?_⟩
                  ext q; simp; tauto
                · refine ⟨p₃, hp₃, p₁, hp₁, p₂, hp₂, h_31, h_12, ?_⟩
                  ext q; simp; tauto
            · rcases lt_or_gt_of_ne hx13 with h_13 | h_31
              · refine ⟨p₂, hp₂, p₁, hp₁, p₃, hp₃, h_21, h_13, ?_⟩
                ext q; simp; tauto
              · rcases lt_or_gt_of_ne hx23 with h_23 | h_32
                · refine ⟨p₂, hp₂, p₃, hp₃, p₁, hp₁, h_23, h_31, ?_⟩
                  ext q; simp; tauto
                · refine ⟨p₃, hp₃, p₂, hp₂, p₁, hp₁, h_32, h_21, ?_⟩
                  ext q; simp; tauto
          rcases sort3 with ⟨u, hu, v, hv, w, hw, huv, hvw, hset⟩
          rw [← hset] at hcol
          exact hord_ncol u hu v hv w hw huv hvw hcol
        · rintro ⟨f, hfP, hfcup⟩
          by_cases hA_mid : f ⟨k - 2, by omega⟩ ∈ A
          · apply hANoCup
            refine ⟨fun i => f ⟨i.val, by omega⟩, fun i => ?_, ?_, ?_⟩
            · apply hXA_lt _ (hfP ⟨i.val, by omega⟩)
              have hle : (⟨i.val, by omega⟩ : Fin k) ≤ ⟨k - 2, by omega⟩ :=
                Fin.le_def.mpr (by simp; omega)
              have hxle := hfcup.1.monotone hle
              linarith [(hA_bounds _ hA_mid).1.2]
            · intro i j hij
              exact hfcup.1 (Fin.lt_def.mpr hij)
            · intro i j m hij hjm
              exact hfcup.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨m.val, by omega⟩
                (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)
          · have hB_mid : f ⟨k - 2, by omega⟩ ∈ B :=
              (Finset.mem_union.mp (hfP ⟨k - 2, by omega⟩)).resolve_left hA_mid
            have hlt_mid_last : (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ :=
              Fin.lt_def.mpr (by simp; omega)
            have hB_last : f ⟨k - 1, by omega⟩ ∈ B :=
              hXB_gt _ (hfP ⟨k - 1, by omega⟩)
                (lt_trans (hB_bounds _ hB_mid).1.1 (hfcup.1 hlt_mid_last))
            by_cases hA_zero : f ⟨0, by omega⟩ ∈ A
            · have hlt_0_mid : (⟨0, by omega⟩ : Fin k) < ⟨k - 2, by omega⟩ :=
                Fin.lt_def.mpr (by simp; omega)
              have hsl_cup := hfcup.2 ⟨0, by omega⟩ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
                hlt_0_mid hlt_mid_last
              have hne_mid_last : f ⟨k - 2, by omega⟩ ≠ f ⟨k - 1, by omega⟩ := fun h => by
                have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
                linarith [hfcup.1 hlt_mid_last]
              have hs1 : 1 / 3 < planeSlope (f ⟨0, by omega⟩) (f ⟨k - 2, by omega⟩) :=
                hAB_slope _ hA_zero _ hB_mid
              have hs2 : planeSlope (f ⟨k - 2, by omega⟩) (f ⟨k - 1, by omega⟩) < 1 / 10 :=
                (abs_lt.mp (hBslope _ hB_mid _ hB_last hne_mid_last)).2
              linarith
            · have hB_zero : f ⟨0, by omega⟩ ∈ B :=
                (Finset.mem_union.mp (hfP ⟨0, by omega⟩)).resolve_left hA_zero
              apply hBNoCup
              refine ⟨f, fun i => ?_, hfcup⟩
              apply hXB_gt _ (hfP i)
              have hle : (⟨0, by omega⟩ : Fin k) ≤ i := Fin.le_def.mpr (by simp)
              exact lt_of_lt_of_le (hB_bounds _ hB_zero).1.1 (hfcup.1.monotone hle)
        · rintro ⟨f, hfP, hfcap⟩
          by_cases hB_one : f ⟨1, by omega⟩ ∈ B
          · apply hBNoCap
            refine ⟨fun i => f ⟨i.val + 1, by omega⟩, fun i => ?_, ?_, ?_⟩
            · apply hXB_gt _ (hfP ⟨i.val + 1, by omega⟩)
              have hle : (⟨1, by omega⟩ : Fin l) ≤ ⟨i.val + 1, by omega⟩ :=
                Fin.le_def.mpr (by simp)
              exact lt_of_lt_of_le (hB_bounds _ hB_one).1.1 (hfcap.1.monotone hle)
            · intro i j hij
              exact hfcap.1 (Fin.lt_def.mpr (by simp; exact hij))
            · intro i j m hij hjm
              exact hfcap.2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩
                (Fin.lt_def.mpr (by simp; exact hij)) (Fin.lt_def.mpr (by simp; exact hjm))
          · have hA_one : f ⟨1, by omega⟩ ∈ A :=
              (Finset.mem_union.mp (hfP ⟨1, by omega⟩)).resolve_right hB_one
            have hlt_0_1 : (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ :=
              Fin.lt_def.mpr (by simp)
            have hA_zero : f ⟨0, by omega⟩ ∈ A :=
              hXA_lt _ (hfP ⟨0, by omega⟩)
                (lt_trans (hfcap.1 hlt_0_1) (hA_bounds _ hA_one).1.2)
            by_cases hB_last : f ⟨l - 1, by omega⟩ ∈ B
            · have hlt_1_last : (⟨1, by omega⟩ : Fin l) < ⟨l - 1, by omega⟩ :=
                Fin.lt_def.mpr (by simp; omega)
              have hsl_cap := hfcap.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨l - 1, by omega⟩
                hlt_0_1 hlt_1_last
              have hne_0_1 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
                have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
                linarith [hfcap.1 hlt_0_1]
              have hs1 : planeSlope (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) < 1 / 10 :=
                (abs_lt.mp (hAslope _ hA_zero _ hA_one hne_0_1)).2
              have hs2 : 1 / 3 < planeSlope (f ⟨1, by omega⟩) (f ⟨l - 1, by omega⟩) :=
                hAB_slope _ hA_one _ hB_last
              linarith
            · have hA_last : f ⟨l - 1, by omega⟩ ∈ A :=
                (Finset.mem_union.mp (hfP ⟨l - 1, by omega⟩)).resolve_right hB_last
              apply hANoCap
              refine ⟨f, fun i => ?_, hfcap⟩
              apply hXA_lt _ (hfP i)
              have hle : i ≤ ⟨l - 1, by omega⟩ := Fin.le_def.mpr (by simp; omega)
              exact lt_of_le_of_lt (hfcap.1.monotone hle) (hA_bounds _ hA_last).1.2
  exact fun k l hk hl => main (k + l) k l rfl hk hl

/-- Restricting a `k'`-cup in `P` to its first `k ≤ k'` points yields a `k`-cup in `P`.
Use to contradict `¬ HasCup k P` from a cup of size `≥ k`. -/
theorem hasCup_of_le {k k' : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : k ≤ k') (hcup : HasCup k' P) : HasCup k P := by
  rcases hcup with ⟨f, hfP, hfmono, hfslope⟩
  exact ⟨fun i => f ⟨i.val, by omega⟩, fun i => hfP _,
    fun i j hij => hfmono (Fin.lt_def.mpr hij),
    fun i j m hij hjm => hfslope _ _ _ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)⟩

/-- Restricting a `k'`-cap in `P` to its first `k ≤ k'` points yields a `k`-cap in `P`.
Use to contradict `¬ HasCap k P` from a cap of size `≥ k`. -/
theorem hasCap_of_le {k k' : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : k ≤ k') (hcap : HasCap k' P) : HasCap k P := by
  rcases hcap with ⟨f, hfP, hfmono, hfslope⟩
  exact ⟨fun i => f ⟨i.val, by omega⟩, fun i => hfP _,
    fun i j hij => hfmono (Fin.lt_def.mpr hij),
    fun i j m hij hjm => hfslope _ _ _ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)⟩

/-- If an `XDistinct` finite set `Q` in `ℝ²` has strictly increasing (resp. decreasing) slopes on
all `x`-ordered triples, then `Q` contains a `Q.card`-cup (resp. `Q.card`-cap). Use to turn
triplewise slope monotonicity on a finite subset into `HasCup Q.card Q` or `HasCap Q.card Q`. -/
theorem hasCup_and_hasCap_card_of_forall_slope (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hx : XDistinct Q) :
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → planeSlope a b < planeSlope b c) →
      HasCup Q.card Q) ∧
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → planeSlope b c < planeSlope a b) →
      HasCap Q.card Q) := by
  classical
  let xs : Finset ℝ := Q.image (fun p => p.ofLp 0)
  have hxs_card : xs.card = Q.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hx a ha b hb hab)
  let emb : Fin Q.card ↪o ℝ := xs.orderEmbOfFin hxs_card
  have hex : ∀ i : Fin Q.card, ∃ p ∈ Q, p.ofLp 0 = emb i := fun i =>
    Finset.mem_image.mp (xs.orderEmbOfFin_mem hxs_card i)
  let f : Fin Q.card → EuclideanSpace ℝ (Fin 2) := fun i => Classical.choose (hex i)
  have hf_mem : ∀ i, f i ∈ Q := fun i => (Classical.choose_spec (hex i)).1
  have hf_x : ∀ i, (f i).ofLp 0 = emb i := fun i => (Classical.choose_spec (hex i)).2
  have hf_mono : StrictMono (fun i => (f i).ofLp 0) := by
    intro i j hij
    dsimp only
    rw [hf_x, hf_x]
    exact emb.strictMono hij
  constructor
  · intro hcup
    exact ⟨f, hf_mem, hf_mono, fun i j m hij hjm =>
      hcup _ (hf_mem i) _ (hf_mem j) _ (hf_mem m) (hf_mono hij) (hf_mono hjm)⟩
  · intro hcap
    exact ⟨f, hf_mem, hf_mono, fun i j m hij hjm =>
      hcap _ (hf_mem i) _ (hf_mem j) _ (hf_mem m) (hf_mono hij) (hf_mono hjm)⟩

/-- Upper/lower chain decomposition of a finite convex-position set `S` in `ℝ²` (no three collinear,
`∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})`) relative to its leftmost point `p₀` and rightmost point `p₁`:
points on or above line `p₀p₁` have strictly decreasing slopes (forming a cap), and points on or
below line `p₀p₁` have strictly increasing slopes (forming a cup). Use to decompose a convex
`n`-gon into an upper cap and a lower cup. -/
theorem convexPosition_upper_cap_lower_cup {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p₀ p₁ : EuclideanSpace ℝ (Fin 2)}
    (hnt : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : ∀ a ∈ (S : Set (EuclideanSpace ℝ (Fin 2))),
      a ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin 2))) \ {a}))
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S)
    (hmin : ∀ p ∈ S, p₀.ofLp 0 ≤ p.ofLp 0)
    (hmax : ∀ p ∈ S, p.ofLp 0 ≤ p₁.ofLp 0) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a = p₀ ∨ a = p₁ ∨ 0 < planeOrient p₀ p₁ a) →
      (b = p₀ ∨ b = p₁ ∨ 0 < planeOrient p₀ p₁ b) →
      (c = p₀ ∨ c = p₁ ∨ 0 < planeOrient p₀ p₁ c) →
      a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → planeSlope b c < planeSlope a b) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a = p₀ ∨ a = p₁ ∨ planeOrient p₀ p₁ a < 0) →
      (b = p₀ ∨ b = p₁ ∨ planeOrient p₀ p₁ b < 0) →
      (c = p₀ ∨ c = p₁ ∨ planeOrient p₀ p₁ c < 0) →
      a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → planeSlope a b < planeSlope b c) := by
  have hswap_last : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      planeOrient u w v = -planeOrient u v w := fun u v w => by
    unfold planeOrient; ring
  constructor
  · intro a ha b hb c hc _ hb_up _ hab hbc
    have hp0b : p₀.ofLp 0 < b.ofLp 0 := lt_of_le_of_lt (hmin a ha) hab
    have hbp1 : b.ofLp 0 < p₁.ofLp 0 := lt_of_lt_of_le hbc (hmax c hc)
    have hne_bp0 : b ≠ p₀ := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_bp1 : b ≠ p₁ := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_ab : a ≠ b := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_bc : b ≠ c := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_ac : a ≠ c := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hor_b : 0 < planeOrient p₀ p₁ b :=
      (hb_up.resolve_left hne_bp0).resolve_left hne_bp1
    have hor_abc_ne : planeOrient a b c ≠ 0 := fun h0 =>
      hnt a ha b hb c hc hne_ab hne_bc hne_ac (collinear_of_planeOrient_eq_zero h0)
    have hne_sl : planeSlope a b ≠ planeSlope b c :=
      mt (planeOrient_and_planeSlope_between hab hbc).2.2.1.mpr hor_abc_ne
    by_contra hnot
    have hsl : planeSlope a b < planeSlope b c := lt_of_le_of_ne (not_lt.mp hnot) hne_sl
    have hor_abc : 0 < planeOrient a b c :=
      (planeOrient_and_planeSlope_between hab hbc).1.mpr hsl
    have hp0_mem : p₀ ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hp₀, hne_bp0.symm⟩
    have hp1_mem : p₁ ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hp₁, hne_bp1.symm⟩
    have ha_mem : a ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨ha, hne_ab⟩
    have hc_mem : c ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hc, hne_bc.symm⟩
    obtain ⟨r, hr_mem, hrx, hry⟩ :=
      exists_vertical_point_in_convexHull hp0_mem hp1_mem hp0b hbp1
    obtain ⟨q, hq_mem, hqx, hqy⟩ :=
      exists_vertical_point_in_convexHull ha_mem hc_mem hab hbc
    have hr_lt : r.ofLp 1 < b.ofLp 1 := by
      have hpos : 0 < planeOrient p₀ p₁ b / (p₁.ofLp 0 - p₀.ofLp 0) :=
        div_pos hor_b (by linarith)
      linarith
    have hq_gt : b.ofLp 1 < q.ofLp 1 := by
      have hneg : planeOrient a c b / (c.ofLp 0 - a.ofLp 0) < 0 := by
        rw [hswap_last]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    exact hconv b hb (mem_convexHull_of_vertical_sandwich hq_mem hr_mem hqx hrx hr_lt hq_gt)
  · intro a ha b hb c hc _ hb_dn _ hab hbc
    have hp0b : p₀.ofLp 0 < b.ofLp 0 := lt_of_le_of_lt (hmin a ha) hab
    have hbp1 : b.ofLp 0 < p₁.ofLp 0 := lt_of_lt_of_le hbc (hmax c hc)
    have hne_bp0 : b ≠ p₀ := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_bp1 : b ≠ p₁ := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_ab : a ≠ b := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_bc : b ≠ c := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hne_ac : a ≠ c := fun h => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h; linarith
    have hor_b : planeOrient p₀ p₁ b < 0 :=
      (hb_dn.resolve_left hne_bp0).resolve_left hne_bp1
    have hor_abc_ne : planeOrient a b c ≠ 0 := fun h0 =>
      hnt a ha b hb c hc hne_ab hne_bc hne_ac (collinear_of_planeOrient_eq_zero h0)
    have hne_sl : planeSlope a b ≠ planeSlope b c :=
      mt (planeOrient_and_planeSlope_between hab hbc).2.2.1.mpr hor_abc_ne
    by_contra hnot
    have hsl : planeSlope b c < planeSlope a b := lt_of_le_of_ne (not_lt.mp hnot) hne_sl.symm
    have hor_abc : planeOrient a b c < 0 :=
      (planeOrient_and_planeSlope_between hab hbc).2.1.mpr hsl
    have hp0_mem : p₀ ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hp₀, hne_bp0.symm⟩
    have hp1_mem : p₁ ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hp₁, hne_bp1.symm⟩
    have ha_mem : a ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨ha, hne_ab⟩
    have hc_mem : c ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) \ {b} := ⟨hc, hne_bc.symm⟩
    obtain ⟨r, hr_mem, hrx, hry⟩ :=
      exists_vertical_point_in_convexHull hp0_mem hp1_mem hp0b hbp1
    obtain ⟨q, hq_mem, hqx, hqy⟩ :=
      exists_vertical_point_in_convexHull ha_mem hc_mem hab hbc
    have hr_gt : b.ofLp 1 < r.ofLp 1 := by
      have hneg : planeOrient p₀ p₁ b / (p₁.ofLp 0 - p₀.ofLp 0) < 0 :=
        div_neg_of_neg_of_pos hor_b (by linarith)
      linarith
    have hq_lt : q.ofLp 1 < b.ofLp 1 := by
      have hpos : 0 < planeOrient a c b / (c.ofLp 0 - a.ofLp 0) := by
        rw [hswap_last]
        exact div_pos (by linarith) (by linarith)
      linarith
    exact hconv b hb (mem_convexHull_of_vertical_sandwich hr_mem hq_mem hrx hqx hq_lt hr_gt)

end CupsAndCaps

end AquiferMemo
