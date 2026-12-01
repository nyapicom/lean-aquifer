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

end AquiferMemo
