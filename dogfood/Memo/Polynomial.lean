/-
Memo entries on polynomials and multivariate polynomial avoidance (Aquifer dogfooding, 2026-12).
-/
import Mathlib.Algebra.MvPolynomial.Funext

/-! Memo entries on univariate and multivariate polynomials over integral domains. -/

namespace AquiferMemo

/-- A finite family `fs` of multivariate polynomials over an infinite integral domain `K`, each
non-vanishing at some point, admits a single evaluation point `w : σ → K` where every polynomial in
`fs` is non-zero. Use in generic projection or algebraic avoidance arguments via
`MvPolynomial.funext`. -/
theorem exists_eval_ne_zero_of_finset {K σ : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (fs : Finset (MvPolynomial σ K))
    (h : ∀ f ∈ fs, ∃ w : σ → K, MvPolynomial.eval w f ≠ 0) :
    ∃ w : σ → K, ∀ f ∈ fs, MvPolynomial.eval w f ≠ 0 := by
  let P : MvPolynomial σ K := ∏ f ∈ fs, f
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro f hf hf0
    obtain ⟨w, hw⟩ := h f hf
    rw [hf0, map_zero] at hw
    exact hw rfl
  have hex : ∃ w : σ → K, MvPolynomial.eval w P ≠ 0 :=
    Classical.not_forall.mp fun hall => hP_ne <| MvPolynomial.funext fun w => by
      rw [hall w, map_zero]
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, fun f hf => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  exact hw f hf

end AquiferMemo
