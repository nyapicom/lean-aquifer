/-
Memo entries on triangles (Aquifer dogfooding, skills/aquifer-prove). Each entry is a proved,
top-level lemma with a docstring saying when one would need it. Apache-2.0.
-/
import Mathlib

/-!
# Memo: triangles, incenter and circumcircle
-/

open Affine Module

namespace AquiferMemo

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

/-- In a plane triangle `t`, the circumcenter of the triangle formed by the incenter and two
vertices `j`, `k` is the south pole of the third vertex `i` (the midpoint of the arc `jk`, where
the bisector from `i` meets the circumcircle again). So the circumcenter of `I B C` lies on the
circumcircle of `A B C`. Use it to show that circumcenters of triangles through the incenter lie
on the circumcircle (USAMO 1988 P4), or to identify an arc midpoint as a circumcenter.
Proof: Mathlib's incenter–excenter (trillium) lemma
`Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter` and uniqueness of the
circumcenter in the plane. First used: dogfood/Usa1988P4.lean (2026-12-01). -/
theorem circumcenter_incenter_eq_southPole [Fact (finrank ℝ V = 2)] (t : Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (h : AffineIndependent ℝ ![t.incenter, t.points j, t.points k]) :
    (⟨_, h⟩ : Triangle ℝ P).circumcenter = t.southPole i := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  symm
  refine Simplex.eq_circumcenter_of_dist_eq _ ?_
    (r := dist (t.southPole i) t.incenter) ?_
  · rw [h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [Fact.out])]
    exact AffineSubspace.mem_top _ _ _
  · intro x
    fin_cases x
    · exact dist_comm _ _
    · simp [dist_comm (t.points j), t.dist_southPole_point_eq_dist_southPole_incenter hij]
    · simp [dist_comm (t.points k), t.dist_southPole_point_eq_dist_southPole_incenter hik]

end AquiferMemo
