/-
Statement from Compfiles (Usa1988P4.lean, Apache-2.0, author Karl Mehltretter), restated with
`theorem` and `import Mathlib` so that the Aquifer `check` tool can elaborate it.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12.
-/
import Mathlib

/-!
# USA Mathematical Olympiad 1988, Problem 4

ABC is a triangle with incenter I. Show that the circumcenters
of triangles IAB, IBC, and ICA lie on a circle whose center is
the circumcenter of triangle ABC.
-/

open scoped EuclideanGeometry
open Affine Module

namespace Usa1988P4

variable {V P : Type*} [NormedAddCommGroup V]
variable [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P] [Fact (finrank ℝ V = 2)]

noncomputable abbrev I (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) : P :=
  (⟨![A, B, C], hABC⟩ : Triangle ℝ P).incenter

noncomputable abbrev O (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) : P :=
  (⟨![A, B, C], hABC⟩ : Triangle ℝ P).circumcenter

/-
Proof sketch.
1. Let S be the south pole of A: the second intersection of line AI with the circumcircle
   (`Affine.Simplex.southPole`). By the incenter–excenter (trillium) lemma in Mathlib
   (`Affine.Triangle.dist_southPole_point_eq_dist_southPole_incenter`), S is equidistant from
   B, C and I.
2. In the plane, a point equidistant from the vertices of a triangle is its circumcenter
   (`Affine.Simplex.eq_circumcenter_of_dist_eq`; the affine span of I, B, C is the whole
   plane). So the circumcenter of IBC is S, which lies on the circumcircle of ABC.
3. The same for IAB (south pole of C) and ICA (south pole of B). Take ω = circumsphere of ABC.
-/

/-- In a plane triangle `t`, the circumcenter of the triangle formed by the incenter and two
vertices `j`, `k` is the south pole of the third vertex `i` (the midpoint of the arc `jk`, where
the bisector from `i` meets the circumcircle again). Use it to show that the circumcenter of
`I B C` lies on the circumcircle of `A B C` (USAMO 1988 P4), or to locate arc midpoints. -/
theorem circumcenter_incenter_eq_southPole (t : Triangle ℝ P)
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

theorem usa1988_p4 (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hIAB : AffineIndependent ℝ ![I A B C hABC, A, B])
    (hIBC : AffineIndependent ℝ ![I A B C hABC, B, C])
    (hICA : AffineIndependent ℝ ![I A B C hABC, C, A]) :
    ∃ ω : EuclideanGeometry.Sphere P,
      0 < ω.radius ∧
        ω.center = O A B C hABC ∧
        O (I A B C hABC) A B hIAB ∈ ω ∧
        O (I A B C hABC) B C hIBC ∈ ω ∧
        O (I A B C hABC) C A hICA ∈ ω := by
  let t : Triangle ℝ P := ⟨![A, B, C], hABC⟩
  refine ⟨t.circumsphere, t.circumradius_pos, rfl, ?_, ?_, ?_⟩
  · have e : O (I A B C hABC) _ _ hIAB = t.southPole 2 :=
      circumcenter_incenter_eq_southPole t (i := 2) (j := 0) (k := 1) (by decide) (by decide) hIAB
    rw [e]
    exact t.southPole_mem_circumsphere 2
  · have e : O (I A B C hABC) _ _ hIBC = t.southPole 0 :=
      circumcenter_incenter_eq_southPole t (i := 0) (j := 1) (k := 2) (by decide) (by decide) hIBC
    rw [e]
    exact t.southPole_mem_circumsphere 0
  · have e : O (I A B C hABC) _ _ hICA = t.southPole 1 :=
      circumcenter_incenter_eq_southPole t (i := 1) (j := 2) (k := 0) (by decide) (by decide) hICA
    rw [e]
    exact t.southPole_mem_circumsphere 1

end Usa1988P4
