/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean (Apache-2.0):
`Erdos91.erdos_91.variants.nine : ¬ UniqueMinimizer 9` — for `n = 9`, there exist at least
two non-similar 9-point subsets of `ℝ²` achieving `minimalDistinctDistances ℝ² 9 = 4`.

次: Work 節 1〜4 を順に `lean-worker`（節 1 は定型 `flash`/Sonnet、節 2〜4 は難所 `inherit`）で証明し、
全 `sorry` を解消後に Finish（メモ移動・`verify`・記録・Palomar 投稿判断）へ進む。

Proof plan (ours; no paper read):
1. Two non-similar 9-point configurations with ≤ 4 distinct distances (Section 1):
   - `triGrid9`: 9 points of the triangular lattice (`triGrid8` + `(0, √3)`), pairwise
     `4 * dist² ∈ {4, 12, 16, 28}` (checked by `decide`), containing three collinear points
     `(-1, 0), (0, 0), (1, 0)` satisfying `dist a b + dist b c = dist a c`.
   - `nona9`: 9 vertices of the unit regular nonagon `(cos (2πk/9), sin (2πk/9))`, pairwise
     `dist² = 2 - 2 cos(2πm/9)` (`m ∈ {1, 2, 3, 4}`), all on the unit circle `‖x‖ = 1`.
   - No three distinct points on the unit circle satisfy `dist a b + dist b c = dist a c`,
     and `DilationEquiv` preserves this metric collinearity, so
     `¬ DilationEquivSimilar triGrid9Set nona9Set` and `minimalDistinctDistances ℝ² 9 ≤ 4`.
2. Diameter graph dichotomy for 9 points (Section 2):
   Using `AquiferMemo` (`diam_no_even_cycle`, `diam_odd_cycle_outside_indep`,
   `diam_odd_cycle_no_chord`, `diam_odd_cycle_outside_unique`, `forest_exists_indep_half`),
   for any 9-point set `A ⊂ ℝ²` of diameter `D > 0`, either `A` has a 5-point diameter
   independent set `Q ⊆ A` (forest: `⌈9/2⌉ = 5`; `C₃`: 6 outside; `C₅`: 4 outside + 1 on `C₅`;
   `C₇`: 2 outside + 3 independent on remaining 5 vertices of `C₇`), or all 9 points form
   a diameter 9-cycle `C₉`.
3. Ruling out a 5-point independent set `Q` (Section 3):
   - Any 5 points in `ℝ²` with squared distances in `{1, s}` (`s > 1`) satisfy `s² - 3s + 1 = 0`
     and form a regular pentagon (`C₅` of side 1, diagonals `φ²`), proved via
     `AquiferMemo.cayleyMengerPoly_eq_zero` on `K₄` + `decide` over all `2¹⁰ = 1024` 2-colorings
     of `K₅` + `AquiferMemo.eq_of_dist_sq_eq_three` for `s = 3`.
   - Transporting `Q` by `AquiferMemo.exists_dilationEquiv_of_dist_mul` to the unit-circle
     regular pentagon `qₖ = (cos(2πk/5), sin(2πk/5))` (squared side `a = 3 - φ`, squared
     diagonal `b = 2 + φ`), any extra point `x` with `dₖ = ‖x - qₖ‖² ∈ {a, b, T}` (`T > b`)
     satisfies the linear invariants `d_{k+2} + d_{k+3} + φ * dₖ = (2 + φ)(‖x‖² + 1)`.
     An exact `ℤ[φ]` `decide` filter over all `3⁵ = 243` tuples eliminates all but constant
     tuples (`x = 0`, giving `dₖ = 1 < a`) and two cyclic orbits (`(0,0,1,2,1)` with `T = 5`,
     and `(0,1,2,2,1)` with `T = 4 + 2φ`), both of which contradict `∑ dₖ = 5(‖x‖² + 1)`
     along their symmetry axis. Thus no 6th point can be added.
4. Ruling out a diameter 9-cycle `C₉` (Section 4):
   - Reindexing `w k = v (2 * k)` (and reflecting if needed), `AquiferMemo.diam_orient_neg`
     places every `w j` (`j ∉ {k, k+1, k+5}`) outside the sector `∠ wₖ w_{k+5} w_{k+1}` inside
     the disk of radius `D` around `w_{k+5}`.
   - Elementary disk-and-sector lemma (`planeOrient_chord_pos_of_disk`) gives
     `0 < planeOrient (w k) (w (k + 1)) (w j)` for all `j ≠ k, k + 1` (strict convexity).
   - Triangulating from `w 0` (`angle_add_of_planeOrient_pos` + `angle_add_angle_add_angle_eq_pi`)
     gives interior angle sum `∑ k, angle (w (k - 1)) (w k) (w (k + 1)) = 7π`, so some
     consecutive pair satisfies `α_{k+1} + α_{k+2} > 3π/2`.
   - By `AquiferMemo.diam_odd_cycle_no_chord`, the 4 consecutive vertices `(w k, w (k+1), w (k+2), w (k+3))`
     use only `{d₁, d₂}`. Both angles exceed `π/2`, forcing an isosceles trapezoid with three
     sides `d₁`, diagonals `d₂`, and equal angles `θ > 3π/4 > 2π/3`, yielding
     `dist (w k) (w (k+3)) = d₁(1 - 2 cos θ) > 2 d₁ > d₂ > d₁`, contradiction.
-/
import FormalConjectures.ErdosProblems.«91»
import AquiferMemo.Plane
import AquiferMemo.SimpleGraph

/-!
# Erdős Problem 91 (`n = 9`): non-uniqueness of optimal 9-point configurations

Proves `¬ Erdos91.UniqueMinimizer 9`: `minimalDistinctDistances ℝ² 9 = 4`, and the 9-point
triangular-lattice patch and the regular nonagon are two non-similar 9-point sets attaining 4
distinct distances.
-/

open AquiferMemo

namespace Erdos91Nine

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `ℝ²` from Cartesian coordinates. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

-- ### Section 1: Two non-similar 9-point configurations with ≤ 4 distinct distances

/-- Nine points of the triangular lattice (regular hexagon + center + two adjacent vertices). -/
noncomputable def triGrid9 : Fin 9 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (-1) 0
  | ⟨3, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨4, _⟩ => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | ⟨5, _⟩ => mkPt (1 / 2) (-Real.sqrt 3 / 2)
  | ⟨6, _⟩ => mkPt (-1 / 2) (-Real.sqrt 3 / 2)
  | ⟨7, _⟩ => mkPt (3 / 2) (Real.sqrt 3 / 2)
  | ⟨8, _⟩ => mkPt 0 (Real.sqrt 3)

/-- The 9-point triangular-lattice patch as a `Finset`. -/
noncomputable def triGrid9Set : Finset Plane :=
  Finset.univ.image triGrid9

/-- The `k`-th vertex of the unit regular nonagon in `ℝ²`. -/
noncomputable def nona9 (k : Fin 9) : Plane :=
  mkPt (Real.cos (2 * Real.pi * (k : ℝ) / 9)) (Real.sin (2 * Real.pi * (k : ℝ) / 9))

/-- The 9 vertices of the unit regular nonagon as a `Finset`. -/
noncomputable def nona9Set : Finset Plane :=
  Finset.univ.image nona9

/-- `triGrid9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma triGrid9Set_card_and_dists :
    triGrid9Set.card = 9 ∧ distinctDistances triGrid9Set ≤ 4 := by
  sorry

/-- `nona9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma nona9Set_card_and_dists :
    nona9Set.card = 9 ∧ distinctDistances nona9Set ≤ 4 := by
  sorry

/-- `triGrid9Set` and `nona9Set` are not similar: `triGrid9Set` contains three distinct
metrically collinear points `(-1, 0), (0, 0), (1, 0)`, whereas all points of `nona9Set`
lie on the unit circle. -/
lemma not_dilationEquivSimilar_triGrid9_nona9 :
    ¬ Erdos91.DilationEquivSimilar triGrid9Set nona9Set := by
  sorry

/-- Upper bound `minimalDistinctDistances ℝ² 9 ≤ 4`. -/
lemma minimalDistinctDistances_nine_le_four :
    minimalDistinctDistances Plane 9 ≤ 4 := by
  calc minimalDistinctDistances Plane 9
      ≤ distinctDistances triGrid9Set :=
        Nat.sInf_le ⟨triGrid9Set, triGrid9Set_card_and_dists.1, rfl⟩
    _ ≤ 4 := triGrid9Set_card_and_dists.2

-- ### Section 2: Diameter graph dichotomy for 9 points

/-- In any 9-point set `A ⊂ ℝ²` with maximum distance at most `D > 0`, either there is a
5-point subset `Q ⊆ A` with all pairwise distances `< D`, or the 9 points form a diameter
9-cycle `C₉` of edge length `D`. -/
lemma diam_exists_indep_five_or_c9 {A : Finset Plane} {D : ℝ}
    (hcard : A.card = 9) (hD : 0 < D)
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    (∃ Q ⊆ A, Q.card = 5 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D) ∨
    (∃ v : Fin 9 → Plane, Function.Injective v ∧ (∀ i, v i ∈ A) ∧
      (∀ i : Fin 9, dist (v i) (v (i + 1)) = D)) := by
  sorry

-- ### Section 3: Five-point 2-distance rigidity and non-extendability of the regular pentagon

/-- Adjacency predicate for the 5-cycle `C₅` on `Fin 5`. -/
def isC5Edge (i j : Fin 5) : Prop :=
  j = i + 1 ∨ i = j + 1

instance : DecidableRel isC5Edge := fun i j => by
  unfold isC5Edge; infer_instance

/-- The `k`-th vertex of the unit-circle regular pentagon in `ℝ²`. -/
noncomputable def pentPt (k : Fin 5) : Plane :=
  mkPt (Real.cos (2 * Real.pi * (k : ℝ) / 5)) (Real.sin (2 * Real.pi * (k : ℝ) / 5))

/-- Any 5 points in `ℝ²` with pairwise squared distances in `{1, s}` (`s > 1`) satisfy
`s² - 3s + 1 = 0` and can be reordered so that edges of `C₅` have squared distance `1` and
non-edges have squared distance `s`. -/
lemma five_pts_two_dists_pentagon {p : Fin 5 → Plane} {s : ℝ}
    (hs : 1 < s)
    (hdist : ∀ i j : Fin 5, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    s ^ 2 - 3 * s + 1 = 0 ∧
      ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
        (isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = 1) ∧
        (¬ isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = s) := by
  sorry

/-- No point in `ℝ²` has squared distances to all five vertices of the unit-circle regular
pentagon lying in `{3 - φ, 2 + φ, T}` for any `T > 2 + φ` (where `φ = (1 + √5) / 2`). -/
lemma no_ext_of_unit_pentagon {T : ℝ}
    (hT : 2 + (1 + Real.sqrt 5) / 2 < T) (x : Plane) :
    ¬ (∀ k : Fin 5,
        dist x (pentPt k) ^ 2 = 3 - (1 + Real.sqrt 5) / 2 ∨
        dist x (pentPt k) ^ 2 = 2 + (1 + Real.sqrt 5) / 2 ∨
        dist x (pentPt k) ^ 2 = T) := by
  sorry

/-- A planar point set of size `≥ 6` with pairwise distances in `{d₁, d₂, D}` (`0 < d₁ < d₂ < D`)
cannot contain a 5-point subset `Q` with all pairwise distances `< D`. -/
lemma no_six_pts_with_indep_five {A Q : Finset Plane} {d₁ d₂ D : ℝ}
    (hQA : Q ⊆ A) (hQcard : Q.card = 5) (hAcard : 6 ≤ A.card)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂D : d₂ < D)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d₁ ∨ dist x y = d₂ ∨ dist x y = D)
    (hQindep : ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D) : False := by
  sorry

-- ### Section 4: Ruling out a diameter 9-cycle with ≤ 3 distances

/-- Disk-and-sector orientation lemma: if `A, B` lie on the circle of radius `D` around `O`
with `0 < planeOrient O A B`, and `P` lies in the closed disk of radius `D` around `O`
outside the sector `∠ AOB` (`planeOrient O A P < 0 ∨ 0 < planeOrient O B P`), then `P`
lies strictly on the `O`-side of the chord `AB` (`0 < planeOrient A B P`). -/
lemma planeOrient_chord_pos_of_disk {O A B P : Plane} {D : ℝ}
    (hOA : dist O A = D) (hOB : dist O B = D) (hOP : dist O P ≤ D)
    (hOAB : 0 < planeOrient O A B)
    (hout : planeOrient O A P < 0 ∨ 0 < planeOrient O B P) :
    0 < planeOrient A B P := by
  sorry

/-- Angle additivity from positive planar orientations: if `O, A, B`, `O, B, C`, and `O, A, C`
are all positively oriented, then `angle A O B + angle B O C = angle A O C`. -/
lemma angle_add_of_planeOrient_pos {O A B C : Plane}
    (hAB : 0 < planeOrient O A B) (hBC : 0 < planeOrient O B C)
    (hAC : 0 < planeOrient O A C) :
    EuclideanGeometry.angle A O B + EuclideanGeometry.angle B O C =
      EuclideanGeometry.angle A O C := by
  sorry

/-- Interior angle sum of a strictly convex 9-gon in `ℝ²` equals `7π`. -/
lemma convex_nona_angle_sum {w : Fin 9 → Plane}
    (hconv : ∀ k j : Fin 9, j ≠ k → j ≠ k + 1 → 0 < planeOrient (w k) (w (k + 1)) (w j)) :
    (∑ k : Fin 9, EuclideanGeometry.angle (w (k - 1)) (w k) (w (k + 1))) = 7 * Real.pi := by
  sorry

/-- Four points `(a, b, c, d)` in `ℝ²` with `a, d` strictly on the same side of line `bc` and
all pairwise distances in `{d₁, d₂}` (`0 < d₁ < d₂`) cannot satisfy
`angle a b c + angle b c d > 3π / 2`. -/
lemma no_two_dist_quad_large_adj_angles {a b c d : Plane} {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hside_a : 0 < planeOrient b c a) (hside_d : 0 < planeOrient b c d)
    (hpair : ∀ x ∈ ({a, b, c, d} : Finset Plane), ∀ y ∈ ({a, b, c, d} : Finset Plane),
      x ≠ y → dist x y = d₁ ∨ dist x y = d₂)
    (hang : 3 * Real.pi / 2 < EuclideanGeometry.angle a b c + EuclideanGeometry.angle b c d) :
    False := by
  sorry

/-- A diameter 9-cycle in `ℝ²` cannot have all pairwise distances in `{d₁, d₂, D}`
(`0 < d₁ < d₂ < D`). -/
lemma no_three_dist_c9 {v : Fin 9 → Plane} {d₁ d₂ D : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂D : d₂ < D)
    (hinj : Function.Injective v)
    (hdist : ∀ i j : Fin 9, i ≠ j →
      dist (v i) (v j) = d₁ ∨ dist (v i) (v j) = d₂ ∨ dist (v i) (v j) = D)
    (hcycle : ∀ i : Fin 9, dist (v i) (v (i + 1)) = D) : False := by
  sorry

-- ### Section 5: Main theorem

/-- Every 9-point set in `ℝ²` determines at least 4 distinct distances. -/
theorem four_le_distinctDistances_of_card_nine {A : Finset Plane} (hcard : A.card = 9) :
    4 ≤ distinctDistances A := by
  by_contra hlt
  have hle : distinctDistances A ≤ 3 := by omega
  let S : Finset ℝ := distanceSet A
  have hScard : S.card ≤ 3 := hle
  have hSpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    simp only [S, distanceSet, Finset.mem_image, Finset.mem_offDiag] at hr
    rcases hr with ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩
    exact dist_pos.mpr hxy
  have hSne : S.Nonempty := by
    have h2 : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    exact ⟨dist x y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  let D : ℝ := S.max' hSne
  have hDmem : D ∈ S := Finset.max'_mem S hSne
  have hDpos : 0 < D := hSpos D hDmem
  have hleD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [hDpos.le]
    · exact Finset.le_max' S (dist x y)
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  let T : Finset ℝ := S.erase D
  have hTcard : T.card ≤ 2 := by
    have h1 : T.card = S.card - 1 := Finset.card_erase_of_mem hDmem
    omega
  have hTlt : ∀ r ∈ T, 0 < r ∧ r < D := by
    intro r hr
    have hne : r ≠ D := (Finset.mem_erase.mp hr).1
    have hmem : r ∈ S := (Finset.mem_erase.mp hr).2
    exact ⟨hSpos r hmem, lt_of_le_of_ne (Finset.le_max' S r hmem) hne⟩
  have hvals : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < D ∧
      ∀ r ∈ S, r = d₁ ∨ r = d₂ ∨ r = D := by
    rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with h0 | h1 | h2
    · refine ⟨D / 3, 2 * D / 3, by linarith, by linarith, by linarith, fun r hr => ?_⟩
      by_cases hrD : r = D
      · exact Or.inr (Or.inr hrD)
      · exfalso
        have : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty r this
    · obtain ⟨d₁, hT1⟩ := Finset.card_eq_one.mp h1
      have hd₁T : d₁ ∈ T := by rw [hT1]; exact Finset.mem_singleton_self d₁
      obtain ⟨hd₁pos, hd₁lt⟩ := hTlt d₁ hd₁T
      refine ⟨d₁, (d₁ + D) / 2, hd₁pos, by linarith, by linarith, fun r hr => ?_⟩
      by_cases hrD : r = D
      · exact Or.inr (Or.inr hrD)
      · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
        rw [hT1, Finset.mem_singleton] at hrT
        exact Or.inl hrT
    · obtain ⟨a, b, hab, hT2⟩ := Finset.card_eq_two.mp h2
      have haT : a ∈ T := by rw [hT2]; simp
      have hbT : b ∈ T := by rw [hT2]; simp
      obtain ⟨hapos, halt⟩ := hTlt a haT
      obtain ⟨hbpos, hblt⟩ := hTlt b hbT
      rcases lt_or_gt_of_ne hab with hlt' | hgt'
      · refine ⟨a, b, hapos, hlt', hblt, fun r hr => ?_⟩
        by_cases hrD : r = D
        · exact Or.inr (Or.inr hrD)
        · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
          rw [hT2, Finset.mem_insert, Finset.mem_singleton] at hrT
          rcases hrT with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · refine ⟨b, a, hbpos, hgt', halt, fun r hr => ?_⟩
        by_cases hrD : r = D
        · exact Or.inr (Or.inr hrD)
        · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrD, hr⟩
          rw [hT2, Finset.mem_insert, Finset.mem_singleton] at hrT
          rcases hrT with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
  obtain ⟨d₁, d₂, hd₁, hd₁₂, hd₂D, hSvals⟩ := hvals
  have hdistA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d₁ ∨ dist x y = d₂ ∨ dist x y = D := by
    intro x hx y hy hxy
    exact hSvals (dist x y)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  rcases diam_exists_indep_five_or_c9 hcard hDpos hleD with
    ⟨Q, hQA, hQcard, hQindep⟩ | ⟨v, hvinj, hvA, hvcyc⟩
  · exact no_six_pts_with_indep_five hQA hQcard (by omega) hd₁ hd₁₂ hd₂D hdistA hQindep
  · exact no_three_dist_c9 hd₁ hd₁₂ hd₂D hvinj
      (fun i j hij => hdistA (v i) (hvA i) (v j) (hvA j) (hvinj.ne hij)) hvcyc

/-- Lower bound `4 ≤ minimalDistinctDistances ℝ² 9`. -/
lemma minimalDistinctDistances_nine_ge_four :
    4 ≤ minimalDistinctDistances Plane 9 := by
  apply le_csInf
  · exact ⟨distinctDistances triGrid9Set, triGrid9Set, triGrid9Set_card_and_dists.1, rfl⟩
  · rintro m ⟨pts, hcard, rfl⟩
    exact four_le_distinctDistances_of_card_nine hcard

/-- Exact minimum number of distinct distances for 9 points in `ℝ²`:
`minimalDistinctDistances ℝ² 9 = 4`. -/
lemma minimalDistinctDistances_nine_eq_four :
    minimalDistinctDistances Plane 9 = 4 :=
  le_antisymm minimalDistinctDistances_nine_le_four minimalDistinctDistances_nine_ge_four

/-- There exist two non-similar optimal 9-point configurations in `ℝ²`
(`¬ Erdos91.UniqueMinimizer 9`, matching `Erdos91.erdos_91.variants.nine`). -/
theorem erdos_91_nine : ¬ Erdos91.UniqueMinimizer 9 := by
  intro huniq
  have hmin : minimalDistinctDistances Plane 9 = 4 := minimalDistinctDistances_nine_eq_four
  have hopt1 : Erdos91.IsOptimal triGrid9Set 9 := by
    refine ⟨triGrid9Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm triGrid9Set_card_and_dists.2
      (four_le_distinctDistances_of_card_nine triGrid9Set_card_and_dists.1)
  have hopt2 : Erdos91.IsOptimal nona9Set 9 := by
    refine ⟨nona9Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm nona9Set_card_and_dists.2
      (four_le_distinctDistances_of_card_nine nona9Set_card_and_dists.1)
  exact not_dilationEquivSimilar_triGrid9_nona9 (huniq triGrid9Set nona9Set hopt1 hopt2)

example : (¬ Erdos91.UniqueMinimizer 9) =
    (let _ := @Erdos91.erdos_91.variants.nine; ¬ Erdos91.UniqueMinimizer 9) := rfl

end Erdos91Nine
