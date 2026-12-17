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

/-- Squared distance between two points constructed by `mkPt`. -/
lemma dist_sq_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [mkPt, Real.dist_eq]

/-- Squared Euclidean norm of `mkPt x y`. -/
lemma norm_sq_mkPt (x y : ℝ) :
    ‖mkPt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← dist_zero_right]
  have h0 : (0 : Plane) = mkPt 0 0 := by
    ext i; fin_cases i <;> simp [mkPt]
  rw [h0, dist_sq_mkPt]
  ring

/-- Integer lattice coordinates `(x_i, y_i)` representing `triGrid9 i` as `(x_i / 2, y_i * √3 / 2)`. -/
def triCoords : Fin 9 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩ => (-2, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (-1, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (-1, -1)
  | ⟨7, _⟩ => (3, 1)
  | ⟨8, _⟩ => (0, 2)

/-- Coordinate representation of `triGrid9 i` via `triCoords`. -/
lemma triGrid9_eq_mkPt (i : Fin 9) :
    triGrid9 i = mkPt ((triCoords i).1 / 2 : ℝ) ((triCoords i).2 * Real.sqrt 3 / 2) := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [triGrid9, triCoords, mkPt]

/-- Exact integer `4 * dist²` between `triGrid9 i` and `triGrid9 j`. -/
def triDistSq (i j : Fin 9) : ℤ :=
  ((triCoords i).1 - (triCoords j).1) ^ 2 + 3 * ((triCoords i).2 - (triCoords j).2) ^ 2

/-- Identity `4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = triDistSq i j`. -/
lemma four_mul_dist_sq_triGrid9 (i j : Fin 9) :
    4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = (triDistSq i j : ℝ) := by
  rw [triGrid9_eq_mkPt i, triGrid9_eq_mkPt j, dist_sq_mkPt]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc 4 * (((triCoords i).1 / 2 - (triCoords j).1 / 2) ^ 2 +
        ((triCoords i).2 * Real.sqrt 3 / 2 - (triCoords j).2 * Real.sqrt 3 / 2) ^ 2)
      = ((triCoords i).1 - (triCoords j).1 : ℝ) ^ 2 +
          Real.sqrt 3 ^ 2 * ((triCoords i).2 - (triCoords j).2 : ℝ) ^ 2 := by ring
    _ = (triDistSq i j : ℝ) := by
      rw [h3]
      simp only [triDistSq]
      push_cast
      ring

/-- `triGrid9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma triGrid9Set_card_and_dists :
    triGrid9Set.card = 9 ∧ distinctDistances triGrid9Set ≤ 4 := by
  have hne : ∀ i j : Fin 9, i ≠ j → triDistSq i j ≠ 0 := by decide
  have hvals : ∀ i j : Fin 9, i ≠ j →
      triDistSq i j = 4 ∨ triDistSq i j = 12 ∨ triDistSq i j = 16 ∨ triDistSq i j = 28 := by
    decide
  have hinj : Function.Injective triGrid9 := by
    intro i j hij
    by_contra hne_ij
    have h0 : 4 * dist (triGrid9 i) (triGrid9 j) ^ 2 = 0 := by simp [hij]
    rw [four_mul_dist_sq_triGrid9] at h0
    exact hne i j hne_ij (Int.cast_eq_zero.mp h0)
  constructor
  · rw [triGrid9Set, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · unfold distinctDistances
    have hsub : distanceSet triGrid9Set ⊆ ({1, Real.sqrt 3, 2, Real.sqrt 7} : Finset ℝ) := by
      intro r hr
      simp only [distanceSet, triGrid9Set, Finset.mem_image, Finset.mem_offDiag] at hr
      rcases hr with ⟨⟨x, y⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hxy⟩, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg triGrid9 h)
      have h4 := four_mul_dist_sq_triGrid9 i j
      have hd_nn : 0 ≤ dist (triGrid9 i) (triGrid9 j) := dist_nonneg
      rcases hvals i j hij with h | h | h | h
      · rw [h] at h4
        push_cast at h4
        have : dist (triGrid9 i) (triGrid9 j) = 1 := by nlinarith
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have hsq : dist (triGrid9 i) (triGrid9 j) ^ 2 = 3 := by linarith
        have : dist (triGrid9 i) (triGrid9 j) = Real.sqrt 3 := by
          rw [← hsq, Real.sqrt_sq hd_nn]
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have : dist (triGrid9 i) (triGrid9 j) = 2 := by nlinarith
        simp [this]
      · rw [h] at h4
        push_cast at h4
        have hsq : dist (triGrid9 i) (triGrid9 j) ^ 2 = 7 := by linarith
        have : dist (triGrid9 i) (triGrid9 j) = Real.sqrt 7 := by
          rw [← hsq, Real.sqrt_sq hd_nn]
        simp [this]
    calc (distanceSet triGrid9Set).card
        ≤ ({1, Real.sqrt 3, 2, Real.sqrt 7} : Finset ℝ).card := Finset.card_le_card hsub
      _ ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp

/-- Squared distance formula between vertices of the unit regular nonagon. -/
lemma dist_sq_nona9 (i j : Fin 9) :
    dist (nona9 i) (nona9 j) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9) := by
  rw [nona9, nona9, dist_sq_mkPt]
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (i : ℝ) / 9)
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℝ) / 9)
  have hsub : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9 =
      2 * Real.pi * (i : ℝ) / 9 - 2 * Real.pi * (j : ℝ) / 9 := by ring
  rw [hsub, Real.cos_sub]
  linarith

/-- For distinct indices `i ≠ j` in `Fin 9`, the nonagon chord squared distance matches step
`m ∈ {1, 2, 3, 4}`. -/
lemma dist_sq_nona9_mem (i j : Fin 9) (hij : i ≠ j) :
    ∃ m ∈ ({1, 2, 3, 4} : Finset ℕ),
      dist (nona9 i) (nona9 j) ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * (m : ℝ) / 9) := by
  have hstep : ∀ d : ℕ, 1 ≤ d → d ≤ 8 →
      ∃ m ∈ ({1, 2, 3, 4} : Finset ℕ),
        Real.cos (2 * Real.pi * (d : ℝ) / 9) = Real.cos (2 * Real.pi * (m : ℝ) / 9) := by
    intro d hd1 hd8
    by_cases hd4 : d ≤ 4
    · refine ⟨d, ?_, rfl⟩
      interval_cases d <;> simp
    · refine ⟨9 - d, ?_, ?_⟩
      · have : 5 ≤ d := by omega
        interval_cases d <;> simp
      · have hm : ((9 - d : ℕ) : ℝ) = 9 - (d : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hangle : 2 * Real.pi * (d : ℝ) / 9 =
            2 * Real.pi - 2 * Real.pi * ((9 - d : ℕ) : ℝ) / 9 := by
          rw [hm]; ring
        rw [hangle, Real.cos_two_pi_sub]
  rw [dist_sq_nona9]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hd1 : 1 ≤ (j : ℕ) - (i : ℕ) := by omega
    have hd8 : (j : ℕ) - (i : ℕ) ≤ 8 := by omega
    obtain ⟨m, hm, hcos⟩ := hstep ((j : ℕ) - (i : ℕ)) hd1 hd8
    refine ⟨m, hm, ?_⟩
    have hdiff : ((i : ℝ) - (j : ℝ)) = -(((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]; ring
    have hneg : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 9 =
        -(2 * Real.pi * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) / 9) := by
      rw [hdiff]; ring
    rw [hneg, Real.cos_neg, hcos]
  · exact absurd (Fin.ext heq) hij
  · have hd1 : 1 ≤ (i : ℕ) - (j : ℕ) := by omega
    have hd8 : (i : ℕ) - (j : ℕ) ≤ 8 := by omega
    obtain ⟨m, hm, hcos⟩ := hstep ((i : ℕ) - (j : ℕ)) hd1 hd8
    refine ⟨m, hm, ?_⟩
    have hdiff : ((i : ℝ) - (j : ℝ)) = (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hgt.le]
    rw [hdiff, hcos]

/-- `nona9Set` has 9 distinct points and determines at most 4 distinct distances. -/
lemma nona9Set_card_and_dists :
    nona9Set.card = 9 ∧ distinctDistances nona9Set ≤ 4 := by
  have hcos_lt : ∀ m ∈ ({1, 2, 3, 4} : Finset ℕ),
      Real.cos (2 * Real.pi * (m : ℝ) / 9) < 1 := by
    intro m hm
    have hm_bounds : 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx_pos : 0 < 2 * Real.pi * (m : ℝ) / 9 := by nlinarith
    have hx_lt : 2 * Real.pi * (m : ℝ) / 9 < 2 * Real.pi := by nlinarith
    have hle : Real.cos (2 * Real.pi * (m : ℝ) / 9) ≤ 1 := Real.cos_le_one _
    have hne1 : Real.cos (2 * Real.pi * (m : ℝ) / 9) ≠ 1 := by
      intro hcos
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hx_lt] at hcos
      linarith
    exact lt_of_le_of_ne hle hne1
  have hinj : Function.Injective nona9 := by
    intro i j hij
    by_contra hij_ne
    obtain ⟨m, hm, hsq⟩ := dist_sq_nona9_mem i j hij_ne
    have h0 : dist (nona9 i) (nona9 j) ^ 2 = 0 := by simp [hij]
    rw [hsq] at h0
    linarith [hcos_lt m hm]
  constructor
  · rw [nona9Set, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  · unfold distinctDistances
    let S4 : Finset ℝ := ({1, 2, 3, 4} : Finset ℕ).image
      (fun m : ℕ => Real.sqrt (2 - 2 * Real.cos (2 * Real.pi * (m : ℝ) / 9)))
    have hsub : distanceSet nona9Set ⊆ S4 := by
      intro r hr
      simp only [distanceSet, nona9Set, Finset.mem_image, Finset.mem_offDiag] at hr
      rcases hr with ⟨⟨x, y⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hxy⟩, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg nona9 h)
      obtain ⟨m, hm, hsq⟩ := dist_sq_nona9_mem i j hij
      refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
      rw [← hsq, Real.sqrt_sq dist_nonneg]
    calc (distanceSet nona9Set).card
        ≤ S4.card := Finset.card_le_card hsub
      _ ≤ ({1, 2, 3, 4} : Finset ℕ).card := Finset.card_image_le
      _ = 4 := by decide

/-- No three distinct points on the unit circle satisfy `dist a b + dist b c = dist a c`. -/
lemma not_dist_add_dist_eq_of_norm_eq_one {a b c : Plane}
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

/-- `triGrid9Set` and `nona9Set` are not similar: `triGrid9Set` contains three distinct
metrically collinear points `(-1, 0), (0, 0), (1, 0)`, whereas all points of `nona9Set`
lie on the unit circle. -/
lemma not_dilationEquivSimilar_triGrid9_nona9 :
    ¬ Erdos91.DilationEquivSimilar triGrid9Set nona9Set := by
  rintro ⟨f, hf⟩
  have hmem_tri : ∀ i : Fin 9, triGrid9 i ∈ triGrid9Set := fun i =>
    Finset.mem_image_of_mem triGrid9 (Finset.mem_univ i)
  have hmem_nona : ∀ x ∈ triGrid9Set, f x ∈ nona9Set := by
    intro x hx
    have : f x ∈ (nona9Set : Set Plane) := by
      rw [← hf]
      exact Set.mem_image_of_mem f hx
    exact this
  let a := triGrid9 2
  let b := triGrid9 0
  let c := triGrid9 1
  have hab : a ≠ b := by
    intro h
    have h4 := four_mul_dist_sq_triGrid9 2 0
    have h0 : 4 * dist a b ^ 2 = 0 := by simp [h]
    rw [h4] at h0
    norm_num [triDistSq, triCoords] at h0
  have hbc : b ≠ c := by
    intro h
    have h4 := four_mul_dist_sq_triGrid9 0 1
    have h0 : 4 * dist b c ^ 2 = 0 := by simp [h]
    rw [h4] at h0
    norm_num [triDistSq, triCoords] at h0
  have htri_col : dist a b + dist b c = dist a c := by
    have h1 : dist a b = 1 := by
      have h4 : 4 * dist a b ^ 2 = 4 := by
        simpa [a, b, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 2 0
      nlinarith [dist_nonneg (x := a) (y := b)]
    have h2 : dist b c = 1 := by
      have h4 : 4 * dist b c ^ 2 = 4 := by
        simpa [b, c, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 0 1
      nlinarith [dist_nonneg (x := b) (y := c)]
    have h3 : dist a c = 2 := by
      have h4 : 4 * dist a c ^ 2 = 16 := by
        simpa [a, c, triDistSq, triCoords] using four_mul_dist_sq_triGrid9 2 1
      nlinarith [dist_nonneg (x := a) (y := c)]
    linarith
  have hcol_img : dist (f a) (f b) + dist (f b) (f c) = dist (f a) (f c) := by
    rw [Dilation.dist_eq, Dilation.dist_eq, Dilation.dist_eq, ← mul_add, htri_col]
  have hnorm_nona : ∀ x ∈ nona9Set, ‖x‖ = 1 := by
    intro x hx
    simp only [nona9Set, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨k, rfl⟩
    have hsq : ‖nona9 k‖ ^ 2 = 1 := by
      rw [nona9, norm_sq_mkPt, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (nona9 k)]
  exact not_dist_add_dist_eq_of_norm_eq_one
    (hnorm_nona (f a) (hmem_nona a (hmem_tri 2)))
    (hnorm_nona (f b) (hmem_nona b (hmem_tri 0)))
    (hnorm_nona (f c) (hmem_nona c (hmem_tri 1)))
    (fun h => hab (f.injective h))
    (fun h => hbc (f.injective h))
    hcol_img

/-- Upper bound `minimalDistinctDistances ℝ² 9 ≤ 4`. -/
lemma minimalDistinctDistances_nine_le_four :
    minimalDistinctDistances Plane 9 ≤ 4 := by
  calc minimalDistinctDistances Plane 9
      ≤ distinctDistances triGrid9Set :=
        Nat.sInf_le ⟨triGrid9Set, triGrid9Set_card_and_dists.1, rfl⟩
    _ ≤ 4 := triGrid9Set_card_and_dists.2

-- ### Section 2: Diameter graph dichotomy for 9 points

/-- Explicit triple of pairwise non-adjacent vertices in `C₇` avoiding `a` and `b`. -/
def fin7IndepThree (a b : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if b - a = 1 ∨ b - a = 5 then (a + 2, a + 4, a + 6)
  else if b - a = 3 then (a + 1, a + 4, a + 6)
  else if b - a = 4 then (a + 1, a + 3, a + 6)
  else (a + 1, a + 3, a + 5)

/-- After forbidding at most two vertices `a, b` of `C₇`, there exist three pairwise
non-adjacent vertices in `Fin 7 \ {a, b}`. -/
lemma fin7_exists_indep_three (a b : Fin 7) :
    ∃ x y z : Fin 7,
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ z ≠ a ∧ z ≠ b ∧
      y ≠ x + 1 ∧ x ≠ y + 1 ∧ z ≠ y + 1 ∧ y ≠ z + 1 ∧ z ≠ x + 1 ∧ x ≠ z + 1 := by
  refine ⟨(fin7IndepThree a b).1, (fin7IndepThree a b).2.1, (fin7IndepThree a b).2.2, ?_⟩
  revert a b
  decide

/-- In any 9-point set `A ⊂ ℝ²` with maximum distance at most `D > 0`, either there is a
5-point subset `Q ⊆ A` with all pairwise distances `< D`, or the 9 points form a diameter
9-cycle `C₉` of edge length `D`. -/
lemma diam_exists_indep_five_or_c9 {A : Finset Plane} {D : ℝ}
    (hcard : A.card = 9) (hD : 0 < D)
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    (∃ Q ⊆ A, Q.card = 5 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D) ∨
    (∃ v : Fin 9 → Plane, Function.Injective v ∧ (∀ i, v i ∈ A) ∧
      (∀ i : Fin 9, dist (v i) (v (i + 1)) = D)) := by
  classical
  let G : SimpleGraph Plane :=
    { Adj := fun x y => dist x y = D
      symm := ⟨fun _ _ h => by rwa [dist_comm]⟩
      loopless := ⟨fun x h => by simp only [dist_self] at h; linarith⟩ }
  by_cases hcyc : ∃ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
      Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
  · rcases hcyc with ⟨n, hn3, c, hcinj, hcA, hcadj⟩
    have hn_le : n ≤ 9 := by
      have hsub : (Finset.univ.image c) ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hcA i
      have h1 : (Finset.univ.image c).card = n := by
        rw [Finset.card_image_of_injective Finset.univ hcinj, Finset.card_fin]
      have h2 := Finset.card_le_card hsub
      omega
    have hn_odd : n % 2 = 1 := by
      by_contra hne
      have hev : n % 2 = 0 := by omega
      obtain ⟨k, hnk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      subst hnk
      exact AquiferMemo.diam_no_even_cycle (by omega : 2 ≤ k) hD hcinj
        (fun i j => hle _ (hcA i) _ (hcA j)) hcadj
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hcadj' : ∀ i : Fin (2 * k + 1), dist (c i) (c (i + 1)) = D := by
      intro i
      have hidx : (i + 1 : Fin (2 * k + 1)) =
          ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
      rw [hidx]
      exact hcadj i
    let C : Finset Plane := Finset.univ.image c
    let U : Finset Plane := A \ C
    have hCA : C ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hcA i
    have hCcard : C.card = 2 * k + 1 := by
      rw [Finset.card_image_of_injective Finset.univ hcinj, Finset.card_fin]
    have hUcard : U.card = 9 - (2 * k + 1) := by
      have hsum : U.card + C.card = A.card := Finset.card_sdiff_add_card_eq_card hCA
      omega
    have hU_not_c : ∀ u ∈ U, ∀ i : Fin (2 * k + 1), u ≠ c i := by
      intro u hu i huc
      have huC : u ∈ C := by
        rw [huc]
        exact Finset.mem_image_of_mem c (Finset.mem_univ i)
      exact (Finset.mem_sdiff.mp hu).2 huC
    have hU_indep : ∀ u ∈ U, ∀ w ∈ U, dist u w < D := by
      intro u hu w hw
      refine lt_of_le_of_ne (hle u (Finset.sdiff_subset hu) w (Finset.sdiff_subset hw)) ?_
      intro heq
      exact AquiferMemo.diam_odd_cycle_outside_indep hk1 hD
        (hU_not_c u hu) (hU_not_c w hw) hcadj' heq
        (fun i => hle u (Finset.sdiff_subset hu) (c i) (hcA i))
        (fun i => hle w (Finset.sdiff_subset hw) (c i) (hcA i))
    have hU_unique : ∀ u ∈ U, ∀ i j : Fin (2 * k + 1),
        dist u (c i) = D → dist u (c j) = D → i = j := by
      intro u hu i j hi hj
      exact AquiferMemo.diam_odd_cycle_outside_unique hk1 hD hcinj
        (hU_not_c u hu) (fun a b => hle _ (hcA a) _ (hcA b))
        (fun a => hle u (Finset.sdiff_subset hu) (c a) (hcA a)) hcadj' hi hj
    have hC_nochord : ∀ i j : Fin (2 * k + 1),
        i ≠ j → j ≠ i + 1 → i ≠ j + 1 → dist (c i) (c j) < D := by
      intro i j hij h1 h2
      refine lt_of_le_of_ne (hle _ (hcA i) _ (hcA j)) ?_
      exact AquiferMemo.diam_odd_cycle_no_chord hk1 hD hcinj
        (fun a b => hle _ (hcA a) _ (hcA b)) hcadj' hij h1 h2
    let B : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter (fun i => ∃ u ∈ U, dist u (c i) = D)
    have hBcard : B.card ≤ U.card := by
      let f : Fin (2 * k + 1) → Plane := fun i =>
        if h : ∃ u ∈ U, dist u (c i) = D then Classical.choose h else c ⟨0, by omega⟩
      have hf_spec : ∀ i ∈ B, f i ∈ U ∧ dist (f i) (c i) = D := by
        intro i hi
        have h : ∃ u ∈ U, dist u (c i) = D := (Finset.mem_filter.mp hi).2
        simpa [f, h] using Classical.choose_spec h
      have hsub : B.image f ⊆ U := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        exact (hf_spec i hi).1
      have hinj : Set.InjOn f B := by
        intro i hi j hj hfeq
        have h1 := hf_spec i hi
        have h2 := hf_spec j hj
        rw [← hfeq] at h2
        exact hU_unique (f i) h1.1 i j h1.2 h2.2
      calc B.card = (B.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ U.card := Finset.card_le_card hsub
    have hnotB : ∀ i : Fin (2 * k + 1), i ∉ B → ∀ u ∈ U, dist u (c i) < D := by
      intro i hi u hu
      refine lt_of_le_of_ne (hle u (Finset.sdiff_subset hu) (c i) (hcA i)) ?_
      intro heq
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u, hu, heq⟩⟩)
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · -- `n = 3`: `U.card = 6 ≥ 5`
      obtain ⟨Q, hQU, hQcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ U.card)
      left
      exact ⟨Q, hQU.trans Finset.sdiff_subset, hQcard,
        fun x hx y hy => hU_indep x (hQU hx) y (hQU hy)⟩
    · -- `n = 5`: `U.card = 4`, so some `i : Fin 5` has `i ∉ B`; take `insert (c i) U`
      have hex : ∃ i : Fin 5, i ∉ B := by
        by_contra h
        have hBuniv : B = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true]
          by_contra hi
          exact h ⟨i, hi⟩
        have h5 : B.card = 5 := by rw [hBuniv]; simp
        omega
      obtain ⟨i, hi⟩ := hex
      left
      refine ⟨insert (c i) U, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact hcA i
        · exact Finset.sdiff_subset hxU
      · rw [Finset.card_insert_of_notMem (fun h => hU_not_c (c i) h i rfl)]
        omega
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxU <;>
          rcases Finset.mem_insert.mp hy with rfl | hyU
        · simpa [dist_self] using hD
        · rw [dist_comm]; exact hnotB i hi y hyU
        · exact hnotB i hi x hxU
        · exact hU_indep x hxU y hyU
    · -- `n = 7`: `U.card = 2`, so `B.card ≤ 2`; pick 3 non-adjacent vertices in `Fin 7 \ B`
      have hB2 : ∃ a b : Fin 7, ∀ i ∈ B, i = a ∨ i = b := by
        rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ B.card = 2) with h0 | h1 | h2
        · refine ⟨0, 0, fun i hi => ?_⟩
          rw [Finset.card_eq_zero.mp h0] at hi
          exact False.elim (Finset.notMem_empty i hi)
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          refine ⟨a, a, fun i hi => ?_⟩
          rw [ha, Finset.mem_singleton] at hi
          exact Or.inl hi
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
          refine ⟨a, b, fun i hi => ?_⟩
          rw [hab, Finset.mem_insert, Finset.mem_singleton] at hi
          exact hi
      obtain ⟨a, b, hBab⟩ := hB2
      obtain ⟨x, y, z, hxy, hyz, hxz, hxa, hxb, hya, hyb, hza, hzb,
        hxy1, hxy2, hyz1, hyz2, hxz1, hxz2⟩ := fin7_exists_indep_three a b
      have hxB : x ∉ B := fun h => (hBab x h).elim hxa hxb
      have hyB : y ∉ B := fun h => (hBab y h).elim hya hyb
      have hzB : z ∉ B := fun h => (hBab z h).elim hza hzb
      left
      refine ⟨insert (c x) (insert (c y) (insert (c z) U)), ?_, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert] at hp
        rcases hp with rfl | rfl | rfl | hpU
        · exact hcA x
        · exact hcA y
        · exact hcA z
        · exact Finset.sdiff_subset hpU
      · have hzU : c z ∉ U := fun h => hU_not_c (c z) h z rfl
        have hyU : c y ∉ insert (c z) U := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hyz (hcinj h), fun h => hU_not_c (c y) h y rfl⟩
        have hxU : c x ∉ insert (c y) (insert (c z) U) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hxy (hcinj h), fun h => hxz (hcinj h),
            fun h => hU_not_c (c x) h x rfl⟩
        rw [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hyU,
          Finset.card_insert_of_notMem hzU]
        omega
      · intro p hp q hq
        simp only [Finset.mem_insert] at hp hq
        rcases hp with rfl | rfl | rfl | hpU <;>
          rcases hq with rfl | rfl | rfl | hqU
        · simpa [dist_self] using hD
        · exact hC_nochord x y hxy hxy1 hxy2
        · exact hC_nochord x z hxz hxz1 hxz2
        · rw [dist_comm]; exact hnotB x hxB q hqU
        · exact hC_nochord y x hxy.symm hxy2 hxy1
        · simpa [dist_self] using hD
        · exact hC_nochord y z hyz hyz1 hyz2
        · rw [dist_comm]; exact hnotB y hyB q hqU
        · exact hC_nochord z x hxz.symm hxz2 hxz1
        · exact hC_nochord z y hyz.symm hyz2 hyz1
        · simpa [dist_self] using hD
        · rw [dist_comm]; exact hnotB z hzB q hqU
        · exact hnotB x hxB p hpU
        · exact hnotB y hyB p hpU
        · exact hnotB z hzB p hpU
        · exact hU_indep p hpU q hqU
    · -- `n = 9`: diameter 9-cycle
      right
      exact ⟨c, hcinj, hcA, hcadj'⟩
  · -- No cycle of length ≥ 3 in `A`: apply `forest_exists_indep_half`
    have hno : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
        Function.Injective c → (∀ i, c i ∈ A) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False := by
      intro n hn c h1 h2 h3
      exact hcyc ⟨n, hn, c, h1, h2, h3⟩
    obtain ⟨I, hIA, hIcard, hIindep⟩ := AquiferMemo.forest_exists_indep_half G A hno
    obtain ⟨Q, hQI, hQcard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ I.card)
    left
    refine ⟨Q, hQI.trans hIA, hQcard, ?_⟩
    intro x hx y hy
    exact lt_of_le_of_ne (hle x (hIA (hQI hx)) y (hIA (hQI hy)))
      (hIindep x (hQI hx) y (hQI hy))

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
