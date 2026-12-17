/-
次: Work を節 1 → 2 → 3 → 4 → 5 → 6 の順に進める（`lean-worker` に節ごとに委譲、
節 1・4 は定型、節 2・3・5・6 は難所）。全 `sorry` を潰したら Finish でメモ化と `verify`。

Statement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean (Apache-2.0):
`Erdos91.erdos_91.variants.eight : ¬ UniqueMinimizer 8` — for `n = 8`, there exist at least
two non-similar 8-point subsets of `ℝ²` achieving `minimalDistinctDistances ℝ² 8 = 4`.

Proof plan (ours; no paper read):
1. Two non-similar 8-point configurations with ≤ 4 distinct distances:
   - `triGrid8`: 8 points of the triangular lattice (regular hexagon + center + 1 neighbor),
     pairwise squared distances in `{1, 3, 4, 7}`, containing a unit equilateral triangle.
   - `oct8`: 8 vertices of the unit regular octagon `(±1,0), (0,±1), (±√2/2, ±√2/2)`,
     pairwise squared distances in `{2-√2, 2, 2+√2, 4}`, containing no equilateral triangle.
   Similarity preserves equilateral triangles, so `¬ DilationEquivSimilar triGrid8Set oct8Set`.
2. Diameter graph independent set of size 4: for any 8-point set `A ⊂ ℝ²` and `D > 0` with all
   pairwise distances `≤ D`, disjoint edges of length `D` cross strictly in their interiors
   (`diam_edges_cross`, via `AquiferMemo.exists_plane_frame`). Hence the diameter graph `G_D`
   has no even cycle (`diam_no_even_cycle`), and outside any odd cycle `G_D` is edgeless
   (`diam_odd_cycle_outside_indep`). A forest has an independent set of size `≥ ⌈|S|/2⌉`, and
   a minimal odd cycle (`C₃`, `C₅`, or `C₇`) leaves an independent set of size `≥ 4`
   (`diam_exists_indep_four`).
3. Canonical 4-point seeds: assuming `distinctDistances A ≤ 3`, rescale so all pairwise squared
   distances lie in `{1, s, t}` with `1 < s < t`. The size-4 independent set `Q ⊆ A` uses only
   `{1, s}`. Classifying 2-colored `K₄` via `AquiferMemo.cayleyMengerPoly_eq_zero` and
   transporting `Q` by `AquiferMemo.exists_dilationEquiv_of_dist_mul` puts `A` into one of six
   exact coordinate seeds: `seedSquare` (`s = 2`), `seedRhombus` (`s = 3`), `seedTriCenter`
   (`s = 3`), `seedPent4` (`s = φ²`), `seedKite` (`s = 2+√3`), `seedCompP3` (`s = 2+√3`).
4. Exact ring arithmetic (`ℤ`, `ℤ[√3]`, `ℤ[φ]`), scaling homogeneity of `cayleyMengerPoly`,
   and the planar affine squared-distance identity.
5. Ruling out 8 points for `seedSquare`, `seedRhombus`, `seedTriCenter`: the affine identity
   plus `cayleyMengerPoly_eq_zero` over `ℤ` (checked on all `3⁴ = 81` distance tuples by
   `decide`) leaves ≤ 4 candidates per `t` for Square (1 incompatible pair), 6 for Rhombus
   (3 incompatible pairs with `d² > 4`), and only 3 for TriCenter; trilateration
   (`AquiferMemo.eq_of_dist_sq_eq_three`) caps `|A \ Q| ≤ 3`, contradicting `|A| = 8`.
6. Ruling out 8 points for `seedPent4`, `seedKite`, `seedCompP3`:
   - `seedPent4`: 72 of 81 tuples die over `ℤ[φ]`, forcing all `p ∈ A \ Q` onto the bisector
     `x = 1/2`; 4 collinear points force `s = 4 ≠ φ²` (`four_collinear_sq_ratio`).
   - `seedKite`, `seedCompP3`: 77 of 81 tuples die over `ℤ[√3]`, leaving 4 candidates with
     `t = 4 + 2√3` and 1 incompatible pair (`d² > t`), capping `|A \ Q| ≤ 3`.
-/
import FormalConjectures.ErdosProblems.«91»
import AquiferMemo.Plane

/-!
# Erdős Problem 91 (`n = 8`): non-uniqueness of optimal 8-point configurations

Proves `¬ Erdos91.UniqueMinimizer 8`: `minimalDistinctDistances ℝ² 8 = 4`, and the 8-point
triangular-lattice patch and the regular octagon are two non-similar 8-point sets attaining 4
distinct distances.
-/

open AquiferMemo

namespace Erdos91Eight

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `ℝ²` from Cartesian coordinates. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- Twice the signed area (2×2 determinant) of three points in `ℝ²`. -/
def planeOrient (a b c : Plane) : ℝ :=
  (b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
    (b.ofLp 1 - a.ofLp 1) * (c.ofLp 0 - a.ofLp 0)

/-- Predicate that all distinct pairs in `A` have squared distance in `{1, s, t}`. -/
def HasThreeSqDists (A : Finset Plane) (s t : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    dist x y ^ 2 = 1 ∨ dist x y ^ 2 = s ∨ dist x y ^ 2 = t

-- ### Section 1: Two non-similar 8-point configurations with ≤ 4 distinct distances

/-- Eight points of the triangular lattice (regular hexagon + center + one adjacent triangle). -/
noncomputable def triGrid8 : Fin 8 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (-1) 0
  | ⟨3, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨4, _⟩ => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | ⟨5, _⟩ => mkPt (1 / 2) (-Real.sqrt 3 / 2)
  | ⟨6, _⟩ => mkPt (-1 / 2) (-Real.sqrt 3 / 2)
  | ⟨7, _⟩ => mkPt (3 / 2) (Real.sqrt 3 / 2)

/-- The 8-point triangular-lattice patch as a `Finset`. -/
noncomputable def triGrid8Set : Finset Plane :=
  Finset.univ.image triGrid8

/-- Eight vertices of the unit regular octagon in `ℝ²`. -/
noncomputable def oct8 : Fin 8 → Plane
  | ⟨0, _⟩ => mkPt 1 0
  | ⟨1, _⟩ => mkPt (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
  | ⟨2, _⟩ => mkPt 0 1
  | ⟨3, _⟩ => mkPt (-Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
  | ⟨4, _⟩ => mkPt (-1) 0
  | ⟨5, _⟩ => mkPt (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2)
  | ⟨6, _⟩ => mkPt 0 (-1)
  | ⟨7, _⟩ => mkPt (Real.sqrt 2 / 2) (-Real.sqrt 2 / 2)

/-- The unit regular octagon as a `Finset`. -/
noncomputable def oct8Set : Finset Plane :=
  Finset.univ.image oct8

/-- Squared Euclidean distance between two `mkPt` points in `ℝ²`. -/
private lemma dist_mkPt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [mkPt, Real.dist_eq]

/-- Integer lattice coordinates `(a, b)` representing `mkPt (a / 2) (b * √3 / 2)` for `triGrid8`. -/
private def triCoords : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩ => (-2, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (-1, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (-1, -1)
  | ⟨7, _⟩ => (3, 1)

/-- `triGrid8` equals its integer lattice representation. -/
private lemma triGrid8_eq (i : Fin 8) :
    triGrid8 i = mkPt (((triCoords i).1 : ℝ) / 2) (((triCoords i).2 : ℝ) * Real.sqrt 3 / 2) := by
  fin_cases i <;> simp [triGrid8, triCoords]

/-- Four times the squared distance between `triGrid8 i` and `triGrid8 j`, as an integer. -/
private def triDistSqInt (i j : Fin 8) : ℤ :=
  ((triCoords i).1 - (triCoords j).1) ^ 2 + 3 * ((triCoords i).2 - (triCoords j).2) ^ 2

/-- Squared distance formula for `triGrid8`. -/
private lemma triGrid8_dist_sq (i j : Fin 8) :
    dist (triGrid8 i) (triGrid8 j) ^ 2 = (triDistSqInt i j : ℝ) / 4 := by
  rw [triGrid8_eq i, triGrid8_eq j, dist_mkPt_sq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [triDistSqInt]
  push_cast
  linear_combination ((((triCoords i).2 : ℝ) - ((triCoords j).2 : ℝ)) ^ 2 / 4) * h3

/-- All distinct pairs in `triGrid8` have `4 * dist² ∈ {4, 12, 16, 28}`. -/
private lemma triDistSqInt_mem :
    ∀ i j : Fin 8, i ≠ j →
      triDistSqInt i j = 4 ∨ triDistSqInt i j = 12 ∨
        triDistSqInt i j = 16 ∨ triDistSqInt i j = 28 := by
  decide

/-- `triGrid8` is injective. -/
private lemma triGrid8_injective : Function.Injective triGrid8 := by
  intro i j hij
  by_contra hne
  have hpos : (0 : ℝ) < dist (triGrid8 i) (triGrid8 j) ^ 2 := by
    rw [triGrid8_dist_sq]
    rcases triDistSqInt_mem i j hne with h | h | h | h <;> rw [h] <;> norm_num
  rw [hij, dist_self] at hpos
  norm_num at hpos

/-- `triGrid8Set` has cardinality 8 and at most 4 distinct distances (`{1, √3, 2, √7}`). -/
lemma triGrid8Set_card_and_dists :
    triGrid8Set.card = 8 ∧ distinctDistances triGrid8Set ≤ 4 := by
  refine ⟨?_, ?_⟩
  · rw [triGrid8Set, Finset.card_image_of_injective _ triGrid8_injective, Finset.card_fin]
  · let S : Finset ℝ := {Real.sqrt 1, Real.sqrt 3, Real.sqrt 4, Real.sqrt 7}
    have hsub : distanceSet triGrid8Set ⊆ S := by
      intro d hd
      rw [distanceSet, Finset.mem_image] at hd
      rcases hd with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_offDiag] at hxy
      rcases hxy with ⟨hx, hy, hne⟩
      rw [triGrid8Set, Finset.mem_image] at hx hy
      rcases hx with ⟨i, _, rfl⟩
      rcases hy with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hsq : dist (triGrid8 i) (triGrid8 j) ^ 2 = 1 ∨
          dist (triGrid8 i) (triGrid8 j) ^ 2 = 3 ∨
          dist (triGrid8 i) (triGrid8 j) ^ 2 = 4 ∨
          dist (triGrid8 i) (triGrid8 j) ^ 2 = 7 := by
        rw [triGrid8_dist_sq]
        rcases triDistSqInt_mem i j hij with h | h | h | h <;> rw [h] <;> norm_num
      have hrt : dist (triGrid8 i) (triGrid8 j) = Real.sqrt (dist (triGrid8 i) (triGrid8 j) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
      rw [hrt]
      rcases hsq with h | h | h | h <;> simp [S, h]
    have hcard : S.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    exact le_trans (Finset.card_le_card hsub) hcard

/-- Exact `ℤ[√2]`-like coordinates `((x₁, x₂), (y₁, y₂))` representing
`(x₁ + x₂ * √2 / 2, y₁ + y₂ * √2 / 2)` for `oct8`. -/
private def octCoords : Fin 8 → (ℤ × ℤ) × (ℤ × ℤ)
  | ⟨0, _⟩ => ((1, 0), (0, 0))
  | ⟨1, _⟩ => ((0, 1), (0, 1))
  | ⟨2, _⟩ => ((0, 0), (1, 0))
  | ⟨3, _⟩ => ((0, -1), (0, 1))
  | ⟨4, _⟩ => ((-1, 0), (0, 0))
  | ⟨5, _⟩ => ((0, -1), (0, -1))
  | ⟨6, _⟩ => ((0, 0), (-1, 0))
  | ⟨7, _⟩ => ((0, 1), (0, -1))

/-- `oct8` equals its `octCoords` representation. -/
private lemma oct8_eq (i : Fin 8) :
    oct8 i = mkPt ((octCoords i).1.1 + (octCoords i).1.2 * (Real.sqrt 2 / 2))
      ((octCoords i).2.1 + (octCoords i).2.2 * (Real.sqrt 2 / 2)) := by
  fin_cases i <;> simp [oct8, octCoords, neg_div]

/-- Twice the squared distance between `oct8 i` and `oct8 j` as `(a, b)` meaning `a + b√2`. -/
private def octDistSqZ2 (i j : Fin 8) : ℤ × ℤ :=
  let dx1 := (octCoords i).1.1 - (octCoords j).1.1
  let dx2 := (octCoords i).1.2 - (octCoords j).1.2
  let dy1 := (octCoords i).2.1 - (octCoords j).2.1
  let dy2 := (octCoords i).2.2 - (octCoords j).2.2
  (2 * (dx1 ^ 2 + dy1 ^ 2) + dx2 ^ 2 + dy2 ^ 2, 2 * (dx1 * dx2 + dy1 * dy2))

/-- Squared distance formula for `oct8`. -/
private lemma oct8_dist_sq (i j : Fin 8) :
    dist (oct8 i) (oct8 j) ^ 2 = ((octDistSqZ2 i j).1 + (octDistSqZ2 i j).2 * Real.sqrt 2) / 2 := by
  rw [oct8_eq i, oct8_eq j, dist_mkPt_sq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [octDistSqZ2]
  push_cast
  linear_combination ((((octCoords i).1.2 : ℝ) - ((octCoords j).1.2 : ℝ)) ^ 2 +
    (((octCoords i).2.2 : ℝ) - ((octCoords j).2.2 : ℝ)) ^ 2) / 4 * h2

/-- All distinct pairs in `oct8` have `2 * dist²` equal to `(4,-2), (4,0), (4,2),` or `(8,0)`. -/
private lemma octDistSqZ2_mem :
    ∀ i j : Fin 8, i ≠ j →
      octDistSqZ2 i j = (4, -2) ∨ octDistSqZ2 i j = (4, 0) ∨
        octDistSqZ2 i j = (4, 2) ∨ octDistSqZ2 i j = (8, 0) := by
  decide

/-- Bounds `0 < √2 < 2` used to separate the four octagon distance values. -/
private lemma sqrt_two_bounds : 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `oct8` is injective. -/
private lemma oct8_injective : Function.Injective oct8 := by
  intro i j hij
  by_contra hne
  obtain ⟨hs0, hs2⟩ := sqrt_two_bounds
  have hpos : (0 : ℝ) < dist (oct8 i) (oct8 j) ^ 2 := by
    rw [oct8_dist_sq]
    rcases octDistSqZ2_mem i j hne with h | h | h | h <;> rw [h] <;> norm_num <;> nlinarith
  rw [hij, dist_self] at hpos
  norm_num at hpos

/-- `oct8Set` has cardinality 8 and at most 4 distinct distances (`{√(2-√2), √2, √(2+√2), 2}`). -/
lemma oct8Set_card_and_dists :
    oct8Set.card = 8 ∧ distinctDistances oct8Set ≤ 4 := by
  refine ⟨?_, ?_⟩
  · rw [oct8Set, Finset.card_image_of_injective _ oct8_injective, Finset.card_fin]
  · let S : Finset ℝ :=
      {Real.sqrt (2 - Real.sqrt 2), Real.sqrt 2, Real.sqrt (2 + Real.sqrt 2), Real.sqrt 4}
    have hsub : distanceSet oct8Set ⊆ S := by
      intro d hd
      rw [distanceSet, Finset.mem_image] at hd
      rcases hd with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [Finset.mem_offDiag] at hxy
      rcases hxy with ⟨hx, hy, hne⟩
      rw [oct8Set, Finset.mem_image] at hx hy
      rcases hx with ⟨i, _, rfl⟩
      rcases hy with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hsq : dist (oct8 i) (oct8 j) ^ 2 = 2 - Real.sqrt 2 ∨
          dist (oct8 i) (oct8 j) ^ 2 = 2 ∨
          dist (oct8 i) (oct8 j) ^ 2 = 2 + Real.sqrt 2 ∨
          dist (oct8 i) (oct8 j) ^ 2 = 4 := by
        rw [oct8_dist_sq]
        rcases octDistSqZ2_mem i j hij with h | h | h | h <;> rw [h]
        · left; push_cast; ring
        · right; left; push_cast; ring
        · right; right; left; push_cast; ring
        · right; right; right; push_cast; ring
      have hrt : dist (oct8 i) (oct8 j) = Real.sqrt (dist (oct8 i) (oct8 j) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
      rw [hrt]
      rcases hsq with h | h | h | h <;> simp [S, h]
    have hcard : S.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    exact le_trans (Finset.card_le_card hsub) hcard

/-- No three distinct vertices of `oct8` have equal `octDistSqZ2` values. -/
private lemma octDistSqZ2_no_equilateral :
    ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k →
      ¬ (octDistSqZ2 i j = octDistSqZ2 j k ∧ octDistSqZ2 i j = octDistSqZ2 i k) := by
  decide

/-- Equality of squared distances for two distinct pairs of `oct8` vertices forces equality of
their `octDistSqZ2` pairs. -/
private lemma octDistSqZ2_eq_of_dist_sq_eq {i₁ j₁ i₂ j₂ : Fin 8} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (heq : dist (oct8 i₁) (oct8 j₁) ^ 2 = dist (oct8 i₂) (oct8 j₂) ^ 2) :
    octDistSqZ2 i₁ j₁ = octDistSqZ2 i₂ j₂ := by
  rw [oct8_dist_sq, oct8_dist_sq] at heq
  obtain ⟨hs0, hs2⟩ := sqrt_two_bounds
  rcases octDistSqZ2_mem i₁ j₁ h₁ with a | a | a | a <;>
    rcases octDistSqZ2_mem i₂ j₂ h₂ with b | b | b | b <;>
    rw [a, b] at heq ⊢ <;>
    first | rfl | (exfalso; push_cast at heq; linarith)

/-- `triGrid8Set` and `oct8Set` are not similar: `triGrid8Set` contains an equilateral triangle
while `oct8Set` does not. -/
lemma not_dilationEquivSimilar_triGrid8_oct8 :
    ¬ Erdos91.DilationEquivSimilar triGrid8Set oct8Set := by
  rintro ⟨f, hf⟩
  have hmem (k : Fin 8) : ∃ i : Fin 8, f (triGrid8 k) = oct8 i := by
    have hk : f (triGrid8 k) ∈ (oct8Set : Set Plane) := by
      rw [← hf]
      exact Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    simpa [oct8Set, eq_comm] using hk
  obtain ⟨i₀, hi₀⟩ := hmem 0
  obtain ⟨i₁, hi₁⟩ := hmem 1
  obtain ⟨i₃, hi₃⟩ := hmem 3
  have hinj : Function.Injective (fun k => f (triGrid8 k)) := f.injective.comp triGrid8_injective
  have h01 : i₀ ≠ i₁ := fun h => by
    have : (0 : Fin 8) = 1 := hinj (by dsimp only; rw [hi₀, hi₁, h])
    cases this
  have h13 : i₁ ≠ i₃ := fun h => by
    have : (1 : Fin 8) = 3 := hinj (by dsimp only; rw [hi₁, hi₃, h])
    cases this
  have h03 : i₀ ≠ i₃ := fun h => by
    have : (0 : Fin 8) = 3 := hinj (by dsimp only; rw [hi₀, hi₃, h])
    cases this
  have ht01 : dist (triGrid8 0) (triGrid8 1) = 1 := by
    have h4 : triDistSqInt 0 1 = 4 := by decide
    have h : dist (triGrid8 0) (triGrid8 1) ^ 2 = 1 := by
      rw [triGrid8_dist_sq, h4]; norm_num
    nlinarith [dist_nonneg (x := triGrid8 0) (y := triGrid8 1)]
  have ht13 : dist (triGrid8 1) (triGrid8 3) = 1 := by
    have h4 : triDistSqInt 1 3 = 4 := by decide
    have h : dist (triGrid8 1) (triGrid8 3) ^ 2 = 1 := by
      rw [triGrid8_dist_sq, h4]; norm_num
    nlinarith [dist_nonneg (x := triGrid8 1) (y := triGrid8 3)]
  have ht03 : dist (triGrid8 0) (triGrid8 3) = 1 := by
    have h4 : triDistSqInt 0 3 = 4 := by decide
    have h : dist (triGrid8 0) (triGrid8 3) ^ 2 = 1 := by
      rw [triGrid8_dist_sq, h4]; norm_num
    nlinarith [dist_nonneg (x := triGrid8 0) (y := triGrid8 3)]
  have hd01 : dist (oct8 i₀) (oct8 i₁) = ↑(Dilation.ratio f) := by
    rw [← hi₀, ← hi₁, Dilation.dist_eq, ht01, mul_one]
  have hd13 : dist (oct8 i₁) (oct8 i₃) = ↑(Dilation.ratio f) := by
    rw [← hi₁, ← hi₃, Dilation.dist_eq, ht13, mul_one]
  have hd03 : dist (oct8 i₀) (oct8 i₃) = ↑(Dilation.ratio f) := by
    rw [← hi₀, ← hi₃, Dilation.dist_eq, ht03, mul_one]
  have hz0113 : octDistSqZ2 i₀ i₁ = octDistSqZ2 i₁ i₃ :=
    octDistSqZ2_eq_of_dist_sq_eq h01 h13 (by rw [hd01, hd13])
  have hz0103 : octDistSqZ2 i₀ i₁ = octDistSqZ2 i₀ i₃ :=
    octDistSqZ2_eq_of_dist_sq_eq h01 h03 (by rw [hd01, hd03])
  exact octDistSqZ2_no_equilateral i₀ i₁ i₃ h01 h13 h03 ⟨hz0113, hz0103⟩

/-- Upper bound `minimalDistinctDistances ℝ² 8 ≤ 4`. -/
lemma minimalDistinctDistances_eight_le_four :
    minimalDistinctDistances Plane 8 ≤ 4 := by
  have hmem : distinctDistances triGrid8Set ∈
      {m | ∃ points : Finset Plane, points.card = 8 ∧ distinctDistances points = m} :=
    ⟨triGrid8Set, triGrid8Set_card_and_dists.1, rfl⟩
  exact le_trans (Nat.sInf_le hmem) triGrid8Set_card_and_dists.2

-- ### Section 2: Diameter graph geometry and independent set of size 4

/-- Cauchy–Binet identity for `planeOrient`: the product of two determinants sharing `(a, b)`
equals the Gram determinant of `(b - a, c - a)` and `(b - a, d - a)`. -/
private lemma planeOrient_mul_eq_inner (a b c d : Plane) :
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

/-- For two vertex-disjoint diameter segments `(a, b)` and `(c, d)` of length `D > 0`
with all cross distances `≤ D`, `c` and `d` lie on strictly opposite sides of the line `ab`. -/
private lemma diam_orient_neg {a b c d : Plane} {D : ℝ} (hD : 0 < D)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    planeOrient a b c * planeOrient a b d < 0 := by
  obtain ⟨X, Y, hXa, hYa, hXb, hYb, _, hinner, _, _⟩ :=
    AquiferMemo.exists_plane_frame a b c hab
  have hdist_sq : ∀ p q : Plane, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub Plane p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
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

/-- Two vertex-disjoint diameter segments in `ℝ²` intersect strictly in their interiors. -/
lemma diam_edges_cross {a b c d : Plane} {D : ℝ} (hD : 0 < D)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d := by
  have hs := diam_orient_neg hD hab hac had hbc hbd hcd hdab hdcd hdac hdad hdbc hdbd
  have ho := diam_orient_neg hD hcd hac.symm hbc.symm had.symm hbd.symm hab hdcd hdab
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

/-- A diameter graph in `ℝ²` has no simple cycle of even length `≥ 4`. -/
lemma diam_no_even_cycle {k : ℕ} (hk : 2 ≤ k) {v : Fin (2 * k) → Plane} {D : ℝ} (hD : 0 < D)
    (hinj : Function.Injective v)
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
    exact diam_orient_neg hD h01
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      (hne _ _ (by dsimp; omega)) (hne _ _ (by dsimp; omega))
      (hne _ _ (by dsimp; omega))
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
  obtain ⟨X, Y, hX0, hY0, hX1, hY1, _, hinner, _, _⟩ :=
    AquiferMemo.exists_plane_frame v0 v1 v2 h01
  have hdist_sq : ∀ p q : Plane, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by
    intro p q
    rw [dist_eq_norm_vsub Plane p q, ← real_inner_self_eq_norm_sq, hinner p q p q]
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

/-- In a diameter graph in `ℝ²`, no diameter edge is vertex-disjoint from an odd cycle. -/
lemma diam_odd_cycle_outside_indep {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1) → Plane}
    {p q : Plane} {D : ℝ} (hD : 0 < D)
    (hinj : Function.Injective v) (hpq : p ≠ q)
    (hp : ∀ i, p ≠ v i) (hq : ∀ i, q ≠ v i)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    (hdpq : dist p q = D)
    (hle_v : ∀ i j, dist (v i) (v j) ≤ D)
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
    have hne : v (idx m) ≠ v (idx m + 1) := by
      intro h; rw [h, dist_self] at hdist; linarith
    exact diam_orient_neg hD hpq (hp _) (hp _) (hq _) (hq _) hne hdpq hdist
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

/-- In a finite acyclic simple graph on a nonempty `Finset S`, there exists a vertex `v ∈ S`
having at most one neighbor in `S`. -/
private lemma forest_exists_deg_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hS : S.Nonempty)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ v ∈ S, ∀ u₁ ∈ S, ∀ u₂ ∈ S, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ p : Fin m → V, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      (∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := hS
    refine ⟨fun _ => x₀, ?_, fun _ => hx₀, fun i hi => by omega⟩
    intro a b _; fin_cases a; fin_cases b; rfl
  have hPle : ∀ m, P m → m ≤ S.card := by
    rintro m ⟨p, hinj, hmem, _⟩
    have hsub : Finset.univ.image p ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hmem i
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  let T : Finset ℕ := (Finset.range (S.card + 1)).filter P
  have h1T : 1 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.Nonempty.card_pos hS), hP1⟩
  have hTne : T.Nonempty := ⟨1, h1T⟩
  set m := T.max' hTne
  have hmT : m ∈ T := Finset.max'_mem T hTne
  have hm1 : 1 ≤ m := Finset.le_max' T 1 h1T
  have hPm : P m := (Finset.mem_filter.mp hmT).2
  have hnotPm1 : ¬ P (m + 1) := by
    intro hPm1
    have hle : m + 1 ≤ S.card := hPle (m + 1) hPm1
    have hmem : m + 1 ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hPm1⟩
    have := Finset.le_max' T (m + 1) hmem
    omega
  obtain ⟨p, hinj, hmem, hadj⟩ := hPm
  refine ⟨p ⟨m - 1, by omega⟩, hmem _, ?_⟩
  have huniq : ∀ u ∈ S, G.Adj (p ⟨m - 1, by omega⟩) u →
      ∃ (hm2 : 2 ≤ m), u = p ⟨m - 2, by omega⟩ := by
    intro u hu hvu
    by_cases hrange : ∃ j : Fin m, p j = u
    · obtain ⟨j, rfl⟩ := hrange
      have hj_ne_last : j.1 ≠ m - 1 := by
        intro hjeq
        have hjfin : j = ⟨m - 1, by omega⟩ := Fin.ext hjeq
        rw [hjfin] at hvu
        exact G.loopless.irrefl _ hvu
      by_cases hj_penult : j.1 + 1 = m - 1
      · refine ⟨by omega, ?_⟩
        congr 1; ext; dsimp; omega
      · exfalso
        set n := m - j.1
        have hn3 : 3 ≤ n := by omega
        let c : Fin n → V := fun t => p ⟨j.1 + t.1, by omega⟩
        refine hacyc n hn3 c ?_ (fun t => hmem _) ?_
        · intro a b hab
          have := congrArg Fin.val (hinj hab)
          ext; dsimp at this; omega
        · intro t
          by_cases ht : t.1 + 1 < n
          · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt ht
            have h := hadj (j.1 + t.1) (by omega)
            have h1 : (⟨j.1 + t.1 + 1, by omega⟩ : Fin m) =
                ⟨j.1 + (t.1 + 1) % n, by omega⟩ := by
              ext; dsimp; omega
            rw [h1] at h
            exact h
          · have htlast : t.1 + 1 = n := by omega
            have hmod : (t.1 + 1) % n = 0 := by rw [htlast, Nat.mod_self]
            have h1 : (⟨j.1 + t.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext; dsimp; omega
            have h2 : (⟨j.1 + (t.1 + 1) % n, by omega⟩ : Fin m) = j := by
              ext; dsimp; omega
            dsimp only [c]
            rw [h1, h2]
            exact hvu
    · exfalso
      push Not at hrange
      let p' : Fin (m + 1) → V := fun i =>
        if hi : i.1 < m then p ⟨i.1, hi⟩ else u
      refine hnotPm1 ⟨p', ?_, ?_, ?_⟩
      · intro a b hab
        dsimp only [p'] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hinj hab)
          ext; exact this
        · exact absurd hab (hrange _)
        · exact absurd hab.symm (hrange _)
        · ext; omega
      · intro i
        dsimp only [p']
        split_ifs with hi
        · exact hmem _
        · exact hu
      · intro i hi
        dsimp only [p']
        by_cases hi1 : i + 1 < m
        · have hi0 : i < m := by omega
          simp only [hi0, hi1, ↓reduceDIte]
          exact hadj i hi1
        · have hi0 : i < m := by omega
          have hi_eq : i = m - 1 := by omega
          have hnot : ¬ (i + 1 < m) := hi1
          simp only [hi0, hnot, ↓reduceDIte]
          have hfin : (⟨i, hi0⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
          rw [hfin]
          exact hvu
  intro u₁ hu₁ u₂ hu₂ h₁ h₂
  obtain ⟨_, rfl⟩ := huniq u₁ hu₁ h₁
  obtain ⟨_, rfl⟩ := huniq u₂ hu₂ h₂
  rfl

/-- An acyclic simple graph on a finite set `S` has an independent set `I ⊆ S` with
`S.card ≤ 2 * I.card`. -/
lemma forest_exists_indep_half {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ S : Finset V, S.card = N →
      (∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
        Function.Injective c → (∀ i, c i ∈ S) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) →
      ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y from
    hmain S.card S rfl hacyc
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro S hcard hacycS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, Finset.empty_subset _, by simp, fun _ h => by simp at h⟩
    · obtain ⟨v, hvS, hvdeg⟩ := forest_exists_deg_le_one G S hSne hacycS
      by_cases hnbr : ∃ u ∈ S, G.Adj v u
      · obtain ⟨u, huS, hvu⟩ := hnbr
        have huv : u ≠ v := (G.ne_of_adj hvu).symm
        let S' := (S.erase v).erase u
        have hS'sub : S' ⊆ S :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hu_in : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, huS⟩
        have hS'card : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase v).card := Finset.card_erase_add_one hu_in
          have h2 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
          omega
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => by
          have h1 := hI'sub h
          simp only [S', Finset.mem_erase] at h1
          exact h1.2.1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · intro hadj
            have hyS' := hI'sub hy
            simp only [S', Finset.mem_erase] at hyS'
            exact hyS'.1 (hvdeg y hyS'.2.2 u huS hadj hvu)
          · intro hadj
            have hxS' := hI'sub hx
            simp only [S', Finset.mem_erase] at hxS'
            exact hxS'.1 (hvdeg x hxS'.2.2 u huS (G.symm.symm _ _ hadj) hvu)
          · exact hI'ind x hx y hy
      · push Not at hnbr
        let S' := S.erase v
        have hS'sub : S' ⊆ S := Finset.erase_subset _ _
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hvS
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => (Finset.mem_erase.mp (hI'sub h)).1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · exact hnbr y (hS'sub (hI'sub hy))
          · intro hadj; exact hnbr x (hS'sub (hI'sub hx)) (G.symm.symm _ _ hadj)
          · exact hI'ind x hx y hy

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

/-- An odd cycle in a diameter graph has no chords. -/
private lemma diam_odd_cycle_no_chord {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1) → Plane}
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
    let w : Fin (2 * m) → Plane := fun t => v (a + ⟨t.1, by omega⟩)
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

/-- A point outside an odd cycle in a diameter graph has at most one neighbor on the cycle. -/
private lemma diam_odd_cycle_outside_unique {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1) → Plane}
    {u : Plane} {D : ℝ} (hD : 0 < D) (hinj : Function.Injective v)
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
    let w : Fin (2 * m) → Plane := fun t =>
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

/-- Any 8-point set in `ℝ²` with all pairwise distances `≤ D` (`D > 0`) contains 4 points whose
pairwise distances are all strictly less than `D`. -/
lemma diam_exists_indep_four {A : Finset Plane} {D : ℝ} (hA : A.card = 8) (hD : 0 < D)
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    ∃ Q ⊆ A, Q.card = 4 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D := by
  classical
  let G : SimpleGraph Plane :=
    { Adj := fun x y => dist x y = D
      symm := ⟨fun _ _ h => by rw [dist_comm]; exact h⟩
      loopless := ⟨fun _ h => by rw [dist_self] at h; linarith⟩ }
  have hlt_of_not_adj : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y → dist x y < D := fun x hx y hy h =>
    lt_of_le_of_ne (hle x hx y hy) h
  by_cases hcyc : ∃ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
      Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))
  · obtain ⟨n, hn, c, hinjc, hmemc, hadjc⟩ := hcyc
    have hn_le : n ≤ 8 := by
      have hsub : Finset.univ.image c ⊆ A := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact hmemc i
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinjc, Finset.card_fin, hA] at hcard
      exact hcard
    have hn_odd : n % 2 = 1 := by
      by_contra heven
      have hk2 : 2 ≤ n / 2 := by omega
      have h2k : 2 * (n / 2) = n := by omega
      let v : Fin (2 * (n / 2)) → Plane := fun i => c ⟨i.1, by omega⟩
      refine diam_no_even_cycle hk2 hD (v := v) ?_ (fun i j => hle _ (hmemc _) _ (hmemc _)) ?_
      · intro a b hab
        have := congrArg Fin.val (hinjc hab)
        exact Fin.ext this
      · intro i
        have h := hadjc ⟨i.1, by omega⟩
        have hmod : (i.1 + 1) % (2 * (n / 2)) = (i.1 + 1) % n := congrArg ((i.1 + 1) % ·) h2k
        simpa [v, G, hmod] using h
    set k := n / 2
    have hk_eq : n = 2 * k + 1 := by omega
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have hk1 : 1 ≤ k := by omega
    let v : Fin (2 * k + 1) → Plane := fun i => c ⟨i.1, by omega⟩
    have hinjv : Function.Injective v := fun a b hab => by
      have h1 := congrArg Fin.val (hinjc hab)
      exact Fin.ext h1
    have hmemv : ∀ i, v i ∈ A := fun i => hmemc _
    have hcycv : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D := by
      intro i
      have h := hadjc ⟨i.1, by omega⟩
      have h1 : (1 : Fin (2 * k + 1)).1 = 1 := by
        show 1 % (2 * k + 1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hi1_lt : (i + 1).1 < n := by have := (i + 1).2; omega
      have hidx : (⟨((i.1 + 1) % n), Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(i + 1).1, hi1_lt⟩ := by
        ext
        change (i.1 + 1) % n = (i.1 + (1 : Fin (2 * k + 1)).1) % (2 * k + 1)
        rw [h1, hk_eq]
      simpa [v, G, hidx] using h
    let C : Finset Plane := Finset.univ.image v
    let U : Finset Plane := A \ C
    have hCsub : C ⊆ A := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hmemv i
    have hCcard : C.card = 2 * k + 1 := by
      rw [Finset.card_image_of_injective _ hinjv, Finset.card_fin]
    have hUcard : U.card = 8 - (2 * k + 1) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub, hA, hCcard]
    have hUind : ∀ p ∈ U, ∀ q ∈ U, dist p q < D := by
      intro p hp q hq
      have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
      have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
      have hpC : ∀ i, p ≠ v i := fun i h => (Finset.mem_sdiff.mp hp).2
        (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hqC : ∀ i, q ≠ v i := fun i h => (Finset.mem_sdiff.mp hq).2
        (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      refine lt_of_le_of_ne (hle p hpA q hqA) ?_
      intro hdpq
      have hpq : p ≠ q := fun h => by rw [h, dist_self] at hdpq; linarith
      exact diam_odd_cycle_outside_indep hk1 hD hinjv hpq hpC hqC hcycv hdpq
        (fun i j => hle _ (hmemv i) _ (hmemv j))
        (fun i => hle _ hpA _ (hmemv i))
        (fun i => hle _ hqA _ (hmemv i))
    have hUnbr : ∀ u ∈ U, ∀ i j : Fin (2 * k + 1),
        dist u (v i) = D → dist u (v j) = D → i = j := by
      intro u hu i j hi hj
      have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
      have huC : ∀ t, u ≠ v t := fun t h => (Finset.mem_sdiff.mp hu).2
        (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
      exact diam_odd_cycle_outside_unique hk1 hD hinjv huC
        (fun a b => hle _ (hmemv a) _ (hmemv b)) (fun a => hle _ huA _ (hmemv a)) hcycv hi hj
    rcases hk_cases with hk1' | hk2' | hk3'
    · -- Case n = 3: U has card 5 ≥ 4
      have h4le : 4 ≤ U.card := by omega
      obtain ⟨Q, hQU, hQcard⟩ := Finset.exists_subset_card_eq h4le
      exact ⟨Q, Finset.Subset.trans hQU Finset.sdiff_subset, hQcard,
        fun x hx y hy => hUind x (hQU hx) y (hQU hy)⟩
    · -- Case n = 5: U has card 3, each u ∈ U has ≤ 1 neighbor in C (card 5)
      let nbrs (u : Plane) : Finset Plane := C.filter (fun x => dist u x = D)
      let B : Finset Plane := U.biUnion nbrs
      have hnbr_le : ∀ u ∈ U, (nbrs u).card ≤ 1 := by
        intro u hu
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        rw [Finset.mem_image] at hx hy
        rcases hx.1 with ⟨i, _, rfl⟩
        rcases hy.1 with ⟨j, _, rfl⟩
        rw [hUnbr u hu i j hx.2 hy.2]
      have hBcard : B.card ≤ U.card * 1 := Finset.card_biUnion_le_card_mul U nbrs 1 hnbr_le
      have hCB_ne : (C \ B).Nonempty := by
        have hpos : 0 < (C \ B).card := by
          have hleB : (B ∩ C).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
          have hsd : (C \ B).card = C.card - (B ∩ C).card := Finset.card_sdiff
          omega
        exact Finset.card_pos.mp hpos
      obtain ⟨x, hx⟩ := hCB_ne
      obtain ⟨hxC, hxB⟩ := Finset.mem_sdiff.mp hx
      have hx_not_U : x ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hxC
      refine ⟨insert x U, Finset.insert_subset_iff.mpr ⟨hCsub hxC, Finset.sdiff_subset⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx_not_U]; omega
      · intro p hp q hq
        have hx_lt : ∀ u ∈ U, dist u x < D := by
          intro u hu
          refine lt_of_le_of_ne (hle u (Finset.sdiff_subset hu) x (hCsub hxC)) ?_
          intro hdux
          exact hxB (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hxC, hdux⟩⟩)
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · rw [dist_self]; exact hD
        · rw [dist_comm]; exact hx_lt q hq
        · exact hx_lt p hp
        · exact hUind p hp q hq
    · -- Case n = 7: U = {u}, u has ≤ 1 neighbor on C₇, pick {u, v7(i₀+1), v7(i₀+3), v7(i₀+5)}
      have hn7 : n = 7 := by omega
      let v7 : Fin 7 → Plane := fun i => c ⟨i.1, by omega⟩
      have hinjv7 : Function.Injective v7 := fun a b hab => by
        have h1 := congrArg Fin.val (hinjc hab)
        exact Fin.ext h1
      have hmemv7 : ∀ i : Fin 7, v7 i ∈ A := fun i => hmemc _
      have hcycv7 : ∀ i : Fin 7, dist (v7 i) (v7 (i + 1)) = D := by
        intro i
        have h := hadjc ⟨i.1, by omega⟩
        have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨(i + 1).1, by omega⟩ := by
          ext; change (i.1 + 1) % n = (i.1 + 1) % 7; rw [hn7]
        simpa [v7, G, hidx] using h
      have hU1 : U.card = 1 := by omega
      obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp hU1
      have huU : u ∈ U := by rw [hUeq]; exact Finset.mem_singleton_self u
      have huA : u ∈ A := (Finset.mem_sdiff.mp huU).1
      have huC7 : ∀ i : Fin 7, u ≠ v7 i := fun i h => by
        have hmemC : v7 i ∈ C := by
          refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
          rfl
        exact (Finset.mem_sdiff.mp huU).2 (h ▸ hmemC)
      have hUnbr7 : ∀ i j : Fin 7, dist u (v7 i) = D → dist u (v7 j) = D → i = j := fun i j hi hj =>
        diam_odd_cycle_outside_unique (k := 3) (by omega) hD hinjv7 huC7
          (fun a b => hle _ (hmemv7 a) _ (hmemv7 b)) (fun a => hle _ huA _ (hmemv7 a)) hcycv7 hi hj
      have hi0_ex : ∃ i₀ : Fin 7, ∀ i : Fin 7, i ≠ i₀ → dist u (v7 i) < D := by
        by_cases h : ∃ i₀ : Fin 7, dist u (v7 i₀) = D
        · obtain ⟨i₀, hi₀⟩ := h
          refine ⟨i₀, fun i hi => lt_of_le_of_ne (hle u huA (v7 i) (hmemv7 i)) ?_⟩
          intro hdi
          exact hi (hUnbr7 i i₀ hdi hi₀)
        · push Not at h
          exact ⟨0, fun i _ => lt_of_le_of_ne (hle u huA (v7 i) (hmemv7 i)) (h i)⟩
      obtain ⟨i₀, hi₀⟩ := hi0_ex
      let p1 := v7 (i₀ + 1)
      let p3 := v7 (i₀ + 3)
      let p5 := v7 (i₀ + 5)
      let Q : Finset Plane := {u, p1, p3, p5}
      have hne_idx : ∀ a b : Fin 7, a ≠ b → v7 (i₀ + a) ≠ v7 (i₀ + b) := fun a b hab h =>
        hab (add_left_cancel (hinjv7 h))
      have hno_chord_pair : ∀ a b : Fin 7,
          a ≠ b → b ≠ a + 1 → a ≠ b + 1 → dist (v7 (i₀ + a)) (v7 (i₀ + b)) < D := by
        intro a b hab h1 h2
        refine lt_of_le_of_ne (hle _ (hmemv7 _) _ (hmemv7 _)) ?_
        exact diam_odd_cycle_no_chord (k := 3) (by omega) hD hinjv7
          (fun x y => hle _ (hmemv7 x) _ (hmemv7 y)) hcycv7
          (fun h => hab (add_left_cancel h))
          (fun h => h1 (add_left_cancel (by rwa [add_assoc] at h)))
          (fun h => h2 (add_left_cancel (by rwa [add_assoc] at h)))
      have h13 : p1 ≠ p3 := hne_idx 1 3 (by decide)
      have h15 : p1 ≠ p5 := hne_idx 1 5 (by decide)
      have h35 : p3 ≠ p5 := hne_idx 3 5 (by decide)
      have hu1 : u ≠ p1 := huC7 _
      have hu3 : u ≠ p3 := huC7 _
      have hu5 : u ≠ p5 := huC7 _
      have hQsub : Q ⊆ A := by
        intro x hx
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact huA
        · exact hmemv7 _
        · exact hmemv7 _
        · exact hmemv7 _
      have hQcard : Q.card = 4 := by
        simp only [Q]
        rw [Finset.card_insert_of_notMem (by simp [hu1, hu3, hu5]),
          Finset.card_insert_of_notMem (by simp [h13, h15]),
          Finset.card_insert_of_notMem (by simp [h35]),
          Finset.card_singleton]
      refine ⟨Q, hQsub, hQcard, ?_⟩
      have hadd_ne : ∀ a : Fin 7, a ≠ 0 → i₀ + a ≠ i₀ := fun a ha h =>
        ha (add_left_cancel (h.trans (add_zero i₀).symm))
      have hdu1 : dist u p1 < D := hi₀ (i₀ + 1) (hadd_ne 1 (by decide))
      have hdu3 : dist u p3 < D := hi₀ (i₀ + 3) (hadd_ne 3 (by decide))
      have hdu5 : dist u p5 < D := hi₀ (i₀ + 5) (hadd_ne 5 (by decide))
      have hd13 : dist p1 p3 < D := hno_chord_pair 1 3 (by decide) (by decide) (by decide)
      have hd15 : dist p1 p5 < D := hno_chord_pair 1 5 (by decide) (by decide) (by decide)
      have hd35 : dist p3 p5 < D := hno_chord_pair 3 5 (by decide) (by decide) (by decide)
      intro x hx y hy
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · rw [dist_self]; exact hD
      · exact hdu1
      · exact hdu3
      · exact hdu5
      · rw [dist_comm]; exact hdu1
      · rw [dist_self]; exact hD
      · exact hd13
      · exact hd15
      · rw [dist_comm]; exact hdu3
      · rw [dist_comm]; exact hd13
      · rw [dist_self]; exact hD
      · exact hd35
      · rw [dist_comm]; exact hdu5
      · rw [dist_comm]; exact hd15
      · rw [dist_comm]; exact hd35
      · rw [dist_self]; exact hD
  · -- Forest case: no cycle of length ≥ 3 in A
    have hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → Plane),
        Function.Injective c → (∀ i, c i ∈ A) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
      fun n hn c hc hmem hadj => hcyc ⟨n, hn, c, hc, hmem, hadj⟩
    obtain ⟨I, hIsub, hIcard, hIind⟩ := forest_exists_indep_half G A hacyc
    have h4le : 4 ≤ I.card := by omega
    obtain ⟨Q, hQI, hQcard⟩ := Finset.exists_subset_card_eq h4le
    exact ⟨Q, Finset.Subset.trans hQI hIsub, hQcard, fun x hx y hy =>
      hlt_of_not_adj x (hIsub (hQI hx)) y (hIsub (hQI hy)) (hIind x (hQI hx) y (hQI hy))⟩

-- ### Section 3: Six canonical 2-distance `K₄` seeds and collinearity ratio

/-- Golden ratio `(1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Altitude `√((5 + √5) / 8)` of the regular pentagon trapezoid. -/
noncomputable def pentH : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

/-- Seed Q1: unit square (`s = 2`). -/
noncomputable def seedSquare : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt 0 1
  | ⟨3, _⟩ => mkPt 1 1

/-- Seed Q2: unit-side 60° rhombus (`s = 3`). -/
noncomputable def seedRhombus : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨3, _⟩ => mkPt (1 / 2) (-Real.sqrt 3 / 2)

/-- Seed Q3: equilateral triangle of side `√3` with its center (`s = 3`). -/
noncomputable def seedTriCenter : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (-1 / 2) (Real.sqrt 3 / 2)
  | ⟨3, _⟩ => mkPt (-1 / 2) (-Real.sqrt 3 / 2)

/-- Seed Q4: four vertices of a unit-side regular pentagon (`s = φ² = (3 + √5) / 2`). -/
noncomputable def seedPent4 : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt ((1 - phi) / 2) pentH
  | ⟨1, _⟩ => mkPt 0 0
  | ⟨2, _⟩ => mkPt 1 0
  | ⟨3, _⟩ => mkPt ((1 + phi) / 2) pentH

/-- Seed Q5: equilateral triangle plus 150°-arm point (`s = 2 + √3`, 2 `s`-edges). -/
noncomputable def seedKite : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (1 / 2) (Real.sqrt 3 / 2)
  | ⟨3, _⟩ => mkPt (-Real.sqrt 3 / 2) (-1 / 2)

/-- Seed Q6: complement of `P₃` (`s = 2 + √3`, 4 `s`-edges). -/
noncomputable def seedCompP3 : Fin 4 → Plane
  | ⟨0, _⟩ => mkPt 0 0
  | ⟨1, _⟩ => mkPt 1 0
  | ⟨2, _⟩ => mkPt (-Real.sqrt 3 / 2) (1 / 2)
  | ⟨3, _⟩ => mkPt (1 / 2) (1 + Real.sqrt 3 / 2)

/-- Four distinct points on a vertical line `x = c` whose pairwise squared distances lie in
`{1, s, t}` (`1 < s < t`) must satisfy `s = 4` (and `t = 9`). -/
lemma four_collinear_sq_ratio {c s t : ℝ} (hs : 1 < s) (ht : s < t)
    {p : Fin 4 → Plane} (hinj : Function.Injective p)
    (hx : ∀ i, (p i).ofLp 0 = c)
    (hdist : ∀ i j, i ≠ j →
      dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s ∨ dist (p i) (p j) ^ 2 = t) :
    s = 4 := by
  sorry

/-- Any 4-point configuration in `ℝ²` with pairwise squared distances in `{1, s}` (`s > 1`) is
isometric (via a `DilationEquiv` of ratio 1) to one of the six canonical seeds, fixing `s`. -/
lemma k4_classify_canonical {p : Fin 4 → Plane} {s : ℝ} (hs : 1 < s)
    (hdist : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    ∃ (f : Plane ≃ᵈ Plane),
      (∀ x y, dist (f x) (f y) = dist x y) ∧
      ((s = 2 ∧ ∀ i, ∃ j, f (p j) = seedSquare i) ∨
       (s = 3 ∧ ∀ i, ∃ j, f (p j) = seedRhombus i) ∨
       (s = 3 ∧ ∀ i, ∃ j, f (p j) = seedTriCenter i) ∨
       (s = phi ^ 2 ∧ ∀ i, ∃ j, f (p j) = seedPent4 i) ∨
       (s = 2 + Real.sqrt 3 ∧ ∀ i, ∃ j, f (p j) = seedKite i) ∨
       (s = 2 + Real.sqrt 3 ∧ ∀ i, ∃ j, f (p j) = seedCompP3 i)) := by
  sorry

/-- Any 8-point set `A ⊂ ℝ²` with `distinctDistances A ≤ 3` can be rescaled and moved to an
8-point set `A'` with `HasThreeSqDists A' s t` (`1 < s < t`) containing one of the six seeds. -/
lemma eight_pts_has_canonical_seed {A : Finset Plane} (hcard : A.card = 8)
    (hdist : distinctDistances A ≤ 3) :
    ∃ (A' : Finset Plane) (s t : ℝ),
      A'.card = 8 ∧ 1 < s ∧ s < t ∧ HasThreeSqDists A' s t ∧
      ((s = 2 ∧ ∀ i, seedSquare i ∈ A') ∨
       (s = 3 ∧ ∀ i, seedRhombus i ∈ A') ∨
       (s = 3 ∧ ∀ i, seedTriCenter i ∈ A') ∨
       (s = phi ^ 2 ∧ ∀ i, seedPent4 i ∈ A') ∨
       (s = 2 + Real.sqrt 3 ∧ ∀ i, seedKite i ∈ A') ∨
       (s = 2 + Real.sqrt 3 ∧ ∀ i, seedCompP3 i ∈ A')) := by
  sorry

-- ### Section 4: Exact ring arithmetic (`ℤ`, `ℤ[√3]`, `ℤ[φ]`) and Cayley–Menger scaling

/-- `cayleyMengerPoly` is homogeneous of degree 3 in all six squared distances. -/
lemma cayleyMengerPoly_scale (c d01 d02 d03 d12 d13 d23 : ℝ) :
    cayleyMengerPoly (c * d01) (c * d02) (c * d03) (c * d12) (c * d13) (c * d23) =
      c ^ 3 * cayleyMengerPoly d01 d02 d03 d12 d13 d23 := by
  simp only [cayleyMengerPoly]; ring

/-- Planar affine squared-distance identity: if `q₃ = a•q₀ + b•q₁ + c•q₂` with `a + b + c = 1`,
then for every `p ∈ ℝ²`, `‖p - q₃‖²` is the same affine combination of `‖p - qᵢ‖²` plus a
constant independent of `p`. -/
lemma affine_sq_dist_identity {a b c : ℝ} (habc : a + b + c = 1) (q0 q1 q2 q3 p : Plane)
    (hx : q3.ofLp 0 = a * q0.ofLp 0 + b * q1.ofLp 0 + c * q2.ofLp 0)
    (hy : q3.ofLp 1 = a * q0.ofLp 1 + b * q1.ofLp 1 + c * q2.ofLp 1) :
    dist p q3 ^ 2 =
      a * dist p q0 ^ 2 + b * dist p q1 ^ 2 + c * dist p q2 ^ 2 +
        ((q3.ofLp 0 ^ 2 + q3.ofLp 1 ^ 2) -
          a * (q0.ofLp 0 ^ 2 + q0.ofLp 1 ^ 2) -
          b * (q1.ofLp 0 ^ 2 + q1.ofLp 1 ^ 2) -
          c * (q2.ofLp 0 ^ 2 + q2.ofLp 1 ^ 2)) := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rw [hx, hy]
  have h1 : a = 1 - b - c := by linarith
  rw [h1]
  ring

/-- Exact element `a + b√3 ∈ ℤ[√3]`. -/
abbrev Z3 := ℤ × ℤ

def Z3.add (x y : Z3) : Z3 := (x.1 + y.1, x.2 + y.2)
def Z3.sub (x y : Z3) : Z3 := (x.1 - y.1, x.2 - y.2)
def Z3.neg (x : Z3) : Z3 := (-x.1, -x.2)
def Z3.mul (x y : Z3) : Z3 := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def Z3.isPos (x : Z3) : Bool :=
  if 0 ≤ x.1 && 0 ≤ x.2 then (0 < x.1 || 0 < x.2)
  else if x.1 ≤ 0 && x.2 ≤ 0 then false
  else if 0 < x.1 && x.2 < 0 then 3 * x.2 * x.2 < x.1 * x.1
  else x.1 * x.1 < 3 * x.2 * x.2

/-- Real evaluation of `Z3`. -/
noncomputable def Z3.eval (x : Z3) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

/-- `Z3.isPos` certifies strict positivity in `ℝ`. -/
lemma Z3.eval_pos_of_isPos {x : Z3} (h : x.isPos = true) : 0 < x.eval := by
  sorry

/-- `Z3.eval x = 0` iff `x = (0, 0)`. -/
lemma Z3.eval_eq_zero_iff (x : Z3) : x.eval = 0 ↔ x = (0, 0) := by
  sorry

/-- Exact element `a + bφ ∈ ℤ[φ]`, where `φ = (1 + √5) / 2` satisfies `φ² = φ + 1`. -/
abbrev ZPhi := ℤ × ℤ

def ZPhi.add (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
def ZPhi.sub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
def ZPhi.neg (x : ZPhi) : ZPhi := (-x.1, -x.2)
def ZPhi.mul (x y : ZPhi) : ZPhi := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def ZPhi.isPos (x : ZPhi) : Bool :=
  let u := 2 * x.1 + x.2
  let v := x.2
  if 0 ≤ u && 0 ≤ v then (0 < u || 0 < v)
  else if u ≤ 0 && v ≤ 0 then false
  else if 0 < u && v < 0 then 5 * v * v < u * u
  else u * u < 5 * v * v

/-- Real evaluation of `ZPhi`. -/
noncomputable def ZPhi.eval (x : ZPhi) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * phi

/-- `ZPhi.isPos` certifies strict positivity in `ℝ`. -/
lemma ZPhi.eval_pos_of_isPos {x : ZPhi} (h : x.isPos = true) : 0 < x.eval := by
  sorry

/-- `ZPhi.eval x = 0` iff `x = (0, 0)`. -/
lemma ZPhi.eval_eq_zero_iff (x : ZPhi) : x.eval = 0 ↔ x = (0, 0) := by
  sorry

-- ### Section 5: Ruling out 8 points for `seedSquare`, `seedRhombus`, `seedTriCenter`

/-- No 8-point set with squared distances in `{1, 2, t}` (`t > 2`) contains `seedSquare`. -/
lemma no_eight_of_square {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 2 < t)
    (hdist : HasThreeSqDists A 2 t) (hseed : ∀ i, seedSquare i ∈ A) : False := by
  sorry

/-- No 8-point set with squared distances in `{1, 3, t}` (`t > 3`) contains `seedRhombus`. -/
lemma no_eight_of_rhombus {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 3 < t)
    (hdist : HasThreeSqDists A 3 t) (hseed : ∀ i, seedRhombus i ∈ A) : False := by
  sorry

/-- No 8-point set with squared distances in `{1, 3, t}` (`t > 3`) contains `seedTriCenter`. -/
lemma no_eight_of_triCenter {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 3 < t)
    (hdist : HasThreeSqDists A 3 t) (hseed : ∀ i, seedTriCenter i ∈ A) : False := by
  sorry

-- ### Section 6: Ruling out 8 points for `seedPent4`, `seedKite`, `seedCompP3` and main theorem

/-- No 8-point set with squared distances in `{1, φ², t}` (`t > φ²`) contains `seedPent4`. -/
lemma no_eight_of_pent4 {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : phi ^ 2 < t)
    (hdist : HasThreeSqDists A (phi ^ 2) t) (hseed : ∀ i, seedPent4 i ∈ A) : False := by
  sorry

/-- No 8-point set with squared distances in `{1, 2+√3, t}` (`t > 2+√3`) contains `seedKite`. -/
lemma no_eight_of_kite {A : Finset Plane} {t : ℝ} (hcard : A.card = 8)
    (ht : 2 + Real.sqrt 3 < t) (hdist : HasThreeSqDists A (2 + Real.sqrt 3) t)
    (hseed : ∀ i, seedKite i ∈ A) : False := by
  sorry

/-- No 8-point set with squared distances in `{1, 2+√3, t}` (`t > 2+√3`) contains `seedCompP3`. -/
lemma no_eight_of_compP3 {A : Finset Plane} {t : ℝ} (hcard : A.card = 8)
    (ht : 2 + Real.sqrt 3 < t) (hdist : HasThreeSqDists A (2 + Real.sqrt 3) t)
    (hseed : ∀ i, seedCompP3 i ∈ A) : False := by
  sorry

/-- Every 8-point set in `ℝ²` determines at least 4 distinct distances. -/
theorem four_le_distinctDistances_of_card_eight {A : Finset Plane} (hcard : A.card = 8) :
    4 ≤ distinctDistances A := by
  by_contra hlt
  have hle : distinctDistances A ≤ 3 := by omega
  obtain ⟨A', s, t, hcard', _, ht, hdist', hcases⟩ := eight_pts_has_canonical_seed hcard hle
  rcases hcases with ⟨rfl, hseed⟩ | ⟨rfl, hseed⟩ | ⟨rfl, hseed⟩ | ⟨rfl, hseed⟩ |
      ⟨rfl, hseed⟩ | ⟨rfl, hseed⟩
  · exact no_eight_of_square hcard' ht hdist' hseed
  · exact no_eight_of_rhombus hcard' ht hdist' hseed
  · exact no_eight_of_triCenter hcard' ht hdist' hseed
  · exact no_eight_of_pent4 hcard' ht hdist' hseed
  · exact no_eight_of_kite hcard' ht hdist' hseed
  · exact no_eight_of_compP3 hcard' ht hdist' hseed

/-- Lower bound `4 ≤ minimalDistinctDistances ℝ² 8`. -/
lemma minimalDistinctDistances_eight_ge_four :
    4 ≤ minimalDistinctDistances Plane 8 := by
  apply le_csInf
  · exact ⟨distinctDistances triGrid8Set, triGrid8Set, triGrid8Set_card_and_dists.1, rfl⟩
  · rintro m ⟨pts, hcard, rfl⟩
    exact four_le_distinctDistances_of_card_eight hcard

/-- Exact minimum number of distinct distances for 8 points in `ℝ²`: `minimalDistinctDistances ℝ² 8 = 4`. -/
lemma minimalDistinctDistances_eight_eq_four :
    minimalDistinctDistances Plane 8 = 4 :=
  le_antisymm minimalDistinctDistances_eight_le_four minimalDistinctDistances_eight_ge_four

/-- There exist two non-similar optimal 8-point configurations in `ℝ²`
(`¬ Erdos91.UniqueMinimizer 8`, matching `Erdos91.erdos_91.variants.eight`). -/
theorem erdos_91_eight : ¬ Erdos91.UniqueMinimizer 8 := by
  intro huniq
  have hmin : minimalDistinctDistances Plane 8 = 4 := minimalDistinctDistances_eight_eq_four
  have hopt1 : Erdos91.IsOptimal triGrid8Set 8 := by
    refine ⟨triGrid8Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm triGrid8Set_card_and_dists.2
      (four_le_distinctDistances_of_card_eight triGrid8Set_card_and_dists.1)
  have hopt2 : Erdos91.IsOptimal oct8Set 8 := by
    refine ⟨oct8Set_card_and_dists.1, ?_⟩
    rw [hmin]
    exact le_antisymm oct8Set_card_and_dists.2
      (four_le_distinctDistances_of_card_eight oct8Set_card_and_dists.1)
  exact not_dilationEquivSimilar_triGrid8_oct8 (huniq triGrid8Set oct8Set hopt1 hopt2)

example : (¬ Erdos91.UniqueMinimizer 8) =
    (let _ := @Erdos91.erdos_91.variants.eight; ¬ Erdos91.UniqueMinimizer 8) := rfl

end Erdos91Eight
