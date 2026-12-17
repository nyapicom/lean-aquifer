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
  let y : Fin 4 → ℝ := fun i => (p i).ofLp 1
  have hy_inj : Function.Injective y := by
    intro i j hij
    apply hinj
    ext k
    fin_cases k
    · exact (hx i).trans (hx j).symm
    · exact hij
  let S : Finset ℝ := Finset.univ.image y
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
  let e : Fin 4 ↪o ℝ := S.orderEmbOfFin hScard
  have he_lt : ∀ i j : Fin 4, i < j → e i < e j := fun i j h => e.strictMono h
  let r₁ : ℝ := Real.sqrt s
  let r₂ : ℝ := Real.sqrt t
  have hr₁_sq : r₁ ^ 2 = s := Real.sq_sqrt (by linarith)
  have hr₂_sq : r₂ ^ 2 = t := Real.sq_sqrt (by linarith)
  have hr₁_gt : 1 < r₁ := by
    have h0 : 0 ≤ r₁ := Real.sqrt_nonneg s
    nlinarith
  have hr₂_gt : r₁ < r₂ := by
    have h0 : 0 ≤ r₂ := Real.sqrt_nonneg t
    nlinarith
  have hdiff_mem : ∀ i j : Fin 4, i < j →
      e j - e i = 1 ∨ e j - e i = r₁ ∨ e j - e i = r₂ := by
    intro i j hij
    have hiS : e i ∈ S := Finset.orderEmbOfFin_mem S hScard i
    have hjS : e j ∈ S := Finset.orderEmbOfFin_mem S hScard j
    rw [Finset.mem_image] at hiS hjS
    rcases hiS with ⟨a, _, ha⟩
    rcases hjS with ⟨b, _, hb⟩
    have hab : a ≠ b := by
      intro h; subst h
      have := he_lt i j hij
      linarith
    have hsq : (e j - e i) ^ 2 = dist (p a) (p b) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      rw [hx a, hx b]
      change (e j - e i) ^ 2 = (c - c) ^ 2 + (y a - y b) ^ 2
      rw [ha, hb]
      ring
    have hpos : 0 < e j - e i := sub_pos.mpr (he_lt i j hij)
    rcases hdist a b hab with h1 | h2 | h3
    · left; nlinarith
    · right; left; nlinarith
    · right; right; nlinarith
  have htriple : ∀ {u v w : ℝ}, u < v → v < w →
      (u = 1 ∨ u = r₁ ∨ u = r₂) →
      (v = 1 ∨ v = r₁ ∨ v = r₂) →
      (w = 1 ∨ w = r₁ ∨ w = r₂) →
      u = 1 ∧ v = r₁ ∧ w = r₂ := by
    intro u v w huv hvw hu hv hw
    rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl, rfl⟩ | linarith
  have h01 : e 0 < e 1 := he_lt 0 1 (by decide)
  have h12 : e 1 < e 2 := he_lt 1 2 (by decide)
  have h23 : e 2 < e 3 := he_lt 2 3 (by decide)
  have ht1 := htriple (u := e 1 - e 0) (v := e 2 - e 0) (w := e 3 - e 0)
    (by linarith) (by linarith)
    (hdiff_mem 0 1 (by decide)) (hdiff_mem 0 2 (by decide)) (hdiff_mem 0 3 (by decide))
  have ht2 := htriple (u := e 2 - e 1) (v := e 2 - e 0) (w := e 3 - e 0)
    (by linarith) (by linarith)
    (hdiff_mem 1 2 (by decide)) (hdiff_mem 0 2 (by decide)) (hdiff_mem 0 3 (by decide))
  have hr₁_eq : r₁ = 2 := by linarith [ht1.1, ht1.2.1, ht2.1]
  nlinarith

/-- Linear polynomial `a + b * u` with integer coefficients. -/
private abbrev LinZ := ℤ × ℤ
/-- Quadratic polynomial `a + b * u + c * u^2` with integer coefficients. -/
private abbrev QuadZ := ℤ × ℤ × ℤ
/-- Cubic polynomial `a + b * u + c * u^2 + d * u^3` with integer coefficients. -/
private abbrev CubZ := ℤ × ℤ × ℤ × ℤ

private def linAdd (x y : LinZ) : LinZ := (x.1 + y.1, x.2 + y.2)
private def linSub (x y : LinZ) : LinZ := (x.1 - y.1, x.2 - y.2)
private def linMul (x y : LinZ) : QuadZ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1, x.2 * y.2)
private def quadSub (x y : QuadZ) : QuadZ := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
private def linMulQuad (x : LinZ) (y : QuadZ) : CubZ :=
  (x.1 * y.1, x.1 * y.2.1 + x.2 * y.1, x.1 * y.2.2 + x.2 * y.2.1, x.2 * y.2.2)
private def cubAdd (x y : CubZ) : CubZ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
private def cubSub (x y : CubZ) : CubZ :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

private def linEval (x : LinZ) (u : ℝ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * u
private def quadEval (x : QuadZ) (u : ℝ) : ℝ := (x.1 : ℝ) + (x.2.1 : ℝ) * u + (x.2.2 : ℝ) * u ^ 2
private def cubEval (x : CubZ) (u : ℝ) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * u + (x.2.2.1 : ℝ) * u ^ 2 + (x.2.2.2 : ℝ) * u ^ 3

private lemma linEval_add (x y : LinZ) (u : ℝ) :
    linEval (linAdd x y) u = linEval x u + linEval y u := by
  simp only [linEval, linAdd]; push_cast; ring

private lemma linEval_sub (x y : LinZ) (u : ℝ) :
    linEval (linSub x y) u = linEval x u - linEval y u := by
  simp only [linEval, linSub]; push_cast; ring

private lemma quadEval_mul (x y : LinZ) (u : ℝ) :
    quadEval (linMul x y) u = linEval x u * linEval y u := by
  simp only [quadEval, linEval, linMul]; push_cast; ring

private lemma quadEval_sub (x y : QuadZ) (u : ℝ) :
    quadEval (quadSub x y) u = quadEval x u - quadEval y u := by
  simp only [quadEval, quadSub]; push_cast; ring

private lemma cubEval_linMulQuad (x : LinZ) (y : QuadZ) (u : ℝ) :
    cubEval (linMulQuad x y) u = linEval x u * quadEval y u := by
  simp only [cubEval, linEval, quadEval, linMulQuad]; push_cast; ring

private lemma cubEval_add (x y : CubZ) (u : ℝ) :
    cubEval (cubAdd x y) u = cubEval x u + cubEval y u := by
  simp only [cubEval, cubAdd]; push_cast; ring

private lemma cubEval_sub (x y : CubZ) (u : ℝ) :
    cubEval (cubSub x y) u = cubEval x u - cubEval y u := by
  simp only [cubEval, cubSub]; push_cast; ring

private lemma linEval_bool (b : Bool) (u : ℝ) :
    linEval (if b then (1, 1) else (1, 0)) u = if b then 1 + u else 1 := by
  cases b <;> simp [linEval]

/-- Exact integer polynomial coefficients of `cayleyMengerPoly` in `u = s - 1` for a 2-distance
boolean edge pattern. -/
private def cmCub (b01 b02 b03 b12 b13 b23 : Bool) : CubZ :=
  let d01 : LinZ := if b01 then (1, 1) else (1, 0)
  let d02 : LinZ := if b02 then (1, 1) else (1, 0)
  let d03 : LinZ := if b03 then (1, 1) else (1, 0)
  let d12 : LinZ := if b12 then (1, 1) else (1, 0)
  let d13 : LinZ := if b13 then (1, 1) else (1, 0)
  let d23 : LinZ := if b23 then (1, 1) else (1, 0)
  let g11 := linAdd d01 d01
  let g22 := linAdd d02 d02
  let g33 := linAdd d03 d03
  let g12 := linSub (linAdd d01 d02) d12
  let g13 := linSub (linAdd d01 d03) d13
  let g23 := linSub (linAdd d02 d03) d23
  cubAdd
    (cubSub
      (linMulQuad g11 (quadSub (linMul g22 g33) (linMul g23 g23)))
      (linMulQuad g12 (quadSub (linMul g12 g33) (linMul g23 g13))))
    (linMulQuad g13 (quadSub (linMul g12 g23) (linMul g22 g13)))

/-- `cmCub` evaluates to `cayleyMengerPoly` at `s = 1 + u`. -/
private lemma cmCub_eval (b01 b02 b03 b12 b13 b23 : Bool) (u : ℝ) :
    cubEval (cmCub b01 b02 b03 b12 b13 b23) u =
      cayleyMengerPoly (if b01 then 1 + u else 1) (if b02 then 1 + u else 1)
        (if b03 then 1 + u else 1) (if b12 then 1 + u else 1)
        (if b13 then 1 + u else 1) (if b23 then 1 + u else 1) := by
  simp only [cmCub, cayleyMengerPoly, cubEval_add, cubEval_sub, cubEval_linMulQuad,
    quadEval_sub, quadEval_mul, linEval_sub, linEval_add, linEval_bool]
  ring

/-- Edge color lookup on `K₄` from a 6-tuple `(e01, e02, e03, e12, e13, e23)`. -/
private def edgeAt (pat : Bool × Bool × Bool × Bool × Bool × Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => pat.1
  | 0, 2 | 2, 0 => pat.2.1
  | 0, 3 | 3, 0 => pat.2.2.1
  | 1, 2 | 2, 1 => pat.2.2.2.1
  | 1, 3 | 3, 1 => pat.2.2.2.2.1
  | 2, 3 | 3, 2 => pat.2.2.2.2.2
  | _, _ => false

private lemma edgeAt_comm (pat : Bool × Bool × Bool × Bool × Bool × Bool) (i j : Fin 4) :
    edgeAt pat i j = edgeAt pat j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Canonical 2-distance edge patterns of the six seeds `Q1..Q6`. -/
private def seedPat : Fin 6 → Bool × Bool × Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, true, true, false, false)
  | ⟨1, _⟩ => (false, false, false, false, false, true)
  | ⟨2, _⟩ => (false, false, false, true, true, true)
  | ⟨3, _⟩ => (false, true, true, false, true, false)
  | ⟨4, _⟩ => (false, false, false, false, true, true)
  | ⟨5, _⟩ => (false, false, true, true, true, true)

/-- All 24 permutations of `Fin 4` as 4-tuples. -/
private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

/-- Pullback of a `K₄` edge pattern along a 4-tuple permutation. -/
private def pullbackPat (pat : Bool × Bool × Bool × Bool × Bool × Bool)
    (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (edgeAt pat σ.1 σ.2.1, edgeAt pat σ.1 σ.2.2.1, edgeAt pat σ.1 σ.2.2.2,
   edgeAt pat σ.2.1 σ.2.2.1, edgeAt pat σ.2.1 σ.2.2.2, edgeAt pat σ.2.2.1 σ.2.2.2)

/-- Apply a 4-tuple permutation to `Fin 4`. -/
private def permFun (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => σ.1
  | ⟨1, _⟩ => σ.2.1
  | ⟨2, _⟩ => σ.2.2.1
  | ⟨3, _⟩ => σ.2.2.2

/-- Classify a 2-distance `K₄` edge pattern into one of the six canonical seeds with permutation,
or `none` if impossible in `ℝ²` for `s > 1`. -/
private def k4Classify (pat : Bool × Bool × Bool × Bool × Bool × Bool) :
    Option (Fin 6 × (Fin 4 × Fin 4 × Fin 4 × Fin 4)) :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).findSome? fun k =>
    perms4.findSome? fun σ =>
      if pullbackPat pat σ == seedPat k then some (k, σ) else none

/-- Boolean checker for the correctness of `k4Classify` on a single 6-bit edge pattern. -/
private def k4Valid (pat : Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  match k4Classify pat with
  | none =>
      let c := cmCub pat.1 pat.2.1 pat.2.2.1 pat.2.2.2.1 pat.2.2.2.2.1 pat.2.2.2.2.2
      decide (0 < c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.1 ∧ 0 ≤ c.2.2.2)
  | some (k, σ) =>
      decide ((∀ i j : Fin 4, permFun σ i = permFun σ j → i = j) ∧
        (∀ i j : Fin 4, i ≠ j →
          edgeAt pat (permFun σ i) (permFun σ j) = edgeAt (seedPat k) i j))

/-- Exhaustive 64-case verification: unmatched patterns have strictly positive Cayley–Menger
polynomial for all `u = s - 1 > 0`, and matched patterns pull back faithfully to `seedPat k`. -/
private lemma k4Valid_eq_true :
    ∀ b01 b02 b03 b12 b13 b23 : Bool, k4Valid (b01, b02, b03, b12, b13, b23) = true := by
  decide

/-- Squared distances of `seedSquare` match `seedPat 0` with `s = 2`. -/
private lemma seedSquare_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedSquare i) (seedSquare j) ^ 2 = if edgeAt (seedPat 0) i j then 2 else 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedSquare, edgeAt, seedPat]; rw [dist_mkPt_sq]; norm_num)

/-- Squared distances of `seedRhombus` match `seedPat 1` with `s = 3`. -/
private lemma seedRhombus_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedRhombus i) (seedRhombus j) ^ 2 = if edgeAt (seedPat 1) i j then 3 else 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedRhombus, edgeAt, seedPat]; rw [dist_mkPt_sq]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [h3])

/-- Squared distances of `seedTriCenter` match `seedPat 2` with `s = 3`. -/
private lemma seedTriCenter_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedTriCenter i) (seedTriCenter j) ^ 2 = if edgeAt (seedPat 2) i j then 3 else 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedTriCenter, edgeAt, seedPat]; rw [dist_mkPt_sq]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [h3])

/-- Squared distances of `seedPent4` match `seedPat 3` with `s = phi ^ 2`. -/
private lemma seedPent4_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedPent4 i) (seedPent4 j) ^ 2 = if edgeAt (seedPat 3) i j then phi ^ 2 else 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpent : pentH ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [pentH, Real.sq_sqrt (by positivity)]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedPent4, edgeAt, seedPat, phi]; rw [dist_mkPt_sq]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [h5, hpent])

/-- Squared distances of `seedKite` match `seedPat 4` with `s = 2 + √3`. -/
private lemma seedKite_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedKite i) (seedKite j) ^ 2 =
      if edgeAt (seedPat 4) i j then 2 + Real.sqrt 3 else 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedKite, edgeAt, seedPat]; rw [dist_mkPt_sq]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [h3])

/-- Squared distances of `seedCompP3` match `seedPat 5` with `s = 2 + √3`. -/
private lemma seedCompP3_dist_sq (i j : Fin 4) (hij : i ≠ j) :
    dist (seedCompP3 i) (seedCompP3 j) ^ 2 =
      if edgeAt (seedPat 5) i j then 2 + Real.sqrt 3 else 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (dsimp only [seedCompP3, edgeAt, seedPat]; rw [dist_mkPt_sq]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [h3])

/-- Construct an isometric `DilationEquiv` mapping `q : Fin 4 → Plane` onto `r : Fin 4 → Plane`
when pairwise squared distances agree and `q 0, q 1, q 2` form a non-degenerate triangle. -/
private lemma exists_isometry_of_sq_dist_eq (q r : Fin 4 → Plane)
    (hsq : ∀ i j : Fin 4, dist (r i) (r j) ^ 2 = dist (q i) (q j) ^ 2)
    (hheron : 0 < 4 * (dist (q 0) (q 1) ^ 2 * dist (q 0) (q 2) ^ 2) -
      (dist (q 0) (q 1) ^ 2 + dist (q 0) (q 2) ^ 2 - dist (q 1) (q 2) ^ 2) ^ 2) :
    ∃ f : Plane ≃ᵈ Plane, (∀ x y, dist (f x) (f y) = dist x y) ∧ ∀ i, f (q i) = r i := by
  have hdist : ∀ i j : Fin 4, dist (r i) (r j) = 1 * dist (q i) (q j) := by
    intro i j
    rw [one_mul]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hsq i j)
  have hdet :
      ((q 1).ofLp 0 - (q 0).ofLp 0) * ((q 2).ofLp 1 - (q 0).ofLp 1) -
      ((q 1).ofLp 1 - (q 0).ofLp 1) * ((q 2).ofLp 0 - (q 0).ofLp 0) ≠ 0 := by
    have h4 := AquiferMemo.four_mul_plane_det_sq (q 0) (q 1) (q 2)
    intro h0
    rw [h0] at h4
    nlinarith
  obtain ⟨f, hf⟩ := AquiferMemo.exists_dilationEquiv_of_dist_mul q r one_pos hdist hdet
  have hpos01 : 0 < dist (q 0) (q 1) := by
    by_contra h
    have h0 : dist (q 0) (q 1) = 0 := le_antisymm (not_lt.mp h) dist_nonneg
    rw [h0] at hheron
    nlinarith [sq_nonneg (dist (q 0) (q 2) ^ 2 - dist (q 1) (q 2) ^ 2)]
  have hratio : (Dilation.ratio f : ℝ) = 1 := by
    have h := Dilation.dist_eq f (q 0) (q 1)
    rw [hf 0, hf 1, hdist 0 1, one_mul] at h
    nlinarith
  refine ⟨f, fun x y => ?_, hf⟩
  rw [Dilation.dist_eq, hratio, one_mul]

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
  classical
  let b01 : Bool := decide (dist (p 0) (p 1) ^ 2 = s)
  let b02 : Bool := decide (dist (p 0) (p 2) ^ 2 = s)
  let b03 : Bool := decide (dist (p 0) (p 3) ^ 2 = s)
  let b12 : Bool := decide (dist (p 1) (p 2) ^ 2 = s)
  let b13 : Bool := decide (dist (p 1) (p 3) ^ 2 = s)
  let b23 : Bool := decide (dist (p 2) (p 3) ^ 2 = s)
  let pat := (b01, b02, b03, b12, b13, b23)
  have hpat_dist : ∀ i j : Fin 4, i ≠ j →
      dist (p i) (p j) ^ 2 = if edgeAt pat i j then s else 1 := by
    have hpair : ∀ (a b : Fin 4) (hab : a ≠ b),
        dist (p a) (p b) ^ 2 = if decide (dist (p a) (p b) ^ 2 = s) then s else 1 := by
      intro a b hab
      by_cases h : dist (p a) (p b) ^ 2 = s
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hdist a b hab).resolve_right h
    have hlt : ∀ i j : Fin 4, i < j →
        dist (p i) (p j) ^ 2 = if edgeAt pat i j then s else 1 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | (exfalso; revert hij; decide)
        | (simp only [edgeAt, pat, b01, b02, b03, b12, b13, b23]; exact hpair _ _ (by decide))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [dist_comm, edgeAt_comm]; exact hlt j i h
  have hval := k4Valid_eq_true b01 b02 b03 b12 b13 b23
  unfold k4Valid at hval
  cases hcl : k4Classify pat with
  | none =>
    rw [hcl] at hval
    obtain ⟨hc0, hc1, hc2, hc3⟩ := of_decide_eq_true hval
    set u := s - 1
    have hu : 0 < u := by linarith
    have hcm := AquiferMemo.cayleyMengerPoly_eq_zero (p 0) (p 1) (p 2) (p 3)
    have h01 : dist (p 0) (p 1) ^ 2 = if b01 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 0 1 (by decide)
    have h02 : dist (p 0) (p 2) ^ 2 = if b02 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 0 2 (by decide)
    have h03 : dist (p 0) (p 3) ^ 2 = if b03 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 0 3 (by decide)
    have h12 : dist (p 1) (p 2) ^ 2 = if b12 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 1 2 (by decide)
    have h13 : dist (p 1) (p 3) ^ 2 = if b13 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 1 3 (by decide)
    have h23 : dist (p 2) (p 3) ^ 2 = if b23 then 1 + u else 1 := by
      simpa [u, edgeAt, pat] using hpat_dist 2 3 (by decide)
    rw [h01, h02, h03, h12, h13, h23, ← cmCub_eval] at hcm
    simp only [cubEval] at hcm
    have hc0r : (0 : ℝ) < ((cmCub b01 b02 b03 b12 b13 b23).1 : ℝ) := by exact_mod_cast hc0
    have hc1r : (0 : ℝ) ≤ ((cmCub b01 b02 b03 b12 b13 b23).2.1 : ℝ) := by exact_mod_cast hc1
    have hc2r : (0 : ℝ) ≤ ((cmCub b01 b02 b03 b12 b13 b23).2.2.1 : ℝ) := by exact_mod_cast hc2
    have hc3r : (0 : ℝ) ≤ ((cmCub b01 b02 b03 b12 b13 b23).2.2.2 : ℝ) := by exact_mod_cast hc3
    have hpos : 0 < ((cmCub b01 b02 b03 b12 b13 b23).1 : ℝ) +
        ((cmCub b01 b02 b03 b12 b13 b23).2.1 : ℝ) * u +
        ((cmCub b01 b02 b03 b12 b13 b23).2.2.1 : ℝ) * u ^ 2 +
        ((cmCub b01 b02 b03 b12 b13 b23).2.2.2 : ℝ) * u ^ 3 := by positivity
    linarith
  | some val =>
    rcases val with ⟨k, σ⟩
    rw [hcl] at hval
    obtain ⟨hσ_inj, hσ_edge⟩ := of_decide_eq_true hval
    let q : Fin 4 → Plane := fun i => p (permFun σ i)
    have hq_dist : ∀ i j : Fin 4, i ≠ j →
        dist (q i) (q j) ^ 2 = if edgeAt (seedPat k) i j then s else 1 := by
      intro i j hij
      have hne : permFun σ i ≠ permFun σ j := fun h => hij (hσ_inj i j h)
      rw [hpat_dist _ _ hne, hσ_edge i j hij]
    have hcm := AquiferMemo.cayleyMengerPoly_eq_zero (q 0) (q 1) (q 2) (q 3)
    fin_cases k
    · -- k = 0: seedSquare, s = 2
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have hs_eq : s = 2 := by
        simp only [cayleyMengerPoly] at hcm
        have hfac : 4 * s ^ 2 * (2 - s) = 0 := by linarith
        have hs2 : 0 < s ^ 2 := by nlinarith only [hs]
        nlinarith only [hfac, hs2]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedSquare (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedSquare_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12, hs_eq]; norm_num)
      exact ⟨f, hf_iso, Or.inl ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩⟩
    · -- k = 1: seedRhombus, s = 3
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have hs_eq : s = 3 := by
        simp only [cayleyMengerPoly] at hcm
        nlinarith only [hs, hcm]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedRhombus (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedRhombus_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12]; norm_num)
      exact ⟨f, hf_iso, Or.inr (Or.inl ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩)⟩
    · -- k = 2: seedTriCenter, s = 3
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have hs_eq : s = 3 := by
        simp only [cayleyMengerPoly] at hcm
        have hfac : 2 * s ^ 2 * (3 - s) = 0 := by linarith
        have hs2 : 0 < s ^ 2 := by nlinarith only [hs]
        nlinarith only [hfac, hs2]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedTriCenter (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedTriCenter_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12, hs_eq]; norm_num)
      exact ⟨f, hf_iso, Or.inr (Or.inr (Or.inl ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩))⟩
    · -- k = 3: seedPent4, s = phi ^ 2
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5_gt : 2 < Real.sqrt 5 := by
        have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
        nlinarith only [h5, h0]
      have h5_lt : Real.sqrt 5 < 3 := by
        have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
        nlinarith only [h5, h0]
      have hphi_sq : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by rw [phi]; nlinarith only [h5]
      have hs_eq : s = phi ^ 2 := by
        simp only [cayleyMengerPoly] at hcm
        have hquad : s ^ 2 - 3 * s + 1 = 0 := by
          have hfac : -2 * (s + 1) * (s ^ 2 - 3 * s + 1) = 0 := by linarith
          nlinarith only [hs, hfac]
        have hfac2 : (s - (3 + Real.sqrt 5) / 2) * (s - (3 - Real.sqrt 5) / 2) = 0 := by
          nlinarith only [h5, hquad]
        have hpos2 : 0 < s - (3 - Real.sqrt 5) / 2 := by linarith only [hs, h5_gt]
        nlinarith only [hfac2, hpos2, hphi_sq]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedPent4 (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedPent4_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12, hs_eq, hphi_sq]; nlinarith only [h5, h5_gt, h5_lt])
      exact ⟨f, hf_iso, Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩)))⟩
    · -- k = 4: seedKite, s = 2 + √3
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3_gt : 1 < Real.sqrt 3 := by
        have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        nlinarith only [h3, h0]
      have hs_eq : s = 2 + Real.sqrt 3 := by
        simp only [cayleyMengerPoly] at hcm
        have hfac : (s - (2 + Real.sqrt 3)) * (s - (2 - Real.sqrt 3)) = 0 := by nlinarith only [h3, hcm]
        have hpos2 : 0 < s - (2 - Real.sqrt 3) := by linarith only [hs, h3_gt]
        nlinarith only [hfac, hpos2]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedKite (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedKite_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12]; norm_num)
      exact ⟨f, hf_iso, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩))))⟩
    · -- k = 5: seedCompP3, s = 2 + √3
      have h01 : dist (q 0) (q 1) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 1 (by decide)
      have h02 : dist (q 0) (q 2) ^ 2 = 1 := by simpa [edgeAt, seedPat] using hq_dist 0 2 (by decide)
      have h03 : dist (q 0) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 0 3 (by decide)
      have h12 : dist (q 1) (q 2) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 2 (by decide)
      have h13 : dist (q 1) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 1 3 (by decide)
      have h23 : dist (q 2) (q 3) ^ 2 = s := by simpa [edgeAt, seedPat] using hq_dist 2 3 (by decide)
      rw [h01, h02, h03, h12, h13, h23] at hcm
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3_gt : 1 < Real.sqrt 3 := by
        have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        nlinarith only [h3, h0]
      have hs_eq : s = 2 + Real.sqrt 3 := by
        simp only [cayleyMengerPoly] at hcm
        have hquad : s ^ 2 - 4 * s + 1 = 0 := by
          have hfac : -2 * s * (s ^ 2 - 4 * s + 1) = 0 := by linarith
          nlinarith only [hs, hfac]
        have hfac : (s - (2 + Real.sqrt 3)) * (s - (2 - Real.sqrt 3)) = 0 := by nlinarith only [h3, hquad]
        have hpos2 : 0 < s - (2 - Real.sqrt 3) := by linarith only [hs, h3_gt]
        nlinarith only [hfac, hpos2]
      obtain ⟨f, hf_iso, hf_map⟩ := exists_isometry_of_sq_dist_eq q seedCompP3 (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · rw [seedCompP3_dist_sq i j hij, hq_dist i j hij, hs_eq]; rfl)
        (by rw [h01, h02, h12, hs_eq]; nlinarith only [h3])
      exact ⟨f, hf_iso, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs_eq, fun i => ⟨permFun σ i, hf_map i⟩⟩))))⟩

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
  classical
  have hmem_dist : ∀ {x y : Plane}, x ∈ A → y ∈ A → x ≠ y → dist x y ∈ distanceSet A := by
    intro x y hx hy hxy
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hDne : (distanceSet A).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨dist a b, hmem_dist ha hb hab⟩
  have hpos_mem : ∀ d ∈ distanceSet A, 0 < d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
    exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  let D : ℝ := (distanceSet A).max' hDne
  have hDmem : D ∈ distanceSet A := Finset.max'_mem _ hDne
  have hDpos : 0 < D := hpos_mem D hDmem
  have hleD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; exact hDpos.le
    · exact Finset.le_max' _ _ (hmem_dist hx hy hxy)
  obtain ⟨Q, hQsub, hQcard, hQlt⟩ := diam_exists_indep_four hcard hDpos hleD
  let eQ : Q ≃ Fin 4 := Q.equivFinOfCardEq hQcard
  let q : Fin 4 → Plane := fun i => (eQ.symm i).1
  have hq_mem : ∀ i, q i ∈ Q := fun i => (eQ.symm i).2
  have hq_inj : Function.Injective q := fun i j h =>
    eQ.symm.injective (Subtype.ext h)
  let S' : Finset ℝ := (distanceSet A).erase D
  have hq_dist_S' : ∀ i j : Fin 4, i ≠ j → dist (q i) (q j) ∈ S' := by
    intro i j hij
    refine Finset.mem_erase.mpr ⟨?_, hmem_dist (hQsub (hq_mem i)) (hQsub (hq_mem j)) (fun h => hij (hq_inj h))⟩
    exact ne_of_lt (hQlt _ (hq_mem i) _ (hq_mem j))
  have hS'_card_ge : 2 ≤ S'.card := by
    by_contra hlt
    have hle1 : S'.card ≤ 1 := by omega
    have heq_all : ∀ i j : Fin 4, i ≠ j → dist (q i) (q j) = dist (q 0) (q 1) := fun i j hij =>
      Finset.card_le_one.mp hle1 _ (hq_dist_S' i j hij) _ (hq_dist_S' 0 1 (by decide))
    set m := dist (q 0) (q 1)
    have hm_pos : 0 < m := dist_pos.mpr (fun h => absurd (hq_inj h) (by decide))
    have hcm := AquiferMemo.cayleyMengerPoly_eq_zero (q 0) (q 1) (q 2) (q 3)
    rw [heq_all 0 2 (by decide), heq_all 0 3 (by decide), heq_all 1 2 (by decide),
        heq_all 1 3 (by decide), heq_all 2 3 (by decide)] at hcm
    have h4 : cayleyMengerPoly (m ^ 2) (m ^ 2) (m ^ 2) (m ^ 2) (m ^ 2) (m ^ 2) = 4 * m ^ 6 := by
      simp only [cayleyMengerPoly]; ring
    rw [h4] at hcm
    have : 0 < 4 * m ^ 6 := by positivity
    linarith
  have hS'_card : S'.card = 2 := by
    have hcard_er : S'.card = (distanceSet A).card - 1 := Finset.card_erase_of_mem hDmem
    change (distanceSet A).card ≤ 3 at hdist
    omega
  let e' : Fin 2 ↪o ℝ := S'.orderEmbOfFin hS'_card
  let d₁ : ℝ := e' 0
  let d₂ : ℝ := e' 1
  have hd12 : d₁ < d₂ := e'.strictMono (by decide)
  have hd1S' : d₁ ∈ S' := Finset.orderEmbOfFin_mem S' hS'_card 0
  have hd2S' : d₂ ∈ S' := Finset.orderEmbOfFin_mem S' hS'_card 1
  have hd1_pos : 0 < d₁ := hpos_mem d₁ (Finset.mem_of_mem_erase hd1S')
  have hd2_lt_D : d₂ < D :=
    lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase hd2S'))
      (Finset.ne_of_mem_erase hd2S')
  have hS'_eq : S' = {d₁, d₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hd1S'
      · exact hd2S'
    · rw [hS'_card, Finset.card_pair (ne_of_lt hd12)]
  let c : ℝ := 1 / d₁
  have hc_pos : 0 < c := by positivity
  let sc : Plane → Plane := fun x => c • x
  have hsc_dist : ∀ x y, dist (sc x) (sc y) = c * dist x y := by
    intro x y
    simp only [sc, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hsc_inj : Function.Injective sc := by
    intro x y hxy
    have h0 : dist (sc x) (sc y) = 0 := by rw [hxy, dist_self]
    rw [hsc_dist] at h0
    have hd0 : dist x y = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc_pos)
    exact dist_eq_zero.mp hd0
  let A₁ : Finset Plane := A.image sc
  have hA₁_card : A₁.card = 8 := by
    rw [Finset.card_image_of_injective _ hsc_inj, hcard]
  let s : ℝ := (d₂ / d₁) ^ 2
  let t : ℝ := (D / d₁) ^ 2
  have h1_lt_r : 1 < d₂ / d₁ := (one_lt_div hd1_pos).mpr hd12
  have hr_lt_R : d₂ / d₁ < D / d₁ := div_lt_div_of_pos_right hd2_lt_D hd1_pos
  have hs_gt : 1 < s := by
    change 1 < (d₂ / d₁) ^ 2
    nlinarith
  have ht_gt : s < t := by
    change (d₂ / d₁) ^ 2 < (D / d₁) ^ 2
    nlinarith
  have hA₁_three : HasThreeSqDists A₁ s t := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg sc h)
    have hd_mem : dist a b ∈ distanceSet A := hmem_dist ha hb hab
    rw [hsc_dist]
    by_cases hD : dist a b = D
    · right; right; rw [hD]; simp only [c, t]; ring
    · have hS'mem : dist a b ∈ S' := Finset.mem_erase.mpr ⟨hD, hd_mem⟩
      rw [hS'_eq, Finset.mem_insert, Finset.mem_singleton] at hS'mem
      rcases hS'mem with h1 | h2
      · left; rw [h1]; simp only [c]; field_simp
      · right; left; rw [h2]; simp only [c, s]; ring
  let p : Fin 4 → Plane := fun i => sc (q i)
  have hp_mem : ∀ i, p i ∈ A₁ := fun i =>
    Finset.mem_image.mpr ⟨q i, hQsub (hq_mem i), rfl⟩
  have hp_dist : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s := by
    intro i j hij
    have hmem := hq_dist_S' i j hij
    rw [hS'_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [p, hsc_dist]
    rcases hmem with h1 | h2
    · left; rw [h1]; simp only [c]; field_simp
    · right; rw [h2]; simp only [c, s]; ring
  obtain ⟨f, hf_iso, hf_cases⟩ := k4_classify_canonical hs_gt hp_dist
  let A' : Finset Plane := A₁.image f
  have hA'_card : A'.card = 8 := by
    rw [Finset.card_image_of_injective _ f.injective, hA₁_card]
  have hA'_three : HasThreeSqDists A' s t := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    rw [hf_iso a b]
    exact hA₁_three a ha b hb hab
  have hseed_mem : ∀ {g : Fin 4 → Plane}, (∀ i, ∃ j, f (p j) = g i) → ∀ i, g i ∈ A' := by
    intro g hg i
    rcases hg i with ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨p j, hp_mem j, hj⟩
  refine ⟨A', s, t, hA'_card, hs_gt, ht_gt, hA'_three, ?_⟩
  rcases hf_cases with ⟨hs2, h⟩ | ⟨hs3, h⟩ | ⟨hs3, h⟩ | ⟨hsphi, h⟩ | ⟨hsk, h⟩ | ⟨hsc, h⟩
  · exact Or.inl ⟨hs2, hseed_mem h⟩
  · exact Or.inr (Or.inl ⟨hs3, hseed_mem h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs3, hseed_mem h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsphi, hseed_mem h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsk, hseed_mem h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsc, hseed_mem h⟩))))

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

/-- Positivity criterion for `a + b * √k` from integer-square branch checks. -/
private lemma add_mul_sqrt_pos_of_branches {k : ℕ} (hk : 0 < k) {a b : ℤ}
    (h : (if 0 ≤ a && 0 ≤ b then (0 < a || 0 < b)
      else if a ≤ 0 && b ≤ 0 then false
      else if 0 < a && b < 0 then (k : ℤ) * b * b < a * a
      else a * a < (k : ℤ) * b * b) = true) :
    0 < (a : ℝ) + (b : ℝ) * Real.sqrt k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hs_sq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  split_ifs at h with h1 h2 h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1 h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1.1
    have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1.2
    rcases h with ha' | hb'
    · have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha'
      nlinarith
    · have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb'
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3 h
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h3.1
    have hb : (b : ℝ) < 0 := by exact_mod_cast h3.2
    have hsq : (k : ℝ) * (b : ℝ) * (b : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast h
    have hsub : (0 : ℝ) < (a : ℝ) - (b : ℝ) * Real.sqrt k := by nlinarith
    have hmul : ((a : ℝ) - (b : ℝ) * Real.sqrt k) * ((a : ℝ) + (b : ℝ) * Real.sqrt k) =
        (a : ℝ) * (a : ℝ) - (k : ℝ) * (b : ℝ) * (b : ℝ) := by
      linear_combination -(b : ℝ) ^ 2 * hs_sq
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le, not_lt] at h1 h2 h3
    simp only [decide_eq_true_eq] at h
    have ha : (a : ℝ) < 0 := by
      have ha_neg : a < 0 := by omega
      exact_mod_cast ha_neg
    have hb : (0 : ℝ) < (b : ℝ) := by
      have hb_pos : 0 < b := by omega
      exact_mod_cast hb_pos
    have hsq : (a : ℝ) * (a : ℝ) < (k : ℝ) * (b : ℝ) * (b : ℝ) := by exact_mod_cast h
    have hsub : (0 : ℝ) < (b : ℝ) * Real.sqrt k - (a : ℝ) := by nlinarith
    have hmul : ((b : ℝ) * Real.sqrt k - (a : ℝ)) * ((a : ℝ) + (b : ℝ) * Real.sqrt k) =
        (k : ℝ) * (b : ℝ) * (b : ℝ) - (a : ℝ) * (a : ℝ) := by
      linear_combination (b : ℝ) ^ 2 * hs_sq
    nlinarith

/-- Linear independence of `1` and `√p` over `ℤ` for prime `p`. -/
private lemma add_mul_sqrt_eq_zero_iff {p : ℕ} (hp : Nat.Prime p) (a b : ℤ) :
    (a : ℝ) + (b : ℝ) * Real.sqrt p = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
      exact ⟨h, rfl⟩
    · exfalso
      have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have hdiv : Real.sqrt p = ((-a : ℤ) : ℝ) / ((b : ℤ) : ℝ) := by
        apply eq_div_of_mul_eq hb_real
        push_cast
        linarith
      exact (Nat.Prime.irrational_sqrt hp).ne_rational (-a) b hdiv
  · rintro ⟨rfl, rfl⟩
    simp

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
  simpa [Z3.eval] using add_mul_sqrt_pos_of_branches (k := 3) (by decide) (by simpa [Z3.isPos] using h)

/-- `Z3.eval x = 0` iff `x = (0, 0)`. -/
lemma Z3.eval_eq_zero_iff (x : Z3) : x.eval = 0 ↔ x = (0, 0) := by
  have hp : Nat.Prime 3 := by decide
  simpa [Z3.eval, Prod.ext_iff] using add_mul_sqrt_eq_zero_iff hp x.1 x.2

/-- `Z3.eval` preserves addition. -/
lemma Z3.eval_add (x y : Z3) : (Z3.add x y).eval = x.eval + y.eval := by
  simp only [Z3.eval, Z3.add]; push_cast; ring

/-- `Z3.eval` preserves subtraction. -/
lemma Z3.eval_sub (x y : Z3) : (Z3.sub x y).eval = x.eval - y.eval := by
  simp only [Z3.eval, Z3.sub]; push_cast; ring

/-- `Z3.eval` preserves negation. -/
lemma Z3.eval_neg (x : Z3) : (Z3.neg x).eval = -x.eval := by
  simp only [Z3.eval, Z3.neg]; push_cast; ring

/-- `Z3.eval` preserves multiplication. -/
lemma Z3.eval_mul (x y : Z3) : (Z3.mul x y).eval = x.eval * y.eval := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Z3.eval, Z3.mul]; push_cast
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * h3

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
  have hpos : 0 < ((2 * x.1 + x.2 : ℤ) : ℝ) + (x.2 : ℝ) * Real.sqrt 5 :=
    add_mul_sqrt_pos_of_branches (k := 5) (by decide) (by simpa [ZPhi.isPos] using h)
  have heq : 2 * x.eval = ((2 * x.1 + x.2 : ℤ) : ℝ) + (x.2 : ℝ) * Real.sqrt 5 := by
    simp only [ZPhi.eval, phi]; push_cast; ring
  linarith

/-- `ZPhi.eval x = 0` iff `x = (0, 0)`. -/
lemma ZPhi.eval_eq_zero_iff (x : ZPhi) : x.eval = 0 ↔ x = (0, 0) := by
  have heq : 2 * x.eval = ((2 * x.1 + x.2 : ℤ) : ℝ) + (x.2 : ℝ) * Real.sqrt ((5 : ℕ) : ℝ) := by
    simp only [ZPhi.eval, phi, Nat.cast_ofNat]; push_cast; ring
  have hiff : x.eval = 0 ↔ 2 * x.eval = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hiff, heq, add_mul_sqrt_eq_zero_iff (by decide : Nat.Prime 5), Prod.ext_iff]
  omega

/-- `ZPhi.eval` preserves addition. -/
lemma ZPhi.eval_add (x y : ZPhi) : (ZPhi.add x y).eval = x.eval + y.eval := by
  simp only [ZPhi.eval, ZPhi.add]; push_cast; ring

/-- `ZPhi.eval` preserves subtraction. -/
lemma ZPhi.eval_sub (x y : ZPhi) : (ZPhi.sub x y).eval = x.eval - y.eval := by
  simp only [ZPhi.eval, ZPhi.sub]; push_cast; ring

/-- `ZPhi.eval` preserves negation. -/
lemma ZPhi.eval_neg (x : ZPhi) : (ZPhi.neg x).eval = -x.eval := by
  simp only [ZPhi.eval, ZPhi.neg]; push_cast; ring

/-- `ZPhi.eval` preserves multiplication. -/
lemma ZPhi.eval_mul (x y : ZPhi) : (ZPhi.mul x y).eval = x.eval * y.eval := by
  have hphi : phi ^ 2 = phi + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [phi]
    linear_combination h5 / 4
  simp only [ZPhi.eval, ZPhi.mul]; push_cast
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * hphi

-- ### Section 5: Ruling out 8 points for `seedSquare`, `seedRhombus`, `seedTriCenter`

/-- Construct equality `p = mkPt x y` from the two coordinates of `p`. -/
private lemma plane_eq_mkPt {p : Plane} {x y : ℝ}
    (hx : p.ofLp 0 = x) (hy : p.ofLp 1 = y) : p = mkPt x y := by
  ext i
  fin_cases i
  · simpa [mkPt] using hx
  · simpa [mkPt] using hy

/-- Squared distance from `p : Plane` to `mkPt a b`. -/
private lemma dist_sq_mkPt_right (p : Plane) (a b : ℝ) :
    dist p (mkPt a b) ^ 2 = (p.ofLp 0 - a) ^ 2 + (p.ofLp 1 - b) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [mkPt, Real.dist_eq]

/-- Injectivity of a 4-point seed from positivity of off-diagonal squared distances. -/
private lemma seed_injective_of_dist_sq_pos {seed : Fin 4 → Plane}
    (h : ∀ i j : Fin 4, i ≠ j → 0 < dist (seed i) (seed j) ^ 2) :
    Function.Injective seed := by
  intro i j hij
  by_contra hne
  have hpos := h i j hne
  rw [hij, dist_self] at hpos
  norm_num at hpos

/-- If every point of `A \ Q` (for an injective 4-point seed `Q ⊆ A`, `|A| = 8`) falls into one of
3 buckets with at most one point of `A \ Q` per bucket, we obtain a contradiction. -/
private lemma false_of_three_buckets {A : Finset Plane} {seed : Fin 4 → Plane}
    (hcard : A.card = 8) (hinj : Function.Injective seed) (hseed : ∀ i, seed i ∈ A)
    (P : Plane → Fin 3 → Prop)
    (hex : ∀ p ∈ A \ Finset.univ.image seed, ∃ b : Fin 3, P p b)
    (huniq : ∀ p ∈ A \ Finset.univ.image seed, ∀ q ∈ A \ Finset.univ.image seed,
      ∀ b : Fin 3, P p b → P q b → p = q) : False := by
  classical
  let Q : Finset Plane := Finset.univ.image seed
  have hQsub : Q ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hseed i
  have hQcard : Q.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsdiff_card : (A \ Q).card = 4 := by
    rw [Finset.card_sdiff_of_subset hQsub, hcard, hQcard]
  let f : Plane → Fin 3 := fun p =>
    if h : p ∈ A \ Q then Classical.choose (hex p h) else 0
  have hmaps : Set.MapsTo f ↑(A \ Q) ↑(Finset.univ : Finset (Fin 3)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hinjOn : Set.InjOn f ↑(A \ Q) := by
    intro p hp q hq hfpq
    simp only [Finset.mem_coe] at hp hq
    have hpP : P p (f p) := by
      simp only [f, hp, ↓reduceDIte]; exact Classical.choose_spec (hex p hp)
    have hqP : P q (f q) := by
      simp only [f, hq, ↓reduceDIte]; exact Classical.choose_spec (hex q hq)
    rw [hfpq] at hpP
    exact huniq p hp q hq (f q) hpP hqP
  have hle : (A \ Q).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_le_card_of_injOn f hmaps hinjOn
  rw [hsdiff_card, Finset.card_fin] at hle
  omega

/-- If two points of `A` both lie in a pair `{a, b}` with `dist a b ^ 2 > t`, then under
`HasThreeSqDists A s t` (`1 < s < t`) they must be equal. -/
private lemma eq_of_mem_pair_gt {A : Finset Plane} {s t : ℝ} (hs : 1 < s) (ht : s < t)
    (hdist : HasThreeSqDists A s t) {p q a b : Plane} (hpA : p ∈ A) (hqA : q ∈ A)
    (hp : p = a ∨ p = b) (hq : q = a ∨ q = b) (hab : t < dist a b ^ 2) : p = q := by
  by_contra hpq
  have hle : dist p q ^ 2 ≤ t := by
    rcases hdist p hpA q hqA hpq with h | h | h <;> linarith
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact hpq rfl
  · linarith
  · rw [dist_comm] at hle; linarith
  · exact hpq rfl

private def linScale (c : ℤ) (x : LinZ) : LinZ := (c * x.1, c * x.2)
private def quadScale (c : ℤ) (x : QuadZ) : QuadZ := (c * x.1, c * x.2.1, c * x.2.2)
private def linToQuad (x : LinZ) : QuadZ := (x.1, x.2, 0)

private lemma linEval_scale (c : ℤ) (x : LinZ) (u : ℝ) :
    linEval (linScale c x) u = (c : ℝ) * linEval x u := by
  simp only [linEval, linScale]; push_cast; ring

private lemma quadEval_scale (c : ℤ) (x : QuadZ) (u : ℝ) :
    quadEval (quadScale c x) u = (c : ℝ) * quadEval x u := by
  simp only [quadEval, quadScale]; push_cast; ring

private lemma quadEval_linToQuad (x : LinZ) (u : ℝ) :
    quadEval (linToQuad x) u = linEval x u := by
  simp only [quadEval, linEval, linToQuad]; push_cast; ring

/-- Distance-squared code `0 ↦ 1`, `1 ↦ s`, `2 ↦ s + u` as a linear polynomial in `u = t - s`. -/
private def distLin (sz : ℤ) (k : Fin 3) : LinZ :=
  match k.1 with
  | 0 => (1, 0)
  | 1 => (sz, 0)
  | _ => (sz, 1)

private lemma eval_distLin_0 (sz : ℤ) (u : ℝ) : linEval (distLin sz 0) u = 1 := by
  simp [distLin, linEval]

private lemma eval_distLin_1 (sz : ℤ) (u : ℝ) : linEval (distLin sz 1) u = (sz : ℝ) := by
  simp [distLin, linEval]

private lemma eval_distLin_2 (sz : ℤ) (u : ℝ) : linEval (distLin sz 2) u = (sz : ℝ) + u := by
  simp [distLin, linEval]

/-- Represent a distance squared in `{1, s, t}` by a `Fin 3` code into `distLin sz`. -/
private lemma exists_distCode {s t d : ℝ} {sz : ℤ} (hsz : (sz : ℝ) = s)
    (hd : d = 1 ∨ d = s ∨ d = t) :
    ∃ k : Fin 3, d = linEval (distLin sz k) (t - s) := by
  rcases hd with rfl | rfl | rfl
  · exact ⟨0, by simp [distLin, linEval]⟩
  · exact ⟨1, by simp [distLin, linEval, hsz]⟩
  · exact ⟨2, by simp [distLin, linEval, hsz]⟩

/-- Extract `Fin 3` distance codes for a point `p ∈ A \ image seed` against all 4 seed points. -/
private lemma exists_four_distCodes {A : Finset Plane} {seed : Fin 4 → Plane} {s t : ℝ} {sz : ℤ}
    (hsz : (sz : ℝ) = s) (hdist : HasThreeSqDists A s t) (hseed : ∀ i, seed i ∈ A)
    {p : Plane} (hp : p ∈ A \ Finset.univ.image seed) :
    ∃ k0 k1 k2 k3 : Fin 3,
      dist p (seed 0) ^ 2 = linEval (distLin sz k0) (t - s) ∧
      dist p (seed 1) ^ 2 = linEval (distLin sz k1) (t - s) ∧
      dist p (seed 2) ^ 2 = linEval (distLin sz k2) (t - s) ∧
      dist p (seed 3) ^ 2 = linEval (distLin sz k3) (t - s) := by
  have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
  have hpne : ∀ i : Fin 4, p ≠ seed i := fun i h =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
  obtain ⟨k0, h0⟩ := exists_distCode hsz (hdist p hpA (seed 0) (hseed 0) (hpne 0))
  obtain ⟨k1, h1⟩ := exists_distCode hsz (hdist p hpA (seed 1) (hseed 1) (hpne 1))
  obtain ⟨k2, h2⟩ := exists_distCode hsz (hdist p hpA (seed 2) (hseed 2) (hpne 2))
  obtain ⟨k3, h3⟩ := exists_distCode hsz (hdist p hpA (seed 3) (hseed 3) (hpne 3))
  exact ⟨k0, k1, k2, k3, h0, h1, h2, h3⟩

/-- Sufficient integer-sign certificate that a quadratic has no positive root `u > 0`. -/
private def quadNoPosRoot (q : QuadZ) : Bool :=
  decide ((0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ (0 < q.1 ∨ 0 < q.2.1 ∨ 0 < q.2.2)) ∨
          (q.1 ≤ 0 ∧ q.2.1 ≤ 0 ∧ q.2.2 ≤ 0 ∧ (q.1 < 0 ∨ q.2.1 < 0 ∨ q.2.2 < 0)))

/-- Sufficient integer certificate that `linEval l u = 0` and `quadEval q u = 0` have no common
positive root `u > 0`. -/
private def linQuadNoPosRoot (l : LinZ) (q : QuadZ) : Bool :=
  if l.2 = 0 then
    decide (l.1 ≠ 0) || quadNoPosRoot q
  else
    decide (0 ≤ l.1 * l.2 ∨ q.1 * l.2 * l.2 - q.2.1 * l.1 * l.2 + q.2.2 * l.1 * l.1 ≠ 0)

/-- Soundness of `linQuadNoPosRoot`: a certified `(l, q)` has no common root `u > 0`. -/
private lemma linQuadNoPosRoot_false {l : LinZ} {q : QuadZ} {u : ℝ} (hu : 0 < u)
    (hl : linEval l u = 0) (hq : quadEval q u = 0)
    (hcert : linQuadNoPosRoot l q = true) : False := by
  unfold linQuadNoPosRoot at hcert
  split_ifs at hcert with hl2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, quadNoPosRoot] at hcert
    rcases hcert with hl1 | (⟨h0, h1, h2, hpos⟩ | ⟨h0, h1, h2, hneg⟩)
    · have hl1' : (l.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl1
      simp only [linEval, hl2, Int.cast_zero, zero_mul, add_zero] at hl
      exact hl1' hl
    · have h0' : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast h0
      have h1' : (0 : ℝ) ≤ (q.2.1 : ℝ) := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ (q.2.2 : ℝ) := by exact_mod_cast h2
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadEval] at hq
      rcases hpos with h | h | h
      · have : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast h
        nlinarith
      · have : (0 : ℝ) < (q.2.1 : ℝ) := by exact_mod_cast h
        nlinarith
      · have : (0 : ℝ) < (q.2.2 : ℝ) := by exact_mod_cast h
        nlinarith
    · have h0' : (q.1 : ℝ) ≤ 0 := by exact_mod_cast h0
      have h1' : (q.2.1 : ℝ) ≤ 0 := by exact_mod_cast h1
      have h2' : (q.2.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadEval] at hq
      rcases hneg with h | h | h
      · have : (q.1 : ℝ) < 0 := by exact_mod_cast h
        nlinarith
      · have : (q.2.1 : ℝ) < 0 := by exact_mod_cast h
        nlinarith
      · have : (q.2.2 : ℝ) < 0 := by exact_mod_cast h
        nlinarith
  · simp only [decide_eq_true_eq] at hcert
    have hl2' : (l.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl2
    rcases hcert with hprod | hres
    · have hprod' : (0 : ℝ) ≤ (l.1 : ℝ) * (l.2 : ℝ) := by exact_mod_cast hprod
      have hl2sq : (0 : ℝ) < (l.2 : ℝ) ^ 2 := sq_pos_of_ne_zero hl2'
      simp only [linEval] at hl
      have heq : (l.1 : ℝ) * (l.2 : ℝ) = -(l.2 : ℝ) ^ 2 * u := by linear_combination (l.2 : ℝ) * hl
      nlinarith
    · have hres' : ((q.1 * l.2 * l.2 - q.2.1 * l.1 * l.2 + q.2.2 * l.1 * l.1 : ℤ) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr hres
      have hzero : ((q.1 * l.2 * l.2 - q.2.1 * l.1 * l.2 + q.2.2 * l.1 * l.1 : ℤ) : ℝ) = 0 := by
        simp only [linEval] at hl
        simp only [quadEval] at hq
        push_cast
        linear_combination (l.2 : ℝ) ^ 2 * hq +
          ((q.2.2 : ℝ) * ((l.1 : ℝ) - (l.2 : ℝ) * u) - (q.2.1 : ℝ) * (l.2 : ℝ)) * hl
      exact hres' hzero

/-- Exact coordinate recovery and linear/quadratic relations relative to `seedSquare`. -/
private lemma seedSquare_relations (p : Plane) :
    let d0 := dist p (seedSquare 0) ^ 2
    let d1 := dist p (seedSquare 1) ^ 2
    let d2 := dist p (seedSquare 2) ^ 2
    let d3 := dist p (seedSquare 3) ^ 2
    p.ofLp 0 = (d0 - d1 + 1) / 2 ∧
    p.ofLp 1 = (d0 - d2 + 1) / 2 ∧
    (d0 + d3) - (d1 + d2) = 0 ∧
    4 * d0 - (d0 - d1 + 1) ^ 2 - (d0 - d2 + 1) ^ 2 = 0 := by
  dsimp only [seedSquare]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  refine ⟨by ring, by ring, by ring, by ring⟩

private def sqLin (k0 k1 k2 k3 : Fin 3) : LinZ :=
  linSub (linAdd (distLin 2 k0) (distLin 2 k3)) (linAdd (distLin 2 k1) (distLin 2 k2))

private def sqQuad (k0 k1 k2 : Fin 3) : QuadZ :=
  let d0 := distLin 2 k0
  let dx := linAdd (linSub d0 (distLin 2 k1)) (1, 0)
  let dy := linAdd (linSub d0 (distLin 2 k2)) (1, 0)
  quadSub (quadSub (linToQuad (linScale 4 d0)) (linMul dx dx)) (linMul dy dy)

private def sqSurvive (k0 k1 k2 k3 : Fin 3) : Bool :=
  decide (
    (k0 = 0 ∧ k1 = 0 ∧ k2 = 2 ∧ k3 = 2) ∨ (k0 = 2 ∧ k1 = 2 ∧ k2 = 0 ∧ k3 = 0) ∨
    (k0 = 0 ∧ k1 = 2 ∧ k2 = 0 ∧ k3 = 2) ∨ (k0 = 2 ∧ k1 = 0 ∧ k2 = 2 ∧ k3 = 0) ∨
    (k0 = 1 ∧ k1 = 1 ∧ k2 = 2 ∧ k3 = 2) ∨ (k0 = 2 ∧ k1 = 2 ∧ k2 = 1 ∧ k3 = 1) ∨
    (k0 = 1 ∧ k1 = 2 ∧ k2 = 1 ∧ k3 = 2) ∨ (k0 = 2 ∧ k1 = 1 ∧ k2 = 2 ∧ k3 = 1))

/-- Exhaustive 81-tuple filter for `seedSquare` over `ℤ`: only 8 tuples survive for `u = t - 2 > 0`. -/
private lemma sqFilter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadNoPosRoot (sqLin k0 k1 k2 k3) (sqQuad k0 k1 k2) = true ∨
        sqSurvive k0 k1 k2 k3 = true := by
  decide

/-- No 8-point set with squared distances in `{1, 2, t}` (`t > 2`) contains `seedSquare`. -/
lemma no_eight_of_square {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 2 < t)
    (hdist : HasThreeSqDists A 2 t) (hseed : ∀ i, seedSquare i ∈ A) : False := by
  have hinj : Function.Injective seedSquare :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedSquare_dist_sq i j hij]; split_ifs <;> norm_num
  set u : ℝ := t - 2
  have hu : 0 < u := by linarith
  let P : Plane → Fin 3 → Prop := fun p b =>
    match b.1 with
    | 0 => (u ^ 2 = 3 ∧ (p = mkPt (1 / 2) ((2 - t) / 2) ∨ p = mkPt (1 / 2) (t / 2))) ∨
           (u ^ 2 = 2 * u + 6 ∧ (p = mkPt (1 / 2) ((3 - t) / 2) ∨ p = mkPt (1 / 2) ((t - 1) / 2)))
    | 1 => (u ^ 2 = 3 ∧ (p = mkPt ((2 - t) / 2) (1 / 2) ∨ p = mkPt (t / 2) (1 / 2))) ∨
           (u ^ 2 = 2 * u + 6 ∧ (p = mkPt ((3 - t) / 2) (1 / 2) ∨ p = mkPt ((t - 1) / 2) (1 / 2)))
    | _ => False
  refine false_of_three_buckets hcard hinj hseed P ?_ ?_
  · intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3⟩ :=
      exists_four_distCodes (sz := 2) (by norm_num) hdist hseed hp
    obtain ⟨hx, hy, hlin, hquad⟩ := seedSquare_relations p
    have hlin_eval : linEval (sqLin k0 k1 k2 k3) u = 0 := by
      simp only [sqLin, linEval_sub, linEval_add]
      rw [← h0, ← h1, ← h2, ← h3]; exact hlin
    have hquad_eval : quadEval (sqQuad k0 k1 k2) u = 0 := by
      simp only [sqQuad, quadEval_sub, quadEval_linToQuad, linEval_scale, quadEval_mul,
        linEval_add, linEval_sub]
      rw [← h0, ← h1, ← h2]
      simpa [linEval, sq] using hquad
    rcases sqFilter_decide k0 k1 k2 k3 with hno | hsurv
    · exact absurd (linQuadNoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · simp only [sqSurvive, decide_eq_true_eq] at hsurv
      rcases hsurv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨0, Or.inl ⟨?_, Or.inl (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (3, 0, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_0] at h0 h1; linarith
        · rw [eval_distLin_0] at h0; rw [eval_distLin_2] at h2; push_cast at h2; linarith
      · refine ⟨0, Or.inl ⟨?_, Or.inr (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (3, 0, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_2] at h0 h1; push_cast at h0 h1; linarith
        · rw [eval_distLin_2] at h0; rw [eval_distLin_0] at h2; push_cast at h0; linarith
      · refine ⟨1, Or.inl ⟨?_, Or.inl (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (3, 0, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_0] at h0; rw [eval_distLin_2] at h1; push_cast at h1; linarith
        · rw [eval_distLin_0] at h0 h2; linarith
      · refine ⟨1, Or.inl ⟨?_, Or.inr (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (3, 0, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_2] at h0; rw [eval_distLin_0] at h1; push_cast at h0; linarith
        · rw [eval_distLin_2] at h0 h2; push_cast at h0 h2; linarith
      · refine ⟨0, Or.inr ⟨?_, Or.inl (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (6, 2, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_1] at h0 h1; push_cast at h0 h1; linarith
        · rw [eval_distLin_1] at h0; rw [eval_distLin_2] at h2; push_cast at h0 h2; linarith
      · refine ⟨0, Or.inr ⟨?_, Or.inr (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (6, 2, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_2] at h0 h1; push_cast at h0 h1; linarith
        · rw [eval_distLin_2] at h0; rw [eval_distLin_1] at h2; push_cast at h0 h2; linarith
      · refine ⟨1, Or.inr ⟨?_, Or.inl (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (6, 2, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_1] at h0; rw [eval_distLin_2] at h1; push_cast at h0 h1; linarith
        · rw [eval_distLin_1] at h0 h2; push_cast at h0 h2; linarith
      · refine ⟨1, Or.inr ⟨?_, Or.inr (plane_eq_mkPt ?_ ?_)⟩⟩
        · change quadEval (6, 2, -1) u = 0 at hquad_eval; dsimp only [quadEval] at hquad_eval; push_cast at hquad_eval; linarith
        · rw [eval_distLin_2] at h0; rw [eval_distLin_1] at h1; push_cast at h0 h1; linarith
        · rw [eval_distLin_2] at h0 h2; push_cast at h0 h2; linarith
  · intro p hp q hq b hpP hqP
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
    have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
    fin_cases b
    · rcases hpP with ⟨hu1, hp1⟩ | ⟨hu1, hp1⟩ <;> rcases hqP with ⟨hu2, hq2⟩ | ⟨hu2, hq2⟩
      · exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq2 (by
          rw [dist_mkPt_sq]; nlinarith only [hu1, ht])
      · linarith only [hu1, hu2, hu]
      · linarith only [hu1, hu2, hu]
      · exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq2 (by
          rw [dist_mkPt_sq]; nlinarith only [hu1, ht])
    · rcases hpP with ⟨hu1, hp1⟩ | ⟨hu1, hp1⟩ <;> rcases hqP with ⟨hu2, hq2⟩ | ⟨hu2, hq2⟩
      · exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq2 (by
          rw [dist_mkPt_sq]; nlinarith only [hu1, ht])
      · linarith only [hu1, hu2, hu]
      · linarith only [hu1, hu2, hu]
      · exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq2 (by
          rw [dist_mkPt_sq]; nlinarith only [hu1, ht])
    · exact False.elim hpP

/-- Exact coordinate recovery and linear/quadratic relations relative to `seedRhombus`. -/
private lemma seedRhombus_relations (p : Plane) :
    let d0 := dist p (seedRhombus 0) ^ 2
    let d1 := dist p (seedRhombus 1) ^ 2
    let d2 := dist p (seedRhombus 2) ^ 2
    let d3 := dist p (seedRhombus 3) ^ 2
    p.ofLp 0 = (d0 - d1 + 1) / 2 ∧
    2 * Real.sqrt 3 * p.ofLp 1 = d3 - d2 ∧
    (d2 + d3) - (d0 + d1) - 1 = 0 ∧
    12 * d0 - 3 * (d0 - d1 + 1) ^ 2 - (d3 - d2) ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [seedRhombus]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  refine ⟨by ring, by ring, by linear_combination h3 / 2, by
    linear_combination -4 * (p.ofLp 1) ^ 2 * h3⟩

private def rhombLin (k0 k1 k2 k3 : Fin 3) : LinZ :=
  linSub (linSub (linAdd (distLin 3 k2) (distLin 3 k3))
    (linAdd (distLin 3 k0) (distLin 3 k1))) (1, 0)

private def rhombQuad (k0 k1 k2 k3 : Fin 3) : QuadZ :=
  let d0 := distLin 3 k0
  let dx := linAdd (linSub d0 (distLin 3 k1)) (1, 0)
  let dy := linSub (distLin 3 k3) (distLin 3 k2)
  quadSub (quadSub (linToQuad (linScale 12 d0)) (quadScale 3 (linMul dx dx))) (linMul dy dy)

private def rhombSurvive (k0 k1 k2 k3 : Fin 3) : Bool :=
  decide (
    (k0 = 0 ∧ k1 = 2 ∧ k2 = 1 ∧ k3 = 1) ∨ (k0 = 2 ∧ k1 = 0 ∧ k2 = 1 ∧ k3 = 1) ∨
    (k0 = 0 ∧ k1 = 1 ∧ k2 = 0 ∧ k3 = 2) ∨ (k0 = 1 ∧ k1 = 0 ∧ k2 = 2 ∧ k3 = 0) ∨
    (k0 = 0 ∧ k1 = 1 ∧ k2 = 2 ∧ k3 = 0) ∨ (k0 = 1 ∧ k1 = 0 ∧ k2 = 0 ∧ k3 = 2))

/-- Exhaustive 81-tuple filter for `seedRhombus` over `ℤ`: only 6 tuples survive for `u = t - 3 > 0`. -/
private lemma rhombFilter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadNoPosRoot (rhombLin k0 k1 k2 k3) (rhombQuad k0 k1 k2 k3) = true ∨
        rhombSurvive k0 k1 k2 k3 = true := by
  decide

/-- Solve `2 * √3 * y = 0` for `y`. -/
private lemma eq_zero_of_sqrt3_mul {y : ℝ} (h : 2 * Real.sqrt 3 * y = 0) : y = 0 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith only [h, hs]

/-- Solve `2 * √3 * y = 3` for `y`. -/
private lemma eq_half_sqrt3_of_mul {y : ℝ} (h : 2 * Real.sqrt 3 * y = 3) :
    y = Real.sqrt 3 / 2 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [h, hs, h3]

/-- Solve `2 * √3 * y = -3` for `y`. -/
private lemma eq_neg_half_sqrt3_of_mul {y : ℝ} (h : 2 * Real.sqrt 3 * y = -3) :
    y = -Real.sqrt 3 / 2 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [h, hs, h3]

/-- No 8-point set with squared distances in `{1, 3, t}` (`t > 3`) contains `seedRhombus`. -/
lemma no_eight_of_rhombus {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 3 < t)
    (hdist : HasThreeSqDists A 3 t) (hseed : ∀ i, seedRhombus i ∈ A) : False := by
  have hinj : Function.Injective seedRhombus :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedRhombus_dist_sq i j hij]; split_ifs <;> norm_num
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set u : ℝ := t - 3
  have hu : 0 < u := by linarith
  let P : Plane → Fin 3 → Prop := fun p b =>
    match b.1 with
    | 0 => t = 4 ∧ (p = mkPt (-1) 0 ∨ p = mkPt 2 0)
    | 1 => t = 4 ∧ (p = mkPt (-1 / 2) (Real.sqrt 3 / 2) ∨ p = mkPt (3 / 2) (-Real.sqrt 3 / 2))
    | _ => t = 4 ∧ (p = mkPt (-1 / 2) (-Real.sqrt 3 / 2) ∨ p = mkPt (3 / 2) (Real.sqrt 3 / 2))
  refine false_of_three_buckets hcard hinj hseed P ?_ ?_
  · intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3d⟩ :=
      exists_four_distCodes (sz := 3) (by norm_num) hdist hseed hp
    obtain ⟨hx, hy, hlin, hquad⟩ := seedRhombus_relations p
    have hlin_eval : linEval (rhombLin k0 k1 k2 k3) u = 0 := by
      simp only [rhombLin, linEval_sub, linEval_add]
      rw [← h0, ← h1, ← h2, ← h3d]; simpa [linEval] using hlin
    have hquad_eval : quadEval (rhombQuad k0 k1 k2 k3) u = 0 := by
      simp only [rhombQuad, quadEval_sub, quadEval_linToQuad, linEval_scale, quadEval_scale,
        quadEval_mul, linEval_add, linEval_sub]
      rw [← h0, ← h1, ← h2, ← h3d]
      simpa [linEval, sq] using hquad
    rcases rhombFilter_decide k0 k1 k2 k3 with hno | hsurv
    · exact absurd (linQuadNoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · simp only [rhombSurvive, decide_eq_true_eq] at hsurv
      rcases hsurv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have ht4 : t = 4 := by
          change linEval (1, -1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨0, ht4, Or.inl (plane_eq_mkPt ?_ (eq_zero_of_sqrt3_mul ?_))⟩
        · rw [eval_distLin_0] at h0; rw [eval_distLin_2] at h1; push_cast at h1; linarith only [hx, h0, h1, ht4]
        · rw [eval_distLin_1] at h2 h3d; push_cast at h2 h3d; linarith only [hy, h2, h3d]
      · have ht4 : t = 4 := by
          change linEval (1, -1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨0, ht4, Or.inr (plane_eq_mkPt ?_ (eq_zero_of_sqrt3_mul ?_))⟩
        · rw [eval_distLin_2] at h0; rw [eval_distLin_0] at h1; push_cast at h0; linarith only [hx, h0, h1, ht4]
        · rw [eval_distLin_1] at h2 h3d; push_cast at h2 h3d; linarith only [hy, h2, h3d]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨1, ht4, Or.inl (plane_eq_mkPt ?_ (eq_half_sqrt3_of_mul ?_))⟩
        · rw [eval_distLin_0] at h0; rw [eval_distLin_1] at h1; push_cast at h1; linarith only [hx, h0, h1]
        · rw [eval_distLin_0] at h2; rw [eval_distLin_2] at h3d; push_cast at h3d; linarith only [hy, h2, h3d, ht4]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨1, ht4, Or.inr (plane_eq_mkPt ?_ (eq_neg_half_sqrt3_of_mul ?_))⟩
        · rw [eval_distLin_1] at h0; rw [eval_distLin_0] at h1; push_cast at h0; linarith only [hx, h0, h1]
        · rw [eval_distLin_2] at h2; rw [eval_distLin_0] at h3d; push_cast at h2; linarith only [hy, h2, h3d, ht4]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨2, ht4, Or.inl (plane_eq_mkPt ?_ (eq_neg_half_sqrt3_of_mul ?_))⟩
        · rw [eval_distLin_0] at h0; rw [eval_distLin_1] at h1; push_cast at h1; linarith only [hx, h0, h1]
        · rw [eval_distLin_2] at h2; rw [eval_distLin_0] at h3d; push_cast at h2; linarith only [hy, h2, h3d, ht4]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨2, ht4, Or.inr (plane_eq_mkPt ?_ (eq_half_sqrt3_of_mul ?_))⟩
        · rw [eval_distLin_1] at h0; rw [eval_distLin_0] at h1; push_cast at h0; linarith only [hx, h0, h1]
        · rw [eval_distLin_0] at h2; rw [eval_distLin_2] at h3d; push_cast at h3d; linarith only [hy, h2, h3d, ht4]
  · intro p hp q hq b hpP hqP
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
    have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
    fin_cases b
    · rcases hpP with ⟨ht4, hp1⟩; rcases hqP with ⟨_, hq1⟩
      exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq1 (by
        rw [dist_mkPt_sq, ht4]; norm_num)
    · rcases hpP with ⟨ht4, hp1⟩; rcases hqP with ⟨_, hq1⟩
      exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq1 (by
        rw [dist_mkPt_sq, ht4]; nlinarith only [h3])
    · rcases hpP with ⟨ht4, hp1⟩; rcases hqP with ⟨_, hq1⟩
      exact eq_of_mem_pair_gt (by norm_num) ht hdist hpA hqA hp1 hq1 (by
        rw [dist_mkPt_sq, ht4]; nlinarith only [h3])

/-- Exact coordinate recovery and linear/quadratic relations relative to `seedTriCenter`. -/
private lemma seedTriCenter_relations (p : Plane) :
    let d0 := dist p (seedTriCenter 0) ^ 2
    let d1 := dist p (seedTriCenter 1) ^ 2
    let d2 := dist p (seedTriCenter 2) ^ 2
    let d3 := dist p (seedTriCenter 3) ^ 2
    p.ofLp 0 = (d0 - d1 + 1) / 2 ∧
    2 * Real.sqrt 3 * p.ofLp 1 = d3 - d2 ∧
    (d1 + d2 + d3) - 3 * d0 - 3 = 0 ∧
    12 * d0 - 3 * (d0 - d1 + 1) ^ 2 - (d3 - d2) ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [seedTriCenter]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  refine ⟨by ring, by ring, by linear_combination h3 / 2, by
    linear_combination -4 * (p.ofLp 1) ^ 2 * h3⟩

private def triCLin (k0 k1 k2 k3 : Fin 3) : LinZ :=
  linSub (linSub (linAdd (linAdd (distLin 3 k1) (distLin 3 k2)) (distLin 3 k3))
    (linScale 3 (distLin 3 k0))) (3, 0)

private def triCSurvive (k0 k1 k2 k3 : Fin 3) : Bool :=
  decide (
    (k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ k3 = 2) ∨
    (k0 = 0 ∧ k1 = 0 ∧ k2 = 2 ∧ k3 = 0) ∨
    (k0 = 0 ∧ k1 = 2 ∧ k2 = 0 ∧ k3 = 0))

/-- Exhaustive 81-tuple filter for `seedTriCenter` over `ℤ`: only 3 tuples survive for `u = t - 3 > 0`. -/
private lemma triCFilter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadNoPosRoot (triCLin k0 k1 k2 k3) (rhombQuad k0 k1 k2 k3) = true ∨
        triCSurvive k0 k1 k2 k3 = true := by
  decide

/-- No 8-point set with squared distances in `{1, 3, t}` (`t > 3`) contains `seedTriCenter`. -/
lemma no_eight_of_triCenter {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : 3 < t)
    (hdist : HasThreeSqDists A 3 t) (hseed : ∀ i, seedTriCenter i ∈ A) : False := by
  have hinj : Function.Injective seedTriCenter :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedTriCenter_dist_sq i j hij]; split_ifs <;> norm_num
  set u : ℝ := t - 3
  have hu : 0 < u := by linarith
  let P : Plane → Fin 3 → Prop := fun p b =>
    match b.1 with
    | 0 => p = mkPt (1 / 2) (Real.sqrt 3 / 2)
    | 1 => p = mkPt (1 / 2) (-Real.sqrt 3 / 2)
    | _ => p = mkPt (-1) 0
  refine false_of_three_buckets hcard hinj hseed P ?_ ?_
  · intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3d⟩ :=
      exists_four_distCodes (sz := 3) (by norm_num) hdist hseed hp
    obtain ⟨hx, hy, hlin, hquad⟩ := seedTriCenter_relations p
    have hlin_eval : linEval (triCLin k0 k1 k2 k3) u = 0 := by
      simp only [triCLin, linEval_sub, linEval_add, linEval_scale]
      rw [← h0, ← h1, ← h2, ← h3d]; simpa [linEval] using hlin
    have hquad_eval : quadEval (rhombQuad k0 k1 k2 k3) u = 0 := by
      simp only [rhombQuad, quadEval_sub, quadEval_linToQuad, linEval_scale, quadEval_scale,
        quadEval_mul, linEval_add, linEval_sub]
      rw [← h0, ← h1, ← h2, ← h3d]
      simpa [linEval, sq] using hquad
    rcases triCFilter_decide k0 k1 k2 k3 with hno | hsurv
    · exact absurd (linQuadNoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · simp only [triCSurvive, decide_eq_true_eq] at hsurv
      rcases hsurv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨0, plane_eq_mkPt ?_ (eq_half_sqrt3_of_mul ?_)⟩
        · rw [eval_distLin_0] at h0 h1; linarith only [hx, h0, h1]
        · rw [eval_distLin_0] at h2; rw [eval_distLin_2] at h3d; push_cast at h3d; linarith only [hy, h2, h3d, ht4]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨1, plane_eq_mkPt ?_ (eq_neg_half_sqrt3_of_mul ?_)⟩
        · rw [eval_distLin_0] at h0 h1; linarith only [hx, h0, h1]
        · rw [eval_distLin_2] at h2; rw [eval_distLin_0] at h3d; push_cast at h2; linarith only [hy, h2, h3d, ht4]
      · have ht4 : t = 4 := by
          change linEval (-1, 1) u = 0 at hlin_eval; dsimp only [linEval] at hlin_eval; push_cast at hlin_eval; linarith
        refine ⟨2, plane_eq_mkPt ?_ (eq_zero_of_sqrt3_mul ?_)⟩
        · rw [eval_distLin_0] at h0; rw [eval_distLin_2] at h1; push_cast at h1; linarith only [hx, h0, h1, ht4]
        · rw [eval_distLin_0] at h2 h3d; linarith only [hy, h2, h3d]
  · intro p _ q _ b hpP hqP
    fin_cases b <;> exact hpP.trans hqP.symm

-- ### Section 6: Ruling out 8 points for `seedPent4`, `seedKite`, `seedCompP3` and main theorem

/-- Linear polynomial `a + b * u` with coefficients in `ℤ[φ]`. -/
private abbrev LinPhi := ZPhi × ZPhi
/-- Quadratic polynomial `a + b * u + c * u^2` with coefficients in `ℤ[φ]`. -/
private abbrev QuadPhi := ZPhi × ZPhi × ZPhi

private def linPhiAdd (x y : LinPhi) : LinPhi := (ZPhi.add x.1 y.1, ZPhi.add x.2 y.2)
private def linPhiSub (x y : LinPhi) : LinPhi := (ZPhi.sub x.1 y.1, ZPhi.sub x.2 y.2)
private def linPhiScale (c : ZPhi) (x : LinPhi) : LinPhi := (ZPhi.mul c x.1, ZPhi.mul c x.2)
private def linPhiMul (x y : LinPhi) : QuadPhi :=
  (ZPhi.mul x.1 y.1, ZPhi.add (ZPhi.mul x.1 y.2) (ZPhi.mul x.2 y.1), ZPhi.mul x.2 y.2)
private def quadPhiAdd (x y : QuadPhi) : QuadPhi :=
  (ZPhi.add x.1 y.1, ZPhi.add x.2.1 y.2.1, ZPhi.add x.2.2 y.2.2)
private def quadPhiSub (x y : QuadPhi) : QuadPhi :=
  (ZPhi.sub x.1 y.1, ZPhi.sub x.2.1 y.2.1, ZPhi.sub x.2.2 y.2.2)
private def quadPhiScale (c : ZPhi) (x : QuadPhi) : QuadPhi :=
  (ZPhi.mul c x.1, ZPhi.mul c x.2.1, ZPhi.mul c x.2.2)
private def linPhiToQuad (x : LinPhi) : QuadPhi := (x.1, x.2, (0, 0))

private noncomputable def linPhiEval (x : LinPhi) (u : ℝ) : ℝ :=
  x.1.eval + x.2.eval * u
private noncomputable def quadPhiEval (x : QuadPhi) (u : ℝ) : ℝ :=
  x.1.eval + x.2.1.eval * u + x.2.2.eval * u ^ 2

private lemma linPhiEval_add (x y : LinPhi) (u : ℝ) :
    linPhiEval (linPhiAdd x y) u = linPhiEval x u + linPhiEval y u := by
  simp only [linPhiEval, linPhiAdd, ZPhi.eval_add]; ring

private lemma linPhiEval_sub (x y : LinPhi) (u : ℝ) :
    linPhiEval (linPhiSub x y) u = linPhiEval x u - linPhiEval y u := by
  simp only [linPhiEval, linPhiSub, ZPhi.eval_sub]; ring

private lemma linPhiEval_scale (c : ZPhi) (x : LinPhi) (u : ℝ) :
    linPhiEval (linPhiScale c x) u = c.eval * linPhiEval x u := by
  simp only [linPhiEval, linPhiScale, ZPhi.eval_mul]; ring

private lemma quadPhiEval_mul (x y : LinPhi) (u : ℝ) :
    quadPhiEval (linPhiMul x y) u = linPhiEval x u * linPhiEval y u := by
  simp only [quadPhiEval, linPhiEval, linPhiMul, ZPhi.eval_add, ZPhi.eval_mul]; ring

private lemma quadPhiEval_add (x y : QuadPhi) (u : ℝ) :
    quadPhiEval (quadPhiAdd x y) u = quadPhiEval x u + quadPhiEval y u := by
  simp only [quadPhiEval, quadPhiAdd, ZPhi.eval_add]; ring

private lemma quadPhiEval_sub (x y : QuadPhi) (u : ℝ) :
    quadPhiEval (quadPhiSub x y) u = quadPhiEval x u - quadPhiEval y u := by
  simp only [quadPhiEval, quadPhiSub, ZPhi.eval_sub]; ring

private lemma quadPhiEval_scale (c : ZPhi) (x : QuadPhi) (u : ℝ) :
    quadPhiEval (quadPhiScale c x) u = c.eval * quadPhiEval x u := by
  simp only [quadPhiEval, quadPhiScale, ZPhi.eval_mul]; ring

private lemma quadPhiEval_linToQuad (x : LinPhi) (u : ℝ) :
    quadPhiEval (linPhiToQuad x) u = linPhiEval x u := by
  simp only [quadPhiEval, linPhiEval, linPhiToQuad, ZPhi.eval]; push_cast; ring

/-- Distance-squared code `0 ↦ 1`, `1 ↦ φ² = 1 + φ`, `2 ↦ 1 + φ + u` over `ℤ[φ]`. -/
private def distLinPhi (k : Fin 3) : LinPhi :=
  match k.1 with
  | 0 => ((1, 0), (0, 0))
  | 1 => ((1, 1), (0, 0))
  | _ => ((1, 1), (1, 0))

/-- Represent a distance squared in `{1, φ², t}` by a `Fin 3` code into `distLinPhi`. -/
private lemma exists_distCode_phi {t d : ℝ}
    (hd : d = 1 ∨ d = phi ^ 2 ∨ d = t) :
    ∃ k : Fin 3, d = linPhiEval (distLinPhi k) (t - phi ^ 2) := by
  have hphi : phi ^ 2 = 1 + phi := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [phi]; linear_combination h5 / 4
  rcases hd with rfl | rfl | rfl
  · exact ⟨0, by simp [distLinPhi, linPhiEval, ZPhi.eval]⟩
  · exact ⟨1, by simp [distLinPhi, linPhiEval, ZPhi.eval, hphi]⟩
  · exact ⟨2, by simp [distLinPhi, linPhiEval, ZPhi.eval, hphi]⟩

/-- Extract `Fin 3` distance codes over `ℤ[φ]` for `p ∈ A \ image seed` against all 4 seed points. -/
private lemma exists_four_distCodes_phi {A : Finset Plane} {seed : Fin 4 → Plane} {t : ℝ}
    (hdist : HasThreeSqDists A (phi ^ 2) t) (hseed : ∀ i, seed i ∈ A)
    {p : Plane} (hp : p ∈ A \ Finset.univ.image seed) :
    ∃ k0 k1 k2 k3 : Fin 3,
      dist p (seed 0) ^ 2 = linPhiEval (distLinPhi k0) (t - phi ^ 2) ∧
      dist p (seed 1) ^ 2 = linPhiEval (distLinPhi k1) (t - phi ^ 2) ∧
      dist p (seed 2) ^ 2 = linPhiEval (distLinPhi k2) (t - phi ^ 2) ∧
      dist p (seed 3) ^ 2 = linPhiEval (distLinPhi k3) (t - phi ^ 2) := by
  have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
  have hpne : ∀ i : Fin 4, p ≠ seed i := fun i h =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
  obtain ⟨k0, h0⟩ := exists_distCode_phi (hdist p hpA (seed 0) (hseed 0) (hpne 0))
  obtain ⟨k1, h1⟩ := exists_distCode_phi (hdist p hpA (seed 1) (hseed 1) (hpne 1))
  obtain ⟨k2, h2⟩ := exists_distCode_phi (hdist p hpA (seed 2) (hseed 2) (hpne 2))
  obtain ⟨k3, h3⟩ := exists_distCode_phi (hdist p hpA (seed 3) (hseed 3) (hpne 3))
  exact ⟨k0, k1, k2, k3, h0, h1, h2, h3⟩

/-- Nonnegativity certificate in `ℤ[φ]`: `x = 0` or `x.isPos`. -/
private def zphiNonneg (x : ZPhi) : Bool :=
  decide (x = (0, 0)) || x.isPos

/-- Soundness of `zphiNonneg`. -/
private lemma zphi_eval_nonneg_of_nonneg {x : ZPhi} (h : zphiNonneg x = true) : 0 ≤ x.eval := by
  simp only [zphiNonneg, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | hpos
  · simp [ZPhi.eval]
  · exact (ZPhi.eval_pos_of_isPos hpos).le

/-- Sufficient `ℤ[φ]` sign certificate that a quadratic has no positive root `u > 0`. -/
private def quadPhiNoPosRoot (q : QuadPhi) : Bool :=
  (zphiNonneg q.1 && zphiNonneg q.2.1 && zphiNonneg q.2.2 &&
    (q.1.isPos || q.2.1.isPos || q.2.2.isPos)) ||
  (zphiNonneg (ZPhi.neg q.1) && zphiNonneg (ZPhi.neg q.2.1) && zphiNonneg (ZPhi.neg q.2.2) &&
    ((ZPhi.neg q.1).isPos || (ZPhi.neg q.2.1).isPos || (ZPhi.neg q.2.2).isPos))

/-- Sufficient `ℤ[φ]` certificate that `linPhiEval l u = 0` and `quadPhiEval q u = 0` have no
common positive root `u > 0`. -/
private def linQuadPhiNoPosRoot (l : LinPhi) (q : QuadPhi) : Bool :=
  if l.2 = (0, 0) then
    decide (l.1 ≠ (0, 0)) || quadPhiNoPosRoot q
  else
    zphiNonneg (ZPhi.mul l.1 l.2) ||
      decide (ZPhi.add (ZPhi.sub (ZPhi.mul q.1 (ZPhi.mul l.2 l.2))
        (ZPhi.mul q.2.1 (ZPhi.mul l.1 l.2)))
        (ZPhi.mul q.2.2 (ZPhi.mul l.1 l.1)) ≠ (0, 0))

/-- Soundness of `linQuadPhiNoPosRoot`. -/
private lemma linQuadPhiNoPosRoot_false {l : LinPhi} {q : QuadPhi} {u : ℝ} (hu : 0 < u)
    (hl : linPhiEval l u = 0) (hq : quadPhiEval q u = 0)
    (hcert : linQuadPhiNoPosRoot l q = true) : False := by
  unfold linQuadPhiNoPosRoot at hcert
  split_ifs at hcert with hl2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, quadPhiNoPosRoot, Bool.and_eq_true] at hcert
    rcases hcert with hl1 | (⟨⟨⟨h0, h1⟩, h2⟩, hpos⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, hneg⟩)
    · have hl1' : l.1.eval ≠ 0 := mt (ZPhi.eval_eq_zero_iff l.1).mp hl1
      have hl2' : l.2.eval = 0 := (ZPhi.eval_eq_zero_iff l.2).mpr hl2
      simp only [linPhiEval, hl2', zero_mul, add_zero] at hl
      exact hl1' hl
    · have h0' : 0 ≤ q.1.eval := zphi_eval_nonneg_of_nonneg h0
      have h1' : 0 ≤ q.2.1.eval := zphi_eval_nonneg_of_nonneg h1
      have h2' : 0 ≤ q.2.2.eval := zphi_eval_nonneg_of_nonneg h2
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadPhiEval] at hq
      rcases hpos with (h | h) | h
      · have := ZPhi.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := ZPhi.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := ZPhi.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
    · have h0' : q.1.eval ≤ 0 := by
        have := zphi_eval_nonneg_of_nonneg h0; rw [ZPhi.eval_neg] at this; linarith
      have h1' : q.2.1.eval ≤ 0 := by
        have := zphi_eval_nonneg_of_nonneg h1; rw [ZPhi.eval_neg] at this; linarith
      have h2' : q.2.2.eval ≤ 0 := by
        have := zphi_eval_nonneg_of_nonneg h2; rw [ZPhi.eval_neg] at this; linarith
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadPhiEval] at hq
      rcases hneg with (h | h) | h
      · have := ZPhi.eval_pos_of_isPos h; rw [ZPhi.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := ZPhi.eval_pos_of_isPos h; rw [ZPhi.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := ZPhi.eval_pos_of_isPos h; rw [ZPhi.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
    have hl2' : l.2.eval ≠ 0 := mt (ZPhi.eval_eq_zero_iff l.2).mp hl2
    rcases hcert with hprod | hres
    · have hprod' : 0 ≤ l.1.eval * l.2.eval := by
        simpa [ZPhi.eval_mul] using zphi_eval_nonneg_of_nonneg hprod
      have hl2sq : 0 < l.2.eval ^ 2 := sq_pos_of_ne_zero hl2'
      simp only [linPhiEval] at hl
      have heq : l.1.eval * l.2.eval = -l.2.eval ^ 2 * u := by linear_combination l.2.eval * hl
      nlinarith only [hprod', hl2sq, hu, heq]
    · have hres' := mt (ZPhi.eval_eq_zero_iff _).mp hres
      have hzero : (ZPhi.add (ZPhi.sub (ZPhi.mul q.1 (ZPhi.mul l.2 l.2))
          (ZPhi.mul q.2.1 (ZPhi.mul l.1 l.2)))
          (ZPhi.mul q.2.2 (ZPhi.mul l.1 l.1))).eval = 0 := by
        simp only [ZPhi.eval_add, ZPhi.eval_sub, ZPhi.eval_mul]
        simp only [linPhiEval] at hl
        simp only [quadPhiEval] at hq
        linear_combination l.2.eval ^ 2 * hq +
          (q.2.2.eval * (l.1.eval - l.2.eval * u) - q.2.1.eval * l.2.eval) * hl
      exact hres' hzero

/-- Exact x-coordinate recovery and `ℤ[φ]` linear/quadratic relations relative to `seedPent4`. -/
private lemma seedPent4_relations (p : Plane) :
    let d0 := dist p (seedPent4 0) ^ 2
    let d1 := dist p (seedPent4 1) ^ 2
    let d2 := dist p (seedPent4 2) ^ 2
    let d3 := dist p (seedPent4 3) ^ 2
    2 * p.ofLp 0 - 1 = d1 - d2 ∧
    (d3 - d0) - phi * (d2 - d1) = 0 ∧
    (d1 + d2 - d0 - d3 + 1 + phi) ^ 2 + (2 + phi) * ((d1 - d2) ^ 2 + 1) -
      2 * (2 + phi) * (d1 + d2) = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi : phi ^ 2 = phi + 1 := by simp only [phi]; linear_combination h5 / 4
  have hpent : pentH ^ 2 = (2 + phi) / 4 := by
    rw [pentH, Real.sq_sqrt (by positivity)]; simp only [phi]; ring
  dsimp only [seedPent4]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  refine ⟨by ring, by ring, ?_⟩
  have hsum :
      ((p.ofLp 0 - 0) ^ 2 + (p.ofLp 1 - 0) ^ 2) + ((p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        ((p.ofLp 0 - (1 - phi) / 2) ^ 2 + (p.ofLp 1 - pentH) ^ 2) -
        ((p.ofLp 0 - (1 + phi) / 2) ^ 2 + (p.ofLp 1 - pentH) ^ 2) + 1 + phi =
      4 * p.ofLp 1 * pentH := by
    linear_combination -(1 / 2 : ℝ) * hphi - 2 * hpent
  rw [hsum]
  linear_combination 16 * (p.ofLp 1) ^ 2 * hpent

private def pent4Lin (k0 k1 k2 k3 : Fin 3) : LinPhi :=
  linPhiSub (linPhiSub (distLinPhi k3) (distLinPhi k0))
    (linPhiScale (0, 1) (linPhiSub (distLinPhi k2) (distLinPhi k1)))

private def pent4Quad (k0 k1 k2 k3 : Fin 3) : QuadPhi :=
  let d0 := distLinPhi k0
  let d1 := distLinPhi k1
  let d2 := distLinPhi k2
  let d3 := distLinPhi k3
  let t1 := linPhiAdd (linPhiSub (linPhiSub (linPhiAdd d1 d2) d0) d3) ((1, 1), (0, 0))
  let d12 := linPhiSub d1 d2
  let qPart := quadPhiAdd (linPhiMul d12 d12) ((1, 0), (0, 0), (0, 0))
  quadPhiSub (quadPhiAdd (linPhiMul t1 t1) (quadPhiScale (2, 1) qPart))
    (quadPhiScale (4, 2) (linPhiToQuad (linPhiAdd d1 d2)))

/-- Exhaustive 81-tuple filter for `seedPent4` over `ℤ[φ]`: every tuple with `k1 ≠ k2` is ruled
out for `u = t - φ² > 0`. -/
private lemma pent4Filter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadPhiNoPosRoot (pent4Lin k0 k1 k2 k3) (pent4Quad k0 k1 k2 k3) = true ∨ k1 = k2 := by
  decide

/-- No 8-point set with squared distances in `{1, φ², t}` (`t > φ²`) contains `seedPent4`. -/
lemma no_eight_of_pent4 {A : Finset Plane} {t : ℝ} (hcard : A.card = 8) (ht : phi ^ 2 < t)
    (hdist : HasThreeSqDists A (phi ^ 2) t) (hseed : ∀ i, seedPent4 i ∈ A) : False := by
  classical
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_gt : 1 < phi ^ 2 := by
    have hphi_eq : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by simp only [phi]; linear_combination h5 / 4
    linarith only [hphi_eq, h5_pos]
  have hinj : Function.Injective seedPent4 :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedPent4_dist_sq i j hij]; split_ifs <;> linarith only [hphi_gt]
  set u : ℝ := t - phi ^ 2
  have hu : 0 < u := by linarith only [ht]
  let Q : Finset Plane := Finset.univ.image seedPent4
  have hQsub : Q ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hseed i
  have hQcard : Q.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsdiff_card : (A \ Q).card = 4 := by
    rw [Finset.card_sdiff_of_subset hQsub, hcard, hQcard]
  have hx_half : ∀ p ∈ A \ Q, p.ofLp 0 = 1 / 2 := by
    intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3⟩ := exists_four_distCodes_phi hdist hseed hp
    obtain ⟨hx, hlin, hquad⟩ := seedPent4_relations p
    have hlin_eval : linPhiEval (pent4Lin k0 k1 k2 k3) u = 0 := by
      simp only [pent4Lin, linPhiEval_sub, linPhiEval_scale]
      rw [← h0, ← h1, ← h2, ← h3]
      simpa [ZPhi.eval] using hlin
    have hquad_eval : quadPhiEval (pent4Quad k0 k1 k2 k3) u = 0 := by
      simp only [pent4Quad, quadPhiEval_sub, quadPhiEval_add, quadPhiEval_scale,
        quadPhiEval_linToQuad, quadPhiEval_mul, linPhiEval_add, linPhiEval_sub]
      rw [← h0, ← h1, ← h2, ← h3]
      have h10 : ZPhi.eval (1, 0) = 1 := by simp [ZPhi.eval]
      have h00 : ZPhi.eval (0, 0) = 0 := by simp [ZPhi.eval]
      have h11 : ZPhi.eval (1, 1) = 1 + phi := by simp [ZPhi.eval]
      have h21 : ZPhi.eval (2, 1) = 2 + phi := by simp [ZPhi.eval]
      have h42 : ZPhi.eval (4, 2) = 2 * (2 + phi) := by simp [ZPhi.eval]; ring
      have he1 : linPhiEval ((1, 1), (0, 0)) u = 1 + phi := by
        simp only [linPhiEval, h11, h00]; ring
      have he2 : quadPhiEval ((1, 0), (0, 0), (0, 0)) u = 1 := by
        simp only [quadPhiEval, h10, h00]; ring
      rw [he1, he2, h21, h42]
      linear_combination hquad
    rcases pent4Filter_decide k0 k1 k2 k3 with hno | hk12
    · exact absurd (linQuadPhiNoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · subst hk12
      have h12 : dist p (seedPent4 1) ^ 2 = dist p (seedPent4 2) ^ 2 := h1.trans h2.symm
      linarith only [hx, h12]
  let R : Finset Plane := A \ Q
  let e : R ≃ Fin 4 := R.equivFinOfCardEq hsdiff_card
  let f : Fin 4 → Plane := fun i => (e.symm i).1
  have hf_mem : ∀ i, f i ∈ A \ Q := fun i => (e.symm i).2
  have hf_inj : Function.Injective f := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hf_x : ∀ i, (f i).ofLp 0 = 1 / 2 := fun i => hx_half (f i) (hf_mem i)
  have hf_dist : ∀ i j, i ≠ j →
      dist (f i) (f j) ^ 2 = 1 ∨ dist (f i) (f j) ^ 2 = phi ^ 2 ∨ dist (f i) (f j) ^ 2 = t := by
    intro i j hij
    exact hdist (f i) (Finset.mem_sdiff.mp (hf_mem i)).1 (f j)
      (Finset.mem_sdiff.mp (hf_mem j)).1 (fun h => hij (hf_inj h))
  have hphi4 : phi ^ 2 = 4 := four_collinear_sq_ratio hphi_gt ht hf_inj hf_x hf_dist
  have hphi_eq : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by simp only [phi]; linear_combination h5 / 4
  nlinarith only [hphi4, hphi_eq, h5]

/-- Linear polynomial `a + b * u` with coefficients in `ℤ[√3]`. -/
private abbrev LinZ3 := Z3 × Z3
/-- Quadratic polynomial `a + b * u + c * u^2` with coefficients in `ℤ[√3]`. -/
private abbrev QuadZ3 := Z3 × Z3 × Z3

private def linZ3Add (x y : LinZ3) : LinZ3 := (Z3.add x.1 y.1, Z3.add x.2 y.2)
private def linZ3Sub (x y : LinZ3) : LinZ3 := (Z3.sub x.1 y.1, Z3.sub x.2 y.2)
private def linZ3Scale (c : Z3) (x : LinZ3) : LinZ3 := (Z3.mul c x.1, Z3.mul c x.2)
private def linZ3Mul (x y : LinZ3) : QuadZ3 :=
  (Z3.mul x.1 y.1, Z3.add (Z3.mul x.1 y.2) (Z3.mul x.2 y.1), Z3.mul x.2 y.2)
private def quadZ3Add (x y : QuadZ3) : QuadZ3 :=
  (Z3.add x.1 y.1, Z3.add x.2.1 y.2.1, Z3.add x.2.2 y.2.2)
private def quadZ3Sub (x y : QuadZ3) : QuadZ3 :=
  (Z3.sub x.1 y.1, Z3.sub x.2.1 y.2.1, Z3.sub x.2.2 y.2.2)
private def quadZ3Scale (c : Z3) (x : QuadZ3) : QuadZ3 :=
  (Z3.mul c x.1, Z3.mul c x.2.1, Z3.mul c x.2.2)
private def linZ3ToQuad (x : LinZ3) : QuadZ3 := (x.1, x.2, (0, 0))

private noncomputable def linZ3Eval (x : LinZ3) (u : ℝ) : ℝ :=
  x.1.eval + x.2.eval * u
private noncomputable def quadZ3Eval (x : QuadZ3) (u : ℝ) : ℝ :=
  x.1.eval + x.2.1.eval * u + x.2.2.eval * u ^ 2

private lemma linZ3Eval_add (x y : LinZ3) (u : ℝ) :
    linZ3Eval (linZ3Add x y) u = linZ3Eval x u + linZ3Eval y u := by
  simp only [linZ3Eval, linZ3Add, Z3.eval_add]; ring

private lemma linZ3Eval_sub (x y : LinZ3) (u : ℝ) :
    linZ3Eval (linZ3Sub x y) u = linZ3Eval x u - linZ3Eval y u := by
  simp only [linZ3Eval, linZ3Sub, Z3.eval_sub]; ring

private lemma linZ3Eval_scale (c : Z3) (x : LinZ3) (u : ℝ) :
    linZ3Eval (linZ3Scale c x) u = c.eval * linZ3Eval x u := by
  simp only [linZ3Eval, linZ3Scale, Z3.eval_mul]; ring

private lemma quadZ3Eval_mul (x y : LinZ3) (u : ℝ) :
    quadZ3Eval (linZ3Mul x y) u = linZ3Eval x u * linZ3Eval y u := by
  simp only [quadZ3Eval, linZ3Eval, linZ3Mul, Z3.eval_add, Z3.eval_mul]; ring

private lemma quadZ3Eval_add (x y : QuadZ3) (u : ℝ) :
    quadZ3Eval (quadZ3Add x y) u = quadZ3Eval x u + quadZ3Eval y u := by
  simp only [quadZ3Eval, quadZ3Add, Z3.eval_add]; ring

private lemma quadZ3Eval_sub (x y : QuadZ3) (u : ℝ) :
    quadZ3Eval (quadZ3Sub x y) u = quadZ3Eval x u - quadZ3Eval y u := by
  simp only [quadZ3Eval, quadZ3Sub, Z3.eval_sub]; ring

private lemma quadZ3Eval_scale (c : Z3) (x : QuadZ3) (u : ℝ) :
    quadZ3Eval (quadZ3Scale c x) u = c.eval * quadZ3Eval x u := by
  simp only [quadZ3Eval, quadZ3Scale, Z3.eval_mul]; ring

private lemma quadZ3Eval_linToQuad (x : LinZ3) (u : ℝ) :
    quadZ3Eval (linZ3ToQuad x) u = linZ3Eval x u := by
  simp only [quadZ3Eval, linZ3Eval, linZ3ToQuad, Z3.eval]; push_cast; ring

/-- Distance-squared code `0 ↦ 1`, `1 ↦ 2 + √3`, `2 ↦ 2 + √3 + u` over `ℤ[√3]`. -/
private def distLinZ3 (k : Fin 3) : LinZ3 :=
  match k.1 with
  | 0 => ((1, 0), (0, 0))
  | 1 => ((2, 1), (0, 0))
  | _ => ((2, 1), (1, 0))

private lemma eval_distLinZ3_0 (u : ℝ) : linZ3Eval (distLinZ3 0) u = 1 := by
  simp [distLinZ3, linZ3Eval, Z3.eval]

private lemma eval_distLinZ3_1 (u : ℝ) : linZ3Eval (distLinZ3 1) u = 2 + Real.sqrt 3 := by
  simp [distLinZ3, linZ3Eval, Z3.eval]

private lemma eval_distLinZ3_2 (u : ℝ) : linZ3Eval (distLinZ3 2) u = 2 + Real.sqrt 3 + u := by
  simp [distLinZ3, linZ3Eval, Z3.eval]

/-- Represent a distance squared in `{1, 2 + √3, t}` by a `Fin 3` code into `distLinZ3`. -/
private lemma exists_distCode_z3 {t d : ℝ}
    (hd : d = 1 ∨ d = 2 + Real.sqrt 3 ∨ d = t) :
    ∃ k : Fin 3, d = linZ3Eval (distLinZ3 k) (t - (2 + Real.sqrt 3)) := by
  rcases hd with rfl | rfl | rfl
  · exact ⟨0, by simp [eval_distLinZ3_0]⟩
  · exact ⟨1, by simp [eval_distLinZ3_1]⟩
  · exact ⟨2, by rw [eval_distLinZ3_2]; ring⟩

/-- Extract `Fin 3` distance codes over `ℤ[√3]` for `p ∈ A \ image seed` against all 4 seed points. -/
private lemma exists_four_distCodes_z3 {A : Finset Plane} {seed : Fin 4 → Plane} {t : ℝ}
    (hdist : HasThreeSqDists A (2 + Real.sqrt 3) t) (hseed : ∀ i, seed i ∈ A)
    {p : Plane} (hp : p ∈ A \ Finset.univ.image seed) :
    ∃ k0 k1 k2 k3 : Fin 3,
      dist p (seed 0) ^ 2 = linZ3Eval (distLinZ3 k0) (t - (2 + Real.sqrt 3)) ∧
      dist p (seed 1) ^ 2 = linZ3Eval (distLinZ3 k1) (t - (2 + Real.sqrt 3)) ∧
      dist p (seed 2) ^ 2 = linZ3Eval (distLinZ3 k2) (t - (2 + Real.sqrt 3)) ∧
      dist p (seed 3) ^ 2 = linZ3Eval (distLinZ3 k3) (t - (2 + Real.sqrt 3)) := by
  have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
  have hpne : ∀ i : Fin 4, p ≠ seed i := fun i h =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
  obtain ⟨k0, h0⟩ := exists_distCode_z3 (hdist p hpA (seed 0) (hseed 0) (hpne 0))
  obtain ⟨k1, h1⟩ := exists_distCode_z3 (hdist p hpA (seed 1) (hseed 1) (hpne 1))
  obtain ⟨k2, h2⟩ := exists_distCode_z3 (hdist p hpA (seed 2) (hseed 2) (hpne 2))
  obtain ⟨k3, h3⟩ := exists_distCode_z3 (hdist p hpA (seed 3) (hseed 3) (hpne 3))
  exact ⟨k0, k1, k2, k3, h0, h1, h2, h3⟩

/-- Nonnegativity certificate in `ℤ[√3]`: `x = 0` or `x.isPos`. -/
private def z3Nonneg (x : Z3) : Bool :=
  decide (x = (0, 0)) || x.isPos

/-- Soundness of `z3Nonneg`. -/
private lemma z3_eval_nonneg_of_nonneg {x : Z3} (h : z3Nonneg x = true) : 0 ≤ x.eval := by
  simp only [z3Nonneg, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | hpos
  · simp [Z3.eval]
  · exact (Z3.eval_pos_of_isPos hpos).le

/-- Sufficient `ℤ[√3]` sign certificate that a quadratic has no positive root `u > 0`. -/
private def quadZ3NoPosRoot (q : QuadZ3) : Bool :=
  (z3Nonneg q.1 && z3Nonneg q.2.1 && z3Nonneg q.2.2 &&
    (q.1.isPos || q.2.1.isPos || q.2.2.isPos)) ||
  (z3Nonneg (Z3.neg q.1) && z3Nonneg (Z3.neg q.2.1) && z3Nonneg (Z3.neg q.2.2) &&
    ((Z3.neg q.1).isPos || (Z3.neg q.2.1).isPos || (Z3.neg q.2.2).isPos))

/-- Sufficient `ℤ[√3]` certificate that `linZ3Eval l u = 0` and `quadZ3Eval q u = 0` have no
common positive root `u > 0`. -/
private def linQuadZ3NoPosRoot (l : LinZ3) (q : QuadZ3) : Bool :=
  if l.2 = (0, 0) then
    decide (l.1 ≠ (0, 0)) || quadZ3NoPosRoot q
  else
    z3Nonneg (Z3.mul l.1 l.2) ||
      decide (Z3.add (Z3.sub (Z3.mul q.1 (Z3.mul l.2 l.2))
        (Z3.mul q.2.1 (Z3.mul l.1 l.2)))
        (Z3.mul q.2.2 (Z3.mul l.1 l.1)) ≠ (0, 0))

/-- Soundness of `linQuadZ3NoPosRoot`. -/
private lemma linQuadZ3NoPosRoot_false {l : LinZ3} {q : QuadZ3} {u : ℝ} (hu : 0 < u)
    (hl : linZ3Eval l u = 0) (hq : quadZ3Eval q u = 0)
    (hcert : linQuadZ3NoPosRoot l q = true) : False := by
  unfold linQuadZ3NoPosRoot at hcert
  split_ifs at hcert with hl2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, quadZ3NoPosRoot, Bool.and_eq_true] at hcert
    rcases hcert with hl1 | (⟨⟨⟨h0, h1⟩, h2⟩, hpos⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, hneg⟩)
    · have hl1' : l.1.eval ≠ 0 := mt (Z3.eval_eq_zero_iff l.1).mp hl1
      have hl2' : l.2.eval = 0 := (Z3.eval_eq_zero_iff l.2).mpr hl2
      simp only [linZ3Eval, hl2', zero_mul, add_zero] at hl
      exact hl1' hl
    · have h0' : 0 ≤ q.1.eval := z3_eval_nonneg_of_nonneg h0
      have h1' : 0 ≤ q.2.1.eval := z3_eval_nonneg_of_nonneg h1
      have h2' : 0 ≤ q.2.2.eval := z3_eval_nonneg_of_nonneg h2
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadZ3Eval] at hq
      rcases hpos with (h | h) | h
      · have := Z3.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := Z3.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := Z3.eval_pos_of_isPos h; nlinarith only [h0', h1', h2', hu, hu2, hq, this]
    · have h0' : q.1.eval ≤ 0 := by
        have := z3_eval_nonneg_of_nonneg h0; rw [Z3.eval_neg] at this; linarith
      have h1' : q.2.1.eval ≤ 0 := by
        have := z3_eval_nonneg_of_nonneg h1; rw [Z3.eval_neg] at this; linarith
      have h2' : q.2.2.eval ≤ 0 := by
        have := z3_eval_nonneg_of_nonneg h2; rw [Z3.eval_neg] at this; linarith
      have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
      simp only [quadZ3Eval] at hq
      rcases hneg with (h | h) | h
      · have := Z3.eval_pos_of_isPos h; rw [Z3.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := Z3.eval_pos_of_isPos h; rw [Z3.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
      · have := Z3.eval_pos_of_isPos h; rw [Z3.eval_neg] at this
        nlinarith only [h0', h1', h2', hu, hu2, hq, this]
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcert
    have hl2' : l.2.eval ≠ 0 := mt (Z3.eval_eq_zero_iff l.2).mp hl2
    rcases hcert with hprod | hres
    · have hprod' : 0 ≤ l.1.eval * l.2.eval := by
        simpa [Z3.eval_mul] using z3_eval_nonneg_of_nonneg hprod
      have hl2sq : 0 < l.2.eval ^ 2 := sq_pos_of_ne_zero hl2'
      simp only [linZ3Eval] at hl
      have heq : l.1.eval * l.2.eval = -l.2.eval ^ 2 * u := by linear_combination l.2.eval * hl
      nlinarith only [hprod', hl2sq, hu, heq]
    · have hres' := mt (Z3.eval_eq_zero_iff _).mp hres
      have hzero : (Z3.add (Z3.sub (Z3.mul q.1 (Z3.mul l.2 l.2))
          (Z3.mul q.2.1 (Z3.mul l.1 l.2)))
          (Z3.mul q.2.2 (Z3.mul l.1 l.1))).eval = 0 := by
        simp only [Z3.eval_add, Z3.eval_sub, Z3.eval_mul]
        simp only [linZ3Eval] at hl
        simp only [quadZ3Eval] at hq
        linear_combination l.2.eval ^ 2 * hq +
          (q.2.2.eval * (l.1.eval - l.2.eval * u) - q.2.1.eval * l.2.eval) * hl
      exact hres' hzero

/-- Solve `2 * √3 * y = 3 * a + b * √3` for `y = (b + a * √3) / 2`. -/
private lemma eq_of_two_sqrt3_mul {y a b : ℝ}
    (h : 2 * Real.sqrt 3 * y = 3 * a + b * Real.sqrt 3) :
    y = (b + a * Real.sqrt 3) / 2 := by
  have hs : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply mul_left_cancel₀ hs
  linear_combination h - a * h3

/-- Exact coordinate recovery and `ℤ[√3]` linear/quadratic relations relative to `seedKite`. -/
private lemma seedKite_relations (p : Plane) :
    let d0 := dist p (seedKite 0) ^ 2
    let d1 := dist p (seedKite 1) ^ 2
    let d2 := dist p (seedKite 2) ^ 2
    let d3 := dist p (seedKite 3) ^ 2
    2 * p.ofLp 0 = d0 - d1 + 1 ∧
    2 * Real.sqrt 3 * p.ofLp 1 = d0 + d1 - 2 * d2 + 1 ∧
    Real.sqrt 3 * d3 - ((2 + Real.sqrt 3) * d0 - d1 - d2 + (2 + Real.sqrt 3)) = 0 ∧
    3 * (d0 - d1 + 1) ^ 2 + (d0 + d1 - 2 * d2 + 1) ^ 2 - 12 * d0 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [seedKite]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  have hx : 2 * p.ofLp 0 =
      ((p.ofLp 0 - 0) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        ((p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 0) ^ 2) + 1 := by ring
  have hy : 2 * Real.sqrt 3 * p.ofLp 1 =
      ((p.ofLp 0 - 0) ^ 2 + (p.ofLp 1 - 0) ^ 2) +
        ((p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        2 * ((p.ofLp 0 - 1 / 2) ^ 2 + (p.ofLp 1 - Real.sqrt 3 / 2) ^ 2) + 1 := by
    linear_combination (1 / 2 : ℝ) * h3
  refine ⟨hx, hy, ?_, ?_⟩
  · linear_combination (p.ofLp 0 + (1 + Real.sqrt 3) / 4) * h3
  · rw [← hx, ← hy]
    linear_combination 4 * (p.ofLp 1) ^ 2 * h3

private def kiteLin (k0 k1 k2 k3 : Fin 3) : LinZ3 :=
  let d0 := distLinZ3 k0
  let d1 := distLinZ3 k1
  let d2 := distLinZ3 k2
  let d3 := distLinZ3 k3
  linZ3Sub (linZ3Scale (0, 1) d3)
    (linZ3Add (linZ3Sub (linZ3Sub (linZ3Scale (2, 1) d0) d1) d2) ((2, 1), (0, 0)))

private def kiteQuad (k0 k1 k2 : Fin 3) : QuadZ3 :=
  let d0 := distLinZ3 k0
  let d1 := distLinZ3 k1
  let d2 := distLinZ3 k2
  let x2 := linZ3Add (linZ3Sub d0 d1) ((1, 0), (0, 0))
  let y2s3 := linZ3Add (linZ3Sub (linZ3Add d0 d1) (linZ3Scale (2, 0) d2)) ((1, 0), (0, 0))
  quadZ3Sub (quadZ3Add (quadZ3Scale (3, 0) (linZ3Mul x2 x2)) (linZ3Mul y2s3 y2s3))
    (quadZ3Scale (12, 0) (linZ3ToQuad d0))

private def kiteSurvive (k0 k1 k2 k3 : Fin 3) : Bool :=
  decide (
    (k0 = 1 ∧ k1 = 0 ∧ k2 = 1 ∧ k3 = 2) ∨
    (k0 = 1 ∧ k1 = 1 ∧ k2 = 0 ∧ k3 = 2) ∨
    (k0 = 1 ∧ k1 = 1 ∧ k2 = 2 ∧ k3 = 1) ∨
    (k0 = 1 ∧ k1 = 2 ∧ k2 = 1 ∧ k3 = 1))

/-- Exhaustive 81-tuple filter for `seedKite` over `ℤ[√3]`: only 4 tuples survive for
`u = t - (2 + √3) > 0`. -/
private lemma kiteFilter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadZ3NoPosRoot (kiteLin k0 k1 k2 k3) (kiteQuad k0 k1 k2) = true ∨
        kiteSurvive k0 k1 k2 k3 = true := by
  decide

/-- No 8-point set with squared distances in `{1, 2+√3, t}` (`t > 2+√3`) contains `seedKite`. -/
lemma no_eight_of_kite {A : Finset Plane} {t : ℝ} (hcard : A.card = 8)
    (ht : 2 + Real.sqrt 3 < t) (hdist : HasThreeSqDists A (2 + Real.sqrt 3) t)
    (hseed : ∀ i, seedKite i ∈ A) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 1 < 2 + Real.sqrt 3 := by linarith only [hs3]
  have hinj : Function.Injective seedKite :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedKite_dist_sq i j hij]; split_ifs <;> linarith only [hs3]
  set u : ℝ := t - (2 + Real.sqrt 3)
  have hu : 0 < u := by linarith only [ht]
  let pA : Plane := mkPt ((2 + Real.sqrt 3) / 2) (-1 / 2)
  let pB : Plane := mkPt (1 / 2) ((2 + Real.sqrt 3) / 2)
  let pC : Plane := mkPt (1 / 2) (-(2 + Real.sqrt 3) / 2)
  let pD : Plane := mkPt (-(1 + Real.sqrt 3) / 2) ((1 + Real.sqrt 3) / 2)
  let P : Plane → Fin 3 → Prop := fun p b =>
    match b.1 with
    | 0 => p = pA
    | 1 => p = pB
    | _ => t = 4 + 2 * Real.sqrt 3 ∧ (p = pC ∨ p = pD)
  refine false_of_three_buckets hcard hinj hseed P ?_ ?_
  · intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3d⟩ := exists_four_distCodes_z3 hdist hseed hp
    obtain ⟨hx, hy, hlin, hquad⟩ := seedKite_relations p
    have hlin_eval : linZ3Eval (kiteLin k0 k1 k2 k3) u = 0 := by
      simp only [kiteLin, linZ3Eval_sub, linZ3Eval_add, linZ3Eval_scale]
      rw [← h0, ← h1, ← h2, ← h3d]
      have h01 : Z3.eval (0, 1) = Real.sqrt 3 := by simp [Z3.eval]
      have h21 : Z3.eval (2, 1) = 2 + Real.sqrt 3 := by simp [Z3.eval]
      have h00 : Z3.eval (0, 0) = 0 := by simp [Z3.eval]
      have he21 : linZ3Eval ((2, 1), (0, 0)) u = 2 + Real.sqrt 3 := by
        simp only [linZ3Eval, h21, h00]; ring
      rw [h01, h21, he21]
      exact hlin
    have hquad_eval : quadZ3Eval (kiteQuad k0 k1 k2) u = 0 := by
      simp only [kiteQuad, quadZ3Eval_sub, quadZ3Eval_add, quadZ3Eval_scale,
        quadZ3Eval_linToQuad, quadZ3Eval_mul, linZ3Eval_add, linZ3Eval_sub, linZ3Eval_scale]
      rw [← h0, ← h1, ← h2]
      have h10 : Z3.eval (1, 0) = 1 := by simp [Z3.eval]
      have h20 : Z3.eval (2, 0) = 2 := by simp [Z3.eval]
      have h30 : Z3.eval (3, 0) = 3 := by simp [Z3.eval]
      have h120 : Z3.eval (12, 0) = 12 := by simp [Z3.eval]
      have h00 : Z3.eval (0, 0) = 0 := by simp [Z3.eval]
      have he10 : linZ3Eval ((1, 0), (0, 0)) u = 1 := by simp only [linZ3Eval, h10, h00]; ring
      rw [h20, h30, h120, he10]
      linear_combination hquad
    rcases kiteFilter_decide k0 k1 k2 k3 with hno | hsurv
    · exact absurd (linQuadZ3NoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · simp only [kiteSurvive, decide_eq_true_eq] at hsurv
      rcases hsurv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨0, plane_eq_mkPt ?_ ?_⟩
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_0] at h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_1] at h0 h2; rw [eval_distLinZ3_0] at h1
          have hy' : 2 * Real.sqrt 3 * p.ofLp 1 = 3 * 0 + (-1) * Real.sqrt 3 := by
            linarith only [hy, h0, h1, h2]
          have := eq_of_two_sqrt3_mul hy'
          linarith only [this]
      · refine ⟨1, plane_eq_mkPt ?_ ?_⟩
        · rw [eval_distLinZ3_1] at h0 h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_1] at h0 h1; rw [eval_distLinZ3_0] at h2
          have hy' : 2 * Real.sqrt 3 * p.ofLp 1 = 3 * 1 + 2 * Real.sqrt 3 := by
            linarith only [hy, h0, h1, h2]
          have := eq_of_two_sqrt3_mul hy'
          linarith only [this]
      · have ht_eq : t = 4 + 2 * Real.sqrt 3 := by
          change linZ3Eval ((-2, -1), (1, 0)) u = 0 at hlin_eval
          simp only [linZ3Eval, Z3.eval] at hlin_eval; push_cast at hlin_eval
          linarith only [hlin_eval]
        refine ⟨2, ht_eq, Or.inl (plane_eq_mkPt ?_ ?_)⟩
        · rw [eval_distLinZ3_1] at h0 h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_1] at h0 h1; rw [eval_distLinZ3_2] at h2
          have hy' : 2 * Real.sqrt 3 * p.ofLp 1 = 3 * (-1) + (-2) * Real.sqrt 3 := by
            linarith only [hy, h0, h1, h2, ht_eq]
          have := eq_of_two_sqrt3_mul hy'
          linarith only [this]
      · have ht_eq : t = 4 + 2 * Real.sqrt 3 := by
          change linZ3Eval ((-2, -1), (1, 0)) u = 0 at hlin_eval
          simp only [linZ3Eval, Z3.eval] at hlin_eval; push_cast at hlin_eval
          linarith only [hlin_eval]
        refine ⟨2, ht_eq, Or.inr (plane_eq_mkPt ?_ ?_)⟩
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_2] at h1
          linarith only [hx, h0, h1, ht_eq]
        · rw [eval_distLinZ3_1] at h0 h2; rw [eval_distLinZ3_2] at h1
          have hy' : 2 * Real.sqrt 3 * p.ofLp 1 = 3 * 1 + 1 * Real.sqrt 3 := by
            linarith only [hy, h0, h1, h2, ht_eq]
          have := eq_of_two_sqrt3_mul hy'
          linarith only [this]
  · intro p hp q hq b hpP hqP
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
    have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
    fin_cases b
    · exact hpP.trans hqP.symm
    · exact hpP.trans hqP.symm
    · rcases hpP with ⟨ht_eq, hp1⟩; rcases hqP with ⟨_, hq1⟩
      exact eq_of_mem_pair_gt hs_gt ht hdist hpA hqA hp1 hq1 (by
        dsimp only [pC, pD]
        rw [dist_mkPt_sq, ht_eq]
        nlinarith only [h3, hs3])

/-- Exact coordinate recovery and `ℤ[√3]` linear/quadratic relations relative to `seedCompP3`. -/
private lemma seedCompP3_relations (p : Plane) :
    let d0 := dist p (seedCompP3 0) ^ 2
    let d1 := dist p (seedCompP3 1) ^ 2
    let d2 := dist p (seedCompP3 2) ^ 2
    let d3 := dist p (seedCompP3 3) ^ 2
    2 * p.ofLp 0 = d0 - d1 + 1 ∧
    2 * p.ofLp 1 = (2 + Real.sqrt 3) * d0 - Real.sqrt 3 * d1 - 2 * d2 + (2 + Real.sqrt 3) ∧
    d3 - ((-3 - 2 * Real.sqrt 3) * d0 + (2 + Real.sqrt 3) * d1 +
      (2 + Real.sqrt 3) * d2 - (2 + Real.sqrt 3)) = 0 ∧
    (d0 - d1 + 1) ^ 2 +
      ((2 + Real.sqrt 3) * d0 - Real.sqrt 3 * d1 - 2 * d2 + (2 + Real.sqrt 3)) ^ 2 -
      4 * d0 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [seedCompP3]
  rw [dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right, dist_sq_mkPt_right]
  have hx : 2 * p.ofLp 0 =
      ((p.ofLp 0 - 0) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        ((p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 0) ^ 2) + 1 := by ring
  have hy : 2 * p.ofLp 1 =
      (2 + Real.sqrt 3) * ((p.ofLp 0 - 0) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        Real.sqrt 3 * ((p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 0) ^ 2) -
        2 * ((p.ofLp 0 - -Real.sqrt 3 / 2) ^ 2 + (p.ofLp 1 - 1 / 2) ^ 2) +
        (2 + Real.sqrt 3) := by
    linear_combination (1 / 2 : ℝ) * h3
  refine ⟨hx, hy, ?_, ?_⟩
  · linear_combination (-p.ofLp 0 - (1 + Real.sqrt 3) / 4) * h3
  · rw [← hx, ← hy]; ring

private def compP3Lin (k0 k1 k2 k3 : Fin 3) : LinZ3 :=
  let d0 := distLinZ3 k0
  let d1 := distLinZ3 k1
  let d2 := distLinZ3 k2
  let d3 := distLinZ3 k3
  linZ3Sub d3
    (linZ3Sub (linZ3Add (linZ3Add (linZ3Scale (-3, -2) d0) (linZ3Scale (2, 1) d1))
      (linZ3Scale (2, 1) d2)) ((2, 1), (0, 0)))

private def compP3Quad (k0 k1 k2 : Fin 3) : QuadZ3 :=
  let d0 := distLinZ3 k0
  let d1 := distLinZ3 k1
  let d2 := distLinZ3 k2
  let x2 := linZ3Add (linZ3Sub d0 d1) ((1, 0), (0, 0))
  let y2 := linZ3Add (linZ3Sub (linZ3Sub (linZ3Scale (2, 1) d0) (linZ3Scale (0, 1) d1))
    (linZ3Scale (2, 0) d2)) ((2, 1), (0, 0))
  quadZ3Sub (quadZ3Add (linZ3Mul x2 x2) (linZ3Mul y2 y2))
    (quadZ3Scale (4, 0) (linZ3ToQuad d0))

private def compP3Survive (k0 k1 k2 k3 : Fin 3) : Bool :=
  decide (
    (k0 = 0 ∧ k1 = 0 ∧ k2 = 1 ∧ k3 = 2) ∨
    (k0 = 0 ∧ k1 = 1 ∧ k2 = 0 ∧ k3 = 2) ∨
    (k0 = 1 ∧ k1 = 0 ∧ k2 = 2 ∧ k3 = 1) ∨
    (k0 = 1 ∧ k1 = 2 ∧ k2 = 0 ∧ k3 = 1))

/-- Exhaustive 81-tuple filter for `seedCompP3` over `ℤ[√3]`: only 4 tuples survive for
`u = t - (2 + √3) > 0`. -/
private lemma compP3Filter_decide :
    ∀ k0 k1 k2 k3 : Fin 3,
      linQuadZ3NoPosRoot (compP3Lin k0 k1 k2 k3) (compP3Quad k0 k1 k2) = true ∨
        compP3Survive k0 k1 k2 k3 = true := by
  decide

/-- No 8-point set with squared distances in `{1, 2+√3, t}` (`t > 2+√3`) contains `seedCompP3`. -/
lemma no_eight_of_compP3 {A : Finset Plane} {t : ℝ} (hcard : A.card = 8)
    (ht : 2 + Real.sqrt 3 < t) (hdist : HasThreeSqDists A (2 + Real.sqrt 3) t)
    (hseed : ∀ i, seedCompP3 i ∈ A) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 1 < 2 + Real.sqrt 3 := by linarith only [hs3]
  have hinj : Function.Injective seedCompP3 :=
    seed_injective_of_dist_sq_pos fun i j hij => by
      rw [seedCompP3_dist_sq i j hij]; split_ifs <;> linarith only [hs3]
  set u : ℝ := t - (2 + Real.sqrt 3)
  have hu : 0 < u := by linarith only [ht]
  let pA : Plane := mkPt (1 / 2) (-Real.sqrt 3 / 2)
  let pB : Plane := mkPt (-Real.sqrt 3 / 2) (-1 / 2)
  let pC : Plane := mkPt ((2 + Real.sqrt 3) / 2) (1 / 2)
  let pD : Plane := mkPt (-(1 + Real.sqrt 3) / 2) ((1 + Real.sqrt 3) / 2)
  let P : Plane → Fin 3 → Prop := fun p b =>
    match b.1 with
    | 0 => p = pA
    | 1 => p = pB
    | _ => t = 4 + 2 * Real.sqrt 3 ∧ (p = pC ∨ p = pD)
  refine false_of_three_buckets hcard hinj hseed P ?_ ?_
  · intro p hp
    obtain ⟨k0, k1, k2, k3, h0, h1, h2, h3d⟩ := exists_four_distCodes_z3 hdist hseed hp
    obtain ⟨hx, hy, hlin, hquad⟩ := seedCompP3_relations p
    have hlin_eval : linZ3Eval (compP3Lin k0 k1 k2 k3) u = 0 := by
      simp only [compP3Lin, linZ3Eval_sub, linZ3Eval_add, linZ3Eval_scale]
      rw [← h0, ← h1, ← h2, ← h3d]
      have hm32 : Z3.eval (-3, -2) = -3 - 2 * Real.sqrt 3 := by simp [Z3.eval]; ring
      have h21 : Z3.eval (2, 1) = 2 + Real.sqrt 3 := by simp [Z3.eval]
      have h00 : Z3.eval (0, 0) = 0 := by simp [Z3.eval]
      have he21 : linZ3Eval ((2, 1), (0, 0)) u = 2 + Real.sqrt 3 := by
        simp only [linZ3Eval, h21, h00]; ring
      rw [hm32, h21, he21]
      exact hlin
    have hquad_eval : quadZ3Eval (compP3Quad k0 k1 k2) u = 0 := by
      simp only [compP3Quad, quadZ3Eval_sub, quadZ3Eval_add, quadZ3Eval_scale,
        quadZ3Eval_linToQuad, quadZ3Eval_mul, linZ3Eval_add, linZ3Eval_sub, linZ3Eval_scale]
      rw [← h0, ← h1, ← h2]
      have h10 : Z3.eval (1, 0) = 1 := by simp [Z3.eval]
      have h20 : Z3.eval (2, 0) = 2 := by simp [Z3.eval]
      have h40 : Z3.eval (4, 0) = 4 := by simp [Z3.eval]
      have h01 : Z3.eval (0, 1) = Real.sqrt 3 := by simp [Z3.eval]
      have h21 : Z3.eval (2, 1) = 2 + Real.sqrt 3 := by simp [Z3.eval]
      have h00 : Z3.eval (0, 0) = 0 := by simp [Z3.eval]
      have he10 : linZ3Eval ((1, 0), (0, 0)) u = 1 := by simp only [linZ3Eval, h10, h00]; ring
      have he21 : linZ3Eval ((2, 1), (0, 0)) u = 2 + Real.sqrt 3 := by
        simp only [linZ3Eval, h21, h00]; ring
      rw [h20, h40, h01, h21, he10, he21]
      linear_combination hquad
    rcases compP3Filter_decide k0 k1 k2 k3 with hno | hsurv
    · exact absurd (linQuadZ3NoPosRoot_false hu hlin_eval hquad_eval hno) False.elim
    · simp only [compP3Survive, decide_eq_true_eq] at hsurv
      rcases hsurv with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨0, plane_eq_mkPt ?_ ?_⟩
        · rw [eval_distLinZ3_0] at h0 h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_0] at h0 h1; rw [eval_distLinZ3_1] at h2
          rw [h0, h1, h2] at hy; linarith only [hy]
      · refine ⟨1, plane_eq_mkPt ?_ ?_⟩
        · rw [eval_distLinZ3_0] at h0; rw [eval_distLinZ3_1] at h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_0] at h0 h2; rw [eval_distLinZ3_1] at h1
          rw [h0, h1, h2] at hy; nlinarith only [hy, h3]
      · have ht_eq : t = 4 + 2 * Real.sqrt 3 := by
          change linZ3Eval ((7, 4), (-2, -1)) u = 0 at hlin_eval
          simp only [linZ3Eval, Z3.eval] at hlin_eval; push_cast at hlin_eval
          nlinarith only [hlin_eval, h3, hs3]
        refine ⟨2, ht_eq, Or.inl (plane_eq_mkPt ?_ ?_)⟩
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_0] at h1; linarith only [hx, h0, h1]
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_0] at h1; rw [eval_distLinZ3_2] at h2
          rw [h0, h1, h2] at hy; nlinarith only [hy, h3, ht_eq]
      · have ht_eq : t = 4 + 2 * Real.sqrt 3 := by
          change linZ3Eval ((7, 4), (-2, -1)) u = 0 at hlin_eval
          simp only [linZ3Eval, Z3.eval] at hlin_eval; push_cast at hlin_eval
          nlinarith only [hlin_eval, h3, hs3]
        refine ⟨2, ht_eq, Or.inr (plane_eq_mkPt ?_ ?_)⟩
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_2] at h1
          linarith only [hx, h0, h1, ht_eq]
        · rw [eval_distLinZ3_1] at h0; rw [eval_distLinZ3_2] at h1; rw [eval_distLinZ3_0] at h2
          rw [h0, h1, h2] at hy; nlinarith only [hy, h3, ht_eq]
  · intro p hp q hq b hpP hqP
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hp).1
    have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
    fin_cases b
    · exact hpP.trans hqP.symm
    · exact hpP.trans hqP.symm
    · rcases hpP with ⟨ht_eq, hp1⟩; rcases hqP with ⟨_, hq1⟩
      exact eq_of_mem_pair_gt hs_gt ht hdist hpA hqA hp1 hq1 (by
        dsimp only [pC, pD]
        rw [dist_mkPt_sq, ht_eq]
        nlinarith only [h3, hs3])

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
