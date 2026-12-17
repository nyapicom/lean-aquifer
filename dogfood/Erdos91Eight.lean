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

/-- `triGrid8Set` has cardinality 8 and at most 4 distinct distances (`{1, √3, 2, √7}`). -/
lemma triGrid8Set_card_and_dists :
    triGrid8Set.card = 8 ∧ distinctDistances triGrid8Set ≤ 4 := by
  sorry

/-- `oct8Set` has cardinality 8 and at most 4 distinct distances (`{√(2-√2), √2, √(2+√2), 2}`). -/
lemma oct8Set_card_and_dists :
    oct8Set.card = 8 ∧ distinctDistances oct8Set ≤ 4 := by
  sorry

/-- `triGrid8Set` and `oct8Set` are not similar: `triGrid8Set` contains an equilateral triangle
while `oct8Set` does not. -/
lemma not_dilationEquivSimilar_triGrid8_oct8 :
    ¬ Erdos91.DilationEquivSimilar triGrid8Set oct8Set := by
  sorry

/-- Upper bound `minimalDistinctDistances ℝ² 8 ≤ 4`. -/
lemma minimalDistinctDistances_eight_le_four :
    minimalDistinctDistances Plane 8 ≤ 4 := by
  have hmem : distinctDistances triGrid8Set ∈
      {m | ∃ points : Finset Plane, points.card = 8 ∧ distinctDistances points = m} :=
    ⟨triGrid8Set, triGrid8Set_card_and_dists.1, rfl⟩
  exact le_trans (Nat.sInf_le hmem) triGrid8Set_card_and_dists.2

-- ### Section 2: Diameter graph geometry and independent set of size 4

/-- Two vertex-disjoint diameter segments in `ℝ²` intersect strictly in their interiors. -/
lemma diam_edges_cross {a b c d : Plane} {D : ℝ} (hD : 0 < D)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hdab : dist a b = D) (hdcd : dist c d = D)
    (hdac : dist a c ≤ D) (hdad : dist a d ≤ D) (hdbc : dist b c ≤ D) (hdbd : dist b d ≤ D) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - t) • a + t • b = (1 - u) • c + u • d := by
  sorry

/-- A diameter graph in `ℝ²` has no simple cycle of even length `≥ 4`. -/
lemma diam_no_even_cycle {k : ℕ} (hk : 2 ≤ k) {v : Fin (2 * k) → Plane} {D : ℝ} (hD : 0 < D)
    (hinj : Function.Injective v)
    (hle : ∀ i j, dist (v i) (v j) ≤ D)
    (hcyc : ∀ i : Fin (2 * k),
      dist (v i) (v ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) = D) : False := by
  sorry

/-- In a diameter graph in `ℝ²`, no diameter edge is vertex-disjoint from an odd cycle. -/
lemma diam_odd_cycle_outside_indep {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1) → Plane}
    {p q : Plane} {D : ℝ} (hD : 0 < D)
    (hinj : Function.Injective v) (hpq : p ≠ q)
    (hp : ∀ i, p ≠ v i) (hq : ∀ i, q ≠ v i)
    (hcyc : ∀ i : Fin (2 * k + 1), dist (v i) (v (i + 1)) = D)
    (hdpq : dist p q = D)
    (hle_v : ∀ i j, dist (v i) (v j) ≤ D)
    (hle_p : ∀ i, dist p (v i) ≤ D) (hle_q : ∀ i, dist q (v i) ≤ D) : False := by
  sorry

/-- An acyclic simple graph on a finite set `S` has an independent set `I ⊆ S` with
`S.card ≤ 2 * I.card`. -/
lemma forest_exists_indep_half {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  sorry

/-- Any 8-point set in `ℝ²` with all pairwise distances `≤ D` (`D > 0`) contains 4 points whose
pairwise distances are all strictly less than `D`. -/
lemma diam_exists_indep_four {A : Finset Plane} {D : ℝ} (hA : A.card = 8) (hD : 0 < D)
    (hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    ∃ Q ⊆ A, Q.card = 4 ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist x y < D := by
  sorry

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
