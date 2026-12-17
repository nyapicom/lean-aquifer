/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean (Apache-2.0):
`Erdos91.erdos_91.variants.five : UniqueMinimizer 5` — for `n = 5`, all 5-point subsets
of `ℝ²` minimizing the number of distinct distances are similar (the regular pentagon).

次: Section 3 (`five_point_two_dist_structure`),
Section 4 (`exists_dilationEquiv_of_dist_mul`) の順に `lean-worker` で `sorry` を埋める。

Proof plan (ours; no paper read):
1. Upper bound (`minimalDistinctDistances ℝ² 5 ≤ 2`): the regular pentagon
   `pentPt k = (cos (2πk/5), sin (2πk/5))` has 5 distinct points and squared distances
   `2 - 2 cos(2π(i-j)/5)`, taking at most 2 values `{√(2-2 cos(2π/5)), √(2-2 cos(4π/5))}`.
2. Cayley–Menger determinant (`cmPoly`) and `K₄` classification: for any 4 points in `ℝ²`,
   the 3×3 Gram determinant `cmPoly` vanishes (polynomial identity by `ring`). If all
   distinct pairwise squared distances lie in `{1, s}` with `s > 1`, then `cmPoly` evaluates
   to one of 11 degree-≤3 integer polynomials in `s` (checked over all 64 2-colorings of `K₄`
   by `decide`). This forces `s` and the `s`-edge degree structure of the 4 points into one
   of 4 mutually exclusive cases: `s = 2` (`2K₂`), `s = 3` (`K₂` or `K₃ + K₁`),
   `s² - 3s + 1 = 0` (`P₄`), or `s² - 4s + 1 = 0` (`P₃` or `comp P₃`).
3. `K₅` classification by degree counting: applying `k4_classify` to all five 4-point
   subsets of a 5-point set with squared distances in `{1, s}` (`s > 1`) rules out `s = 2`
   (sum of degrees `3D = 20`), `s² - 4s + 1 = 0` (`E ∈ {4, 6}` forces a forbidden `C₄` or `2K₂`),
   and `s = 3` (`E = 5` forces a forbidden `P₄`; `E = 3` gives two distinct points equidistant
   from an equilateral triangle, impossible by `AquiferMemo.eq_zero_of_two_linear`).
   Hence `s² - 3s + 1 = 0` and the `s`-edges form a 2-regular graph on `Fin 5`, which is `C₅`.
   Every 5-point set with `distinctDistances ≤ 2` therefore admits a `Fin 5` ordering whose
   squared distances are `a² * s` on `C₅` and `a²` on `C₅ᶜ`, with `a > 0`, `s > 1`, `s² - 3s + 1 = 0`.
4. Planar similarity extension (`exists_dilationEquiv_of_dist_mul`): two `Fin n` configurations
   in `ℝ²` with `dist (q i) (q j) = c * dist (p i) (p j)` (`c > 0`) and non-collinear `p 0, p 1, p 2`
   are related by a `DilationEquiv` (Cramer's rule linear map + `AquiferMemo.eq_zero_of_two_linear`).
   Since `s > 1 ∧ s² - 3s + 1 = 0` uniquely determines `s` (as `s > 2`), any two optimal 5-point
   sets have proportional distance matrices and non-collinear first three vertices, hence are similar.
-/
import FormalConjectures.ErdosProblems.«91»
import AquiferMemo.Plane

/-!
# Erdős Problem 91 (`n = 5`): uniqueness of the regular pentagon

Proves `Erdos91.UniqueMinimizer 5`: every two 5-point subsets of `ℝ²` minimizing the
number of distinct distances are similar (`DilationEquivSimilar`).
-/

open AquiferMemo

namespace Erdos91Five

abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- ### Section 1: Regular pentagon upper bound

/-- The `k`-th vertex of the unit regular pentagon in `ℝ²`. -/
noncomputable def pentPt (k : Fin 5) : Plane :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) / 5), Real.sin (2 * Real.pi * (k : ℝ) / 5)]

/-- Squared distance between two vertices of the unit regular pentagon. -/
lemma dist_sq_pentPt (i j : Fin 5) :
    dist (pentPt i) (pentPt j) ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [pentPt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  have hsub : 2 * Real.pi * (i : ℝ) / 5 - 2 * Real.pi * (j : ℝ) / 5 =
      2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 := by ring
  rw [← hsub, Real.cos_sub]
  have hi := Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℝ) / 5)
  have hj := Real.sin_sq_add_cos_sq (2 * Real.pi * (j : ℝ) / 5)
  nlinarith

/-- Distinct vertices of the regular pentagon determine at most two distances. -/
lemma pentPt_dist_mem (i j : Fin 5) (hij : i ≠ j) :
    dist (pentPt i) (pentPt j) = √(2 - 2 * Real.cos (2 * Real.pi / 5)) ∨
    dist (pentPt i) (pentPt j) = √(2 - 2 * Real.cos (4 * Real.pi / 5)) := by
  have hcos : Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) = Real.cos (2 * Real.pi / 5) ∨
      Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) = Real.cos (4 * Real.pi / 5) := by
    have hd : (i : ℤ) - (j : ℤ) = 1 ∨ (i : ℤ) - (j : ℤ) = -1 ∨
        (i : ℤ) - (j : ℤ) = 4 ∨ (i : ℤ) - (j : ℤ) = -4 ∨
        (i : ℤ) - (j : ℤ) = 2 ∨ (i : ℤ) - (j : ℤ) = -2 ∨
        (i : ℤ) - (j : ℤ) = 3 ∨ (i : ℤ) - (j : ℤ) = -3 := by
      have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      omega
    have hcast : (i : ℝ) - (j : ℝ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rcases hd with h | h | h | h | h | h | h | h <;> rw [hcast, h] <;> push_cast
    · left; ring_nf
    · left
      have : 2 * Real.pi * -1 / 5 = -(2 * Real.pi / 5) := by ring
      rw [this, Real.cos_neg]
    · left
      have : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
      rw [this, Real.cos_two_pi_sub]
    · left
      have : 2 * Real.pi * -4 / 5 = 2 * Real.pi / 5 - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
    · right; ring_nf
    · right
      have : 2 * Real.pi * -2 / 5 = -(4 * Real.pi / 5) := by ring
      rw [this, Real.cos_neg]
    · right
      have : 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by ring
      rw [this, Real.cos_two_pi_sub]
    · right
      have : 2 * Real.pi * -3 / 5 = 4 * Real.pi / 5 - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
  rcases hcos with h | h
  · left
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_pentPt, h]
  · right
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_pentPt, h]

/-- The five vertices of the regular pentagon are pairwise distinct. -/
lemma pentPt_injective : Function.Injective pentPt := by
  intro i j hij
  have h0 : dist (pentPt i) (pentPt j) ^ 2 = 0 := by simp [hij]
  rw [dist_sq_pentPt] at h0
  have hcos : Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) = 1 := by linarith
  have hi : (i : ℝ) < 5 := by exact_mod_cast i.isLt
  have hj : (j : ℝ) < 5 := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlo : -(2 * Real.pi) < 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 := by
    nlinarith [Real.pi_pos]
  have hhi : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 < 2 * Real.pi := by
    nlinarith [Real.pi_pos]
  have hx0 : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos
  have heq : (i : ℝ) = (j : ℝ) := by nlinarith [Real.pi_pos]
  exact Fin.ext (Nat.cast_injective heq)

/-- Five points in `ℝ²` can determine at most `2` distinct distances. -/
lemma minimalDistinctDistances_five_le_two :
    minimalDistinctDistances Plane 5 ≤ 2 := by
  let P : Finset Plane := Finset.univ.image pentPt
  have hcard : P.card = 5 := by
    rw [Finset.card_image_of_injective _ pentPt_injective, Finset.card_univ, Fintype.card_fin]
  have hdist : distinctDistances P ≤ 2 := by
    let D : Finset ℝ :=
      {√(2 - 2 * Real.cos (2 * Real.pi / 5)), √(2 - 2 * Real.cos (4 * Real.pi / 5))}
    have hsub : distanceSet P ⊆ D := by
      intro r hr
      simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, P, Finset.mem_univ,
        true_and] at hr
      rcases hr with ⟨⟨p, q⟩, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hpq⟩, rfl⟩
      have hij : i ≠ j := fun h => hpq (congrArg pentPt h)
      simpa [D] using pentPt_dist_mem i j hij
    calc distinctDistances P = (distanceSet P).card := rfl
      _ ≤ D.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  exact le_trans (Nat.sInf_le ⟨P, hcard, rfl⟩) hdist

-- ### Section 2: Cayley–Menger determinant and `K₄` classification

/-- The 3×3 Gram determinant (up to a factor of 8) of four points with squared distances
`d01, d02, d03, d12, d13, d23`; vanishes identically for any four points in `ℝ²`. -/
def cmPoly (d01 d02 d03 d12 d13 d23 : ℝ) : ℝ :=
  let g11 := 2 * d01
  let g22 := 2 * d02
  let g33 := 2 * d03
  let g12 := d01 + d02 - d12
  let g13 := d01 + d03 - d13
  let g23 := d02 + d03 - d23
  g11 * (g22 * g33 - g23 * g23) - g12 * (g12 * g33 - g23 * g13) + g13 * (g12 * g23 - g22 * g13)

/-- Any four points in `ℝ²` satisfy the planar Cayley–Menger equation `cmPoly = 0`. -/
lemma cmPoly_eq_zero (p0 p1 p2 p3 : Plane) :
    cmPoly (dist p0 p1 ^ 2) (dist p0 p2 ^ 2) (dist p0 p3 ^ 2)
      (dist p1 p2 ^ 2) (dist p1 p3 ^ 2) (dist p2 p3 ^ 2) = 0 := by
  have hdist : ∀ a b : Plane, dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  dsimp only [cmPoly]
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

/-- Integer polynomial arithmetic up to degree 3 for evaluating `cmPoly` on `{1, s}`. -/
def poly4Add (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def poly4Sub (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

def poly4Mul (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

/-- Evaluate a degree-≤3 integer polynomial at `s : ℝ`. -/
def eval4 (a : ℤ × ℤ × ℤ × ℤ) (s : ℝ) : ℝ :=
  (a.1 : ℝ) + (a.2.1 : ℝ) * s + (a.2.2.1 : ℝ) * s ^ 2 + (a.2.2.2 : ℝ) * s ^ 3

/-- `eval4` respects `poly4Add`. -/
lemma eval4_poly4Add (a b : ℤ × ℤ × ℤ × ℤ) (s : ℝ) :
    eval4 (poly4Add a b) s = eval4 a s + eval4 b s := by
  simp only [eval4, poly4Add, Int.cast_add]; ring

/-- `eval4` respects `poly4Sub`. -/
lemma eval4_poly4Sub (a b : ℤ × ℤ × ℤ × ℤ) (s : ℝ) :
    eval4 (poly4Sub a b) s = eval4 a s - eval4 b s := by
  simp only [eval4, poly4Sub, Int.cast_sub]; ring

/-- `eval4` respects `poly4Mul` when the first factor has degree ≤ 1 and the second has degree ≤ 2. -/
lemma eval4_poly4Mul (a b : ℤ × ℤ × ℤ × ℤ) (s : ℝ)
    (ha2 : a.2.2.1 = 0) (ha3 : a.2.2.2 = 0) (hb3 : b.2.2.2 = 0) :
    eval4 (poly4Mul a b) s = eval4 a s * eval4 b s := by
  simp only [eval4, poly4Mul, ha2, ha3, hb3, Int.cast_add, Int.cast_mul, Int.cast_zero]
  ring

/-- Coefficient tuple of `cmPoly` when edge `ij` has squared length `s` (`true`) or `1` (`false`). -/
def cmCoeffs (b01 b02 b03 b12 b13 b23 : Bool) : ℤ × ℤ × ℤ × ℤ :=
  let e (b : Bool) : ℤ × ℤ × ℤ × ℤ := if b then (0, 1, 0, 0) else (1, 0, 0, 0)
  let d01 := e b01; let d02 := e b02; let d03 := e b03
  let d12 := e b12; let d13 := e b13; let d23 := e b23
  let g11 := poly4Add d01 d01
  let g22 := poly4Add d02 d02
  let g33 := poly4Add d03 d03
  let g12 := poly4Sub (poly4Add d01 d02) d12
  let g13 := poly4Sub (poly4Add d01 d03) d13
  let g23 := poly4Sub (poly4Add d02 d03) d23
  poly4Add
    (poly4Sub
      (poly4Mul g11 (poly4Sub (poly4Mul g22 g33) (poly4Mul g23 g23)))
      (poly4Mul g12 (poly4Sub (poly4Mul g12 g33) (poly4Mul g23 g13))))
    (poly4Mul g13 (poly4Sub (poly4Mul g12 g23) (poly4Mul g22 g13)))

/-- `eval4 (cmCoeffs ...)` equals `cmPoly` applied to the corresponding `{1, s}` distances. -/
lemma eval4_cmCoeffs (b01 b02 b03 b12 b13 b23 : Bool) (s : ℝ) :
    eval4 (cmCoeffs b01 b02 b03 b12 b13 b23) s =
      cmPoly (if b01 then s else 1) (if b02 then s else 1) (if b03 then s else 1)
        (if b12 then s else 1) (if b13 then s else 1) (if b23 then s else 1) := by
  have he : ∀ b : Bool,
      eval4 (if b then (0, 1, 0, 0) else (1, 0, 0, 0)) s = if b then s else 1 := by
    intro b; cases b <;> simp [eval4]
  have he2 : ∀ b : Bool,
      (if b then (0, 1, 0, 0) else (1, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ).2.2.1 = 0 := by
    intro b; cases b <;> rfl
  have he3 : ∀ b : Bool,
      (if b then (0, 1, 0, 0) else (1, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ).2.2.2 = 0 := by
    intro b; cases b <;> rfl
  dsimp only [cmCoeffs, cmPoly]
  rw [eval4_poly4Add, eval4_poly4Sub]
  repeat' rw [eval4_poly4Mul _ _ _ (by simp [poly4Add, poly4Sub, he2])
    (by simp [poly4Add, poly4Sub, he3]) (by simp [poly4Add, poly4Sub, poly4Mul, he2, he3])]
  repeat' rw [eval4_poly4Sub]
  repeat' rw [eval4_poly4Mul _ _ _ (by simp [poly4Add, poly4Sub, he2])
    (by simp [poly4Add, poly4Sub, he3]) (by simp [poly4Add, poly4Sub, he3])]
  simp only [eval4_poly4Add, eval4_poly4Sub, he]
  ring

/-- Degree of vertex `i` in the graph of squared-distance-`s` edges on `Fin n`. -/
noncomputable def sDeg {n : ℕ} (p : Fin n → Plane) (s : ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ dist (p i) (p j) ^ 2 = s).card

/-- Boolean checker for the 11 isomorphism types of 2-colored `K₄`. -/
private def cmCaseBool (c : ℤ × ℤ × ℤ × ℤ) (d0 d1 d2 d3 : ℕ) : Bool :=
  (c == (0, 0, 8, -4) && d0 == 1 && d1 == 1 && d2 == 1 && d3 == 1) ||
  (c == (0, 6, -2, 0) && d0 + d1 + d2 + d3 == 2) ||
  (c == (0, 0, 6, -2) && d0 + d1 + d2 + d3 == 6 &&
    (d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0)) ||
  (c == (-2, 4, 4, -2) && d0 + d1 + d2 + d3 == 6 &&
    (d0 == 1 || d0 == 2) && (d1 == 1 || d1 == 2) && (d2 == 1 || d2 == 2) && (d3 == 1 || d3 == 2)) ||
  (c == (-2, 8, -2, 0) && d0 + d1 + d2 + d3 == 4 &&
    (d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0)) ||
  (c == (0, -2, 8, -2) && d0 + d1 + d2 + d3 == 8 &&
    (d0 == 3 || d1 == 3 || d2 == 3 || d3 == 3)) ||
  c == (4, 0, 0, 0) || c == (0, 0, 0, 4) || c == (-4, 8, 0, 0) ||
  c == (-2, 6, 0, 0) || c == (0, -2, 6, 0)

/-- Predicate classifying `(cmCoeffs, d0, d1, d2, d3)` into the 11 isomorphism types of
2-colored `K₄`. -/
private abbrev cmCase (c : ℤ × ℤ × ℤ × ℤ) (d0 d1 d2 d3 : ℕ) : Prop :=
  (c = (0, 0, 8, -4) ∧ d0 = 1 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1) ∨
  (c = (0, 6, -2, 0) ∧ d0 + d1 + d2 + d3 = 2) ∨
  (c = (0, 0, 6, -2) ∧ d0 + d1 + d2 + d3 = 6 ∧ (d0 = 0 ∨ d1 = 0 ∨ d2 = 0 ∨ d3 = 0)) ∨
  (c = (-2, 4, 4, -2) ∧ d0 + d1 + d2 + d3 = 6 ∧
    (d0 = 1 ∨ d0 = 2) ∧ (d1 = 1 ∨ d1 = 2) ∧ (d2 = 1 ∨ d2 = 2) ∧ (d3 = 1 ∨ d3 = 2)) ∨
  (c = (-2, 8, -2, 0) ∧ d0 + d1 + d2 + d3 = 4 ∧ (d0 = 0 ∨ d1 = 0 ∨ d2 = 0 ∨ d3 = 0)) ∨
  (c = (0, -2, 8, -2) ∧ d0 + d1 + d2 + d3 = 8 ∧ (d0 = 3 ∨ d1 = 3 ∨ d2 = 3 ∨ d3 = 3)) ∨
  c = (4, 0, 0, 0) ∨ c = (0, 0, 0, 4) ∨ c = (-4, 8, 0, 0) ∨
  c = (-2, 6, 0, 0) ∨ c = (0, -2, 6, 0)

/-- Soundness of the boolean classifier `cmCaseBool`. -/
private lemma cmCase_of_bool {c : ℤ × ℤ × ℤ × ℤ} {d0 d1 d2 d3 : ℕ}
    (h : cmCaseBool c d0 d1 d2 d3 = true) : cmCase c d0 d1 d2 d3 := by
  simp only [cmCaseBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc, and_assoc,
    cmCase] at h ⊢
  exact h

/-- Exhaustive boolean classification of the 64 two-colorings of `K₄` by their Cayley–Menger
polynomial `cmCoeffs` and vertex degrees. -/
private lemma cmCoeffs_classify (b01 b02 b03 b12 b13 b23 : Bool) :
    cmCase (cmCoeffs b01 b02 b03 b12 b13 b23)
      (b01.toNat + b02.toNat + b03.toNat)
      (b01.toNat + b12.toNat + b13.toNat)
      (b02.toNat + b12.toNat + b23.toNat)
      (b03.toNat + b13.toNat + b23.toNat) := by
  apply cmCase_of_bool
  revert b01 b02 b03 b12 b13 b23
  decide

/-- For `s > 1`, `eval4 c s = 0` pins down the root equation for the 6 realizable
Cayley–Menger polynomials and rules out the 5 unrealizable ones. -/
private lemma eval4_k4_elim {s : ℝ} (hs : 1 < s) {c : ℤ × ℤ × ℤ × ℤ} (h0 : eval4 c s = 0) :
    (c = (0, 0, 8, -4) → s = 2) ∧
    (c = (0, 6, -2, 0) → s = 3) ∧
    (c = (0, 0, 6, -2) → s = 3) ∧
    (c = (-2, 4, 4, -2) → s ^ 2 - 3 * s + 1 = 0) ∧
    (c = (-2, 8, -2, 0) → s ^ 2 - 4 * s + 1 = 0) ∧
    (c = (0, -2, 8, -2) → s ^ 2 - 4 * s + 1 = 0) ∧
    c ≠ (4, 0, 0, 0) ∧ c ≠ (0, 0, 0, 4) ∧ c ≠ (-4, 8, 0, 0) ∧
    c ≠ (-2, 6, 0, 0) ∧ c ≠ (0, -2, 6, 0) := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0
    have hfac : s ^ 2 * (2 - s) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0
    nlinarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0
    have hfac : s ^ 2 * (3 - s) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · rintro rfl; simp only [eval4, Int.cast_ofNat, Int.cast_neg] at h0
    have hfac : (s + 1) * (s ^ 2 - 3 * s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0
    linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0
    have hfac : s * (s ^ 2 - 4 * s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat] at h0; linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat] at h0
    have : 0 < 4 * s ^ 3 := by positivity
    linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0; linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0; linarith
  · rintro rfl; simp only [eval4, Int.cast_zero, Int.cast_ofNat, Int.cast_neg] at h0; nlinarith

/-- Classification of four points in `ℝ²` whose pairwise squared distances lie in `{1, s}`
with `s > 1`: only four values of `s` are realizable, each with a rigid degree structure. -/
lemma k4_classify {p : Fin 4 → Plane} {s : ℝ} (hs : 1 < s)
    (hdist : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    (s = 2 ∧ (∑ i : Fin 4, sDeg p s i) = 4 ∧ ∀ i, sDeg p s i = 1) ∨
    (s = 3 ∧ ((∑ i : Fin 4, sDeg p s i) = 2 ∨
      ((∑ i : Fin 4, sDeg p s i) = 6 ∧ ∃ i, sDeg p s i = 0))) ∨
    (s ^ 2 - 3 * s + 1 = 0 ∧ (∑ i : Fin 4, sDeg p s i) = 6 ∧
      ∀ i, sDeg p s i = 1 ∨ sDeg p s i = 2) ∨
    (s ^ 2 - 4 * s + 1 = 0 ∧
      (((∑ i : Fin 4, sDeg p s i) = 4 ∧ ∃ i, sDeg p s i = 0) ∨
       ((∑ i : Fin 4, sDeg p s i) = 8 ∧ ∃ i, sDeg p s i = 3))) := by
  classical
  let b01 : Bool := decide (dist (p 0) (p 1) ^ 2 = s)
  let b02 : Bool := decide (dist (p 0) (p 2) ^ 2 = s)
  let b03 : Bool := decide (dist (p 0) (p 3) ^ 2 = s)
  let b12 : Bool := decide (dist (p 1) (p 2) ^ 2 = s)
  let b13 : Bool := decide (dist (p 1) (p 3) ^ 2 = s)
  let b23 : Bool := decide (dist (p 2) (p 3) ^ 2 = s)
  have hval : ∀ i j : Fin 4, i ≠ j →
      dist (p i) (p j) ^ 2 = if decide (dist (p i) (p j) ^ 2 = s) then s else 1 := by
    intro i j hij
    rcases hdist i j hij with h | h
    · have hne : (1 : ℝ) ≠ s := by linarith
      simp [h, hne]
    · simp [h]
  have heval0 : eval4 (cmCoeffs b01 b02 b03 b12 b13 b23) s = 0 := by
    rw [eval4_cmCoeffs,
      ← hval 0 1 (by decide), ← hval 0 2 (by decide), ← hval 0 3 (by decide),
      ← hval 1 2 (by decide), ← hval 1 3 (by decide), ← hval 2 3 (by decide)]
    exact cmPoly_eq_zero (p 0) (p 1) (p 2) (p 3)
  have hif : ∀ {P : Prop} [Decidable P] {b : Bool}, (b = true ↔ P) →
      (if P then 1 else 0) = b.toNat := by
    intro P _ b hb
    cases b <;> simp [← hb]
  have hb01 : b01 = true ↔ dist (p 0) (p 1) ^ 2 = s := by simp [b01]
  have hb02 : b02 = true ↔ dist (p 0) (p 2) ^ 2 = s := by simp [b02]
  have hb03 : b03 = true ↔ dist (p 0) (p 3) ^ 2 = s := by simp [b03]
  have hb12 : b12 = true ↔ dist (p 1) (p 2) ^ 2 = s := by simp [b12]
  have hb13 : b13 = true ↔ dist (p 1) (p 3) ^ 2 = s := by simp [b13]
  have hb23 : b23 = true ↔ dist (p 2) (p 3) ^ 2 = s := by simp [b23]
  have hb10 : b01 = true ↔ dist (p 1) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb01
  have hb20 : b02 = true ↔ dist (p 2) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb02
  have hb30 : b03 = true ↔ dist (p 3) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb03
  have hb21 : b12 = true ↔ dist (p 2) (p 1) ^ 2 = s := by rw [dist_comm]; exact hb12
  have hb31 : b13 = true ↔ dist (p 3) (p 1) ^ 2 = s := by rw [dist_comm]; exact hb13
  have hb32 : b23 = true ↔ dist (p 3) (p 2) ^ 2 = s := by rw [dist_comm]; exact hb23
  have hd0 : sDeg p s 0 = b01.toNat + b02.toNat + b03.toNat := by
    rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif hb01, hif hb02, hif hb03]
  have hd1 : sDeg p s 1 = b01.toNat + b12.toNat + b13.toNat := by
    rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif hb10, hif hb12, hif hb13]
  have hd2 : sDeg p s 2 = b02.toNat + b12.toNat + b23.toNat := by
    rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif hb20, hif hb21, hif hb23]
  have hd3 : sDeg p s 3 = b03.toNat + b13.toNat + b23.toNat := by
    rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif hb30, hif hb31, hif hb32]
  have hsum : (∑ i : Fin 4, sDeg p s i) =
      sDeg p s 0 + sDeg p s 1 + sDeg p s 2 + sDeg p s 3 := by
    rw [Fin.sum_univ_four]
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hn1, hn2, hn3, hn4, hn5⟩ := eval4_k4_elim hs heval0
  have hcls := cmCoeffs_classify b01 b02 b03 b12 b13 b23
  rw [← hd0, ← hd1, ← hd2, ← hd3] at hcls
  rcases hcls with
    ⟨hc, h0, h1, h2, h3⟩ |
    ⟨hc, hs2⟩ |
    ⟨hc, hs6, hz⟩ |
    ⟨hc, hs6, h0, h1, h2, h3⟩ |
    ⟨hc, hs4, hz⟩ |
    ⟨hc, hs8, h3⟩ |
    hc | hc | hc | hc | hc
  · exact Or.inl ⟨hr1 hc, by omega, fun i => by fin_cases i <;> assumption⟩
  · exact Or.inr (Or.inl ⟨hr2 hc, Or.inl (by omega)⟩)
  · refine Or.inr (Or.inl ⟨hr3 hc, Or.inr ⟨by omega, ?_⟩⟩)
    rcases hz with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hr4 hc, by omega, fun i => by fin_cases i <;> assumption⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hr5 hc, Or.inl ⟨by omega, ?_⟩⟩))
    rcases hz with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · refine Or.inr (Or.inr (Or.inr ⟨hr6 hc, Or.inr ⟨by omega, ?_⟩⟩))
    rcases h3 with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · exact absurd hc hn1
  · exact absurd hc hn2
  · exact absurd hc hn3
  · exact absurd hc hn4
  · exact absurd hc hn5

-- ### Section 3: Five-point classification by degree counting

/-- The 5-cycle adjacency relation on `Fin 5`. -/
abbrev isC5Edge (i j : Fin 5) : Prop :=
  ((i : ℕ) + 1) % 5 = (j : ℕ) ∨ ((j : ℕ) + 1) % 5 = (i : ℕ)

/-- Two points in `ℝ²` at the same distance from all three vertices of an equilateral
triangle (of positive side length) must coincide. -/
lemma eq_of_equidistant_from_equilateral {a b c u v : Plane} {r d : ℝ} (hr : 0 < r)
    (hab : dist a b ^ 2 = r) (hbc : dist b c ^ 2 = r) (hca : dist c a ^ 2 = r)
    (hua : dist u a ^ 2 = d) (hub : dist u b ^ 2 = d) (huc : dist u c ^ 2 = d)
    (hva : dist v a ^ 2 = d) (hvb : dist v b ^ 2 = d) (hvc : dist v c ^ 2 = d) :
    u = v := by
  sorry

/-- Every symmetric irreflexive 2-regular graph on `Fin 5` is isomorphic to the 5-cycle `C₅`. -/
lemma exists_c5_perm_of_two_regular (adj : Fin 5 → Fin 5 → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (hdeg : ∀ i, (Finset.univ.filter fun j => adj i j).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, adj (σ i) (σ j) ↔ isC5Edge i j := by
  sorry

/-- If five points in `ℝ²` have pairwise squared distances in `{1, s}` with `s > 1`, then
`s² - 3s + 1 = 0` and up to permutation the `s`-edges form the 5-cycle `C₅`. -/
lemma rescaled_two_dist_structure {p : Fin 5 → Plane} {s : ℝ} (hs : 1 < s)
    (hdist : ∀ i j : Fin 5, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    s ^ 2 - 3 * s + 1 = 0 ∧
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
      (isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = s) ∧
      (¬ isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = 1) := by
  sorry

/-- Every 5-point subset of `ℝ²` with at most 2 distinct distances admits a `Fin 5`
enumeration whose squared distances are `a² * s` on `C₅` and `a²` off `C₅`, where
`a > 0`, `s > 1`, and `s² - 3s + 1 = 0`. -/
lemma five_point_two_dist_structure {A : Finset Plane}
    (hcard : A.card = 5) (hdist : distinctDistances A ≤ 2) :
    ∃ (p : Fin 5 → Plane) (a s : ℝ),
      0 < a ∧ 1 < s ∧ s ^ 2 - 3 * s + 1 = 0 ∧
      Finset.univ.image p = A ∧
      ∀ i j : Fin 5, i ≠ j →
        (isC5Edge i j → dist (p i) (p j) ^ 2 = a ^ 2 * s) ∧
        (¬ isC5Edge i j → dist (p i) (p j) ^ 2 = a ^ 2) := by
  sorry

-- ### Section 4: Planar similarity extension and main theorem

/-- Two finite configurations in `ℝ²` with proportional pairwise distances (`c > 0`) and
non-collinear first three points are related by a global `DilationEquiv` of `ℝ²`. -/
lemma exists_dilationEquiv_of_dist_mul {n : ℕ} (hn : 3 ≤ n)
    (p q : Fin n → Plane) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i j : Fin n, dist (q i) (q j) = c * dist (p i) (p j))
    (hdet :
      (p ⟨1, by omega⟩ 0 - p ⟨0, by omega⟩ 0) * (p ⟨2, by omega⟩ 1 - p ⟨0, by omega⟩ 1) -
      (p ⟨1, by omega⟩ 1 - p ⟨0, by omega⟩ 1) * (p ⟨2, by omega⟩ 0 - p ⟨0, by omega⟩ 0) ≠ 0) :
    ∃ f : Plane ≃ᵈ Plane, ∀ i : Fin n, f (p i) = q i := by
  sorry

/-- Any two optimal 5-point configurations in `ℝ²` are similar (`Erdos91.UniqueMinimizer 5`). -/
theorem erdos_91_five : Erdos91.UniqueMinimizer 5 := by
  intro A B hA hB
  have hmin : minimalDistinctDistances Plane 5 ≤ 2 := minimalDistinctDistances_five_le_two
  obtain ⟨p, a, sA, ha, hsA, hpolyA, himgA, hdA⟩ :=
    five_point_two_dist_structure hA.1 (hA.2 ▸ hmin)
  obtain ⟨q, b, sB, hb, hsB, hpolyB, himgB, hdB⟩ :=
    five_point_two_dist_structure hB.1 (hB.2 ▸ hmin)
  have hsEq : sA = sB := by
    have hA2 : 2 < sA := by nlinarith
    have hB2 : 2 < sB := by nlinarith
    nlinarith
  subst hsEq
  have hc : 0 < b / a := div_pos hb ha
  have hdist_mul : ∀ i j : Fin 5, dist (q i) (q j) = (b / a) * dist (p i) (p j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hsq : dist (q i) (q j) ^ 2 = ((b / a) * dist (p i) (p j)) ^ 2 := by
        by_cases hc5 : isC5Edge i j
        · rw [(hdB i j hij).1 hc5, mul_pow, (hdA i j hij).1 hc5]
          field_simp
        · rw [(hdB i j hij).2 hc5, mul_pow, (hdA i j hij).2 hc5]
          field_simp
      exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)).mp hsq
  have hdet :
      (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) ≠ 0 := by
    have h01 : dist (p 0) (p 1) ^ 2 = a ^ 2 * sA :=
      (hdA 0 1 (by decide)).1 (Or.inl rfl)
    have h12 : dist (p 1) (p 2) ^ 2 = a ^ 2 * sA :=
      (hdA 1 2 (by decide)).1 (Or.inl rfl)
    have h02 : dist (p 0) (p 2) ^ 2 = a ^ 2 :=
      (hdA 0 2 (by decide)).2 (by decide)
    intro hzero
    have hsq_id :
        ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) ^ 2 =
          ((p 1 0 - p 0 0) ^ 2 + (p 1 1 - p 0 1) ^ 2) *
          ((p 2 0 - p 0 0) ^ 2 + (p 2 1 - p 0 1) ^ 2) -
          ((p 1 0 - p 0 0) * (p 2 0 - p 0 0) + (p 1 1 - p 0 1) * (p 2 1 - p 0 1)) ^ 2 := by
      ring
    have hd01' : (p 1 0 - p 0 0) ^ 2 + (p 1 1 - p 0 1) ^ 2 = a ^ 2 * sA := by
      rw [← h01, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq]; ring
    have hd02' : (p 2 0 - p 0 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 = a ^ 2 := by
      rw [← h02, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq]; ring
    have hd12' : (p 2 0 - p 1 0) ^ 2 + (p 2 1 - p 1 1) ^ 2 = a ^ 2 * sA := by
      rw [← h12, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq]; ring
    have hdot :
        2 * ((p 1 0 - p 0 0) * (p 2 0 - p 0 0) + (p 1 1 - p 0 1) * (p 2 1 - p 0 1)) = a ^ 2 := by
      linarith [hd01', hd02', hd12']
    have hpos : 0 < a ^ 4 * (4 * sA - 1) := by
      have : 0 < 4 * sA - 1 := by linarith
      positivity
    rw [hzero, hd01', hd02'] at hsq_id
    nlinarith
  obtain ⟨f, hf⟩ := exists_dilationEquiv_of_dist_mul (by omega) p q hc hdist_mul hdet
  refine ⟨f, ?_⟩
  rw [← himgA, ← himgB]
  ext y
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (hf i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, hf i⟩

example : ∀ (h : Erdos91.UniqueMinimizer 5), h = h := fun _ => rfl
example : (Erdos91.UniqueMinimizer 5) = (let _ := @Erdos91.erdos_91.variants.five; Erdos91.UniqueMinimizer 5) := rfl

end Erdos91Five
