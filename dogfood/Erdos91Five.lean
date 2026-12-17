/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean (Apache-2.0):
`Erdos91.erdos_91.variants.five : UniqueMinimizer 5` — for `n = 5`, all 5-point subsets
of `ℝ²` minimizing the number of distinct distances are similar (the regular pentagon).

次: Finish（一般補題を `dogfood/Memo/` へ移動して `verify`）。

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
  have hsq : ∀ x y : Plane, dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [hsq] at hab hbc hca hua hub huc hva hvb hvc
  have hlin1 : (a 0 - b 0) * (u 0 - v 0) + (a 1 - b 1) * (u 1 - v 1) = 0 := by
    have h1 : 2 * ((a 0 - b 0) * (u 0 - v 0) + (a 1 - b 1) * (u 1 - v 1)) =
        ((u 0 - b 0) ^ 2 + (u 1 - b 1) ^ 2) - ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) -
        ((v 0 - b 0) ^ 2 + (v 1 - b 1) ^ 2) + ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) := by ring
    linarith
  have hlin2 : (a 0 - c 0) * (u 0 - v 0) + (a 1 - c 1) * (u 1 - v 1) = 0 := by
    have h2 : 2 * ((a 0 - c 0) * (u 0 - v 0) + (a 1 - c 1) * (u 1 - v 1)) =
        ((u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2) - ((u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2) -
        ((v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2) + ((v 0 - a 0) ^ 2 + (v 1 - a 1) ^ 2) := by ring
    linarith
  have hdet : (a 0 - b 0) * (a 1 - c 1) - (a 1 - b 1) * (a 0 - c 0) ≠ 0 := by
    intro h0
    have hdot : 2 * ((a 0 - b 0) * (a 0 - c 0) + (a 1 - b 1) * (a 1 - c 1)) = r := by
      have hid : 2 * ((a 0 - b 0) * (a 0 - c 0) + (a 1 - b 1) * (a 1 - c 1)) =
          ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) + ((c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2) -
          ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) := by ring
      linarith
    have hac : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 = r := by
      have hid : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 = (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 := by ring
      linarith
    have hlag :
        4 * ((a 0 - b 0) * (a 1 - c 1) - (a 1 - b 1) * (a 0 - c 0)) ^ 2 =
          4 * (((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2)) -
          (2 * ((a 0 - b 0) * (a 0 - c 0) + (a 1 - b 1) * (a 1 - c 1))) ^ 2 := by ring
    rw [h0, hab, hac, hdot] at hlag
    nlinarith only [hr, hlag]
  have ⟨hx, hy⟩ := AquiferMemo.eq_zero_of_two_linear hlin1 hlin2 hdet
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

/-- Every symmetric irreflexive 2-regular graph on `Fin 5` is isomorphic to the 5-cycle `C₅`. -/
lemma exists_c5_perm_of_two_regular (adj : Fin 5 → Fin 5 → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (hdeg : ∀ i, (Finset.univ.filter fun j => adj i j).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, adj (σ i) (σ j) ↔ isC5Edge i j := by
  have hnb : ∀ x : Fin 5, ∃ y z : Fin 5, y ≠ z ∧ ∀ j, adj x j ↔ j = y ∨ j = z := by
    intro x
    obtain ⟨y, z, hyz, hset⟩ := Finset.card_eq_two.mp (hdeg x)
    refine ⟨y, z, hyz, fun j => ?_⟩
    have := Finset.ext_iff.mp hset j
    simpa using this
  have hnb_other : ∀ {x u : Fin 5}, adj x u → ∃ w, w ≠ u ∧ ∀ j, adj x j ↔ j = u ∨ j = w := by
    intro x u hxu
    obtain ⟨a, b, hab, h⟩ := hnb x
    rcases (h u).mp hxu with rfl | rfl
    · exact ⟨b, hab.symm, h⟩
    · exact ⟨a, hab, fun j => (h j).trans or_comm⟩
  have hnb_pair : ∀ {x u v : Fin 5}, u ≠ v → adj x u → adj x v →
      ∀ j, adj x j ↔ j = u ∨ j = v := by
    intro x u v huv hxu hxv
    obtain ⟨w, hwu, hw⟩ := hnb_other hxu
    have hvw : v = w := by
      rcases (hw v).mp hxv with rfl | rfl
      · exact absurd rfl huv
      · rfl
    subst hvw
    exact hw
  obtain ⟨v1, v4, hv14, h0⟩ := hnb 0
  have h01 : adj 0 v1 := (h0 v1).mpr (Or.inl rfl)
  have h04 : adj 0 v4 := (h0 v4).mpr (Or.inr rfl)
  have hv1_0 : v1 ≠ 0 := fun h => hirr 0 (h ▸ h01)
  have hv4_0 : v4 ≠ 0 := fun h => hirr 0 (h ▸ h04)
  obtain ⟨v2, hv2_0, h1⟩ := hnb_other (hsym 0 v1 h01)
  have h12 : adj v1 v2 := (h1 v2).mpr (Or.inr rfl)
  have hv2_1 : v2 ≠ v1 := fun h => hirr v1 (h ▸ h12)
  obtain ⟨v3, hv3_0, h4⟩ := hnb_other (hsym 0 v4 h04)
  have h43 : adj v4 v3 := (h4 v3).mpr (Or.inr rfl)
  have hv3_4 : v3 ≠ v4 := fun h => hirr v4 (h ▸ h43)
  have hv2_4 : v2 ≠ v4 := by
    intro heq
    subst v2
    have h41 : adj v4 v1 := hsym v1 v4 h12
    have h4' : ∀ j, adj v4 j ↔ j = 0 ∨ j = v1 := hnb_pair hv1_0.symm (hsym 0 v4 h04) h41
    let S : Finset (Fin 5) := {0, v1, v4}
    have hScard : S.card = 3 := by
      simp [S, hv1_0.symm, hv4_0.symm, hv14]
    have hex : ∃ w : Fin 5, w ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ S := fun w _ => hall w
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, hScard] at this
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨x, y, hxy, hwnb⟩ := hnb w
    have hwx : adj w x := (hwnb x).mpr (Or.inl rfl)
    have hwy : adj w y := (hwnb y).mpr (Or.inr rfl)
    have hw_not_nb : ∀ z ∈ S, ¬ adj w z := by
      intro z hz hwz
      have hzw : adj z w := hsym w z hwz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rcases (h0 w).mp hzw with rfl | rfl <;> simp [S] at hw
      · rcases (h1 w).mp hzw with rfl | rfl <;> simp [S] at hw
      · rcases (h4' w).mp hzw with rfl | rfl <;> simp [S] at hw
    have hxS : x ∉ S := fun hx => hw_not_nb x hx hwx
    have hyS : y ∉ S := fun hy => hw_not_nb y hy hwy
    have hxw : x ≠ w := fun h => hirr w (h ▸ hwx)
    have hyw : y ≠ w := fun h => hirr w (h ▸ hwy)
    let T : Finset (Fin 5) := {w, x, y}
    have hTcard : T.card = 3 := by simp [T, hxw.symm, hyw.symm, hxy]
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_right]
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle : (S ∪ T).card ≤ 5 := by
      simpa using Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard] at hle
    omega
  have hv3_1 : v3 ≠ v1 := by
    intro heq
    subst v3
    have h14 : adj v1 v4 := hsym v4 v1 h43
    rcases (h1 v4).mp h14 with h | h
    · exact hv4_0 h
    · exact hv2_4 h.symm
  have hv3_2 : v3 ≠ v2 := by
    intro heq
    subst v3
    have h2' : ∀ j, adj v2 j ↔ j = v1 ∨ j = v4 :=
      hnb_pair hv14 (hsym v1 v2 h12) (hsym v4 v2 h43)
    let S : Finset (Fin 5) := {0, v1, v2, v4}
    have hScard : S.card = 4 := by
      simp [S, hv1_0.symm, hv2_0.symm, hv4_0.symm, hv2_1.symm, hv14, hv2_4]
    have hex : ∃ w : Fin 5, w ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ S := fun w _ => hall w
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, hScard] at this
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨x, _, _, hwnb⟩ := hnb w
    have hwx : adj w x := (hwnb x).mpr (Or.inl rfl)
    have hxw : adj x w := hsym w x hwx
    have hne : x ≠ w := fun h => hirr w (h ▸ hwx)
    have hxS : x ∈ S := by
      by_contra hx
      have hcard5 : (insert w S).card = 5 := by rw [Finset.card_insert_of_notMem hw, hScard]
      have hall : insert w S = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard5, Fintype.card_fin])
      have : x ∈ insert w S := hall ▸ Finset.mem_univ x
      simp only [Finset.mem_insert] at this
      rcases this with rfl | hmem
      · exact hne rfl
      · exact hx hmem
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl
    · rcases (h0 w).mp hxw with rfl | rfl <;> simp [S] at hw
    · rcases (h1 w).mp hxw with rfl | rfl <;> simp [S] at hw
    · rcases (h2' w).mp hxw with rfl | rfl <;> simp [S] at hw
    · rcases (h4 w).mp hxw with rfl | rfl <;> simp [S] at hw
  let f : Fin 5 → Fin 5 := ![0, v1, v2, v3, v4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp [f] at hij <;>
      first | rfl | exact absurd hij hv1_0.symm | exact absurd hij hv2_0.symm |
              exact absurd hij hv3_0.symm | exact absurd hij hv4_0.symm |
              exact absurd hij hv1_0 | exact absurd hij hv2_0 |
              exact absurd hij hv3_0 | exact absurd hij hv4_0 |
              exact absurd hij hv2_1.symm | exact absurd hij hv3_1.symm |
              exact absurd hij hv14 | exact absurd hij hv2_1 |
              exact absurd hij hv3_2.symm | exact absurd hij hv2_4 |
              exact absurd hij hv3_1 | exact absurd hij hv3_2 |
              exact absurd hij hv3_4 | exact absurd hij hv14.symm |
              exact absurd hij hv2_4.symm | exact absurd hij hv3_4.symm
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  obtain ⟨w, hw1, h2w⟩ := hnb_other (hsym v1 v2 h12)
  have hw_eq : w = v3 := by
    have h2w' : adj v2 w := (h2w w).mpr (Or.inr rfl)
    obtain ⟨k, hk⟩ := σ.surjective w
    have hk' : f k = w := hk
    fin_cases k <;> dsimp [f] at hk'
    · subst hk'
      rcases (h0 v2).mp (hsym v2 0 h2w') with h | h
      · exact absurd h hv2_1
      · exact absurd h hv2_4
    · exact absurd hk'.symm hw1
    · exact absurd (hk' ▸ h2w') (hirr v2)
    · exact hk'.symm
    · subst hk'
      rcases (h4 v2).mp (hsym v2 v4 h2w') with h | h
      · exact absurd h hv2_0
      · exact absurd h hv3_2.symm
  subst w
  have h23 : adj v2 v3 := (h2w v3).mpr (Or.inr rfl)
  have h3 : ∀ j, adj v3 j ↔ j = v2 ∨ j = v4 :=
    hnb_pair hv2_4 (hsym v2 v3 h23) (hsym v4 v3 h43)
  refine ⟨σ, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [σ, f, isC5Edge, h0, h1, h2w, h3, h4,
      hv1_0, hv2_0, hv3_0, hv4_0, hv1_0.symm, hv2_0.symm, hv3_0.symm, hv4_0.symm,
      hv2_1, hv2_1.symm, hv3_1, hv3_1.symm, hv14, hv14.symm,
      hv3_2, hv3_2.symm, hv2_4, hv2_4.symm, hv3_4, hv3_4.symm]

/-- Helper expressing the four `sDeg` values of a 4-point configuration in terms of
6 edge booleans. -/
private lemma sDeg_four_eq {q : Fin 4 → Plane} {s : ℝ}
    {e01 e02 e03 e12 e13 e23 : Bool}
    (h01 : e01 = true ↔ dist (q 0) (q 1) ^ 2 = s)
    (h02 : e02 = true ↔ dist (q 0) (q 2) ^ 2 = s)
    (h03 : e03 = true ↔ dist (q 0) (q 3) ^ 2 = s)
    (h12 : e12 = true ↔ dist (q 1) (q 2) ^ 2 = s)
    (h13 : e13 = true ↔ dist (q 1) (q 3) ^ 2 = s)
    (h23 : e23 = true ↔ dist (q 2) (q 3) ^ 2 = s) :
    sDeg q s 0 = e01.toNat + e02.toNat + e03.toNat ∧
    sDeg q s 1 = e01.toNat + e12.toNat + e13.toNat ∧
    sDeg q s 2 = e02.toNat + e12.toNat + e23.toNat ∧
    sDeg q s 3 = e03.toNat + e13.toNat + e23.toNat := by
  classical
  have hif : ∀ {P : Prop} [Decidable P] {b : Bool}, (b = true ↔ P) →
      (if P then 1 else 0) = b.toNat := by
    intro P _ b hb
    cases b <;> simp [← hb]
  have h10 : e01 = true ↔ dist (q 1) (q 0) ^ 2 = s := by rw [dist_comm]; exact h01
  have h20 : e02 = true ↔ dist (q 2) (q 0) ^ 2 = s := by rw [dist_comm]; exact h02
  have h30 : e03 = true ↔ dist (q 3) (q 0) ^ 2 = s := by rw [dist_comm]; exact h03
  have h21 : e12 = true ↔ dist (q 2) (q 1) ^ 2 = s := by rw [dist_comm]; exact h12
  have h31 : e13 = true ↔ dist (q 3) (q 1) ^ 2 = s := by rw [dist_comm]; exact h13
  have h32 : e23 = true ↔ dist (q 3) (q 2) ^ 2 = s := by rw [dist_comm]; exact h23
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif h01, hif h02, hif h03]
  · rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif h10, hif h12, hif h13]
  · rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif h20, hif h21, hif h23]
  · rw [sDeg, Finset.card_filter, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
    rw [hif h30, hif h31, hif h32]

/-- Boolean checker for the `s = 3` degree condition on a `K₄`. -/
private def k4Case2Bool (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let d0 := e01.toNat + e02.toNat + e03.toNat
  let d1 := e01.toNat + e12.toNat + e13.toNat
  let d2 := e02.toNat + e12.toNat + e23.toNat
  let d3 := e03.toNat + e13.toNat + e23.toNat
  let sum := d0 + d1 + d2 + d3
  (sum == 2) || (sum == 6 && (d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0))

/-- Boolean checker for the `s² - 4s + 1 = 0` degree condition on a `K₄`. -/
private def k4Case4Bool (e01 e02 e03 e12 e13 e23 : Bool) : Bool :=
  let d0 := e01.toNat + e02.toNat + e03.toNat
  let d1 := e01.toNat + e12.toNat + e13.toNat
  let d2 := e02.toNat + e12.toNat + e23.toNat
  let d3 := e03.toNat + e13.toNat + e23.toNat
  let sum := d0 + d1 + d2 + d3
  (sum == 4 && (d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0)) ||
  (sum == 8 && (d0 == 3 || d1 == 3 || d2 == 3 || d3 == 3))

/-- Boolean checker asserting that a 2-coloring of `K₅` contains a `true`-triangle
whose complementary pair of vertices are both `false`-adjacent to all three triangle vertices. -/
private def k5HasK3PairBool (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) : Bool :=
  (b23 && b24 && b34 && !b02 && !b03 && !b04 && !b12 && !b13 && !b14) ||
  (b13 && b14 && b34 && !b01 && !b03 && !b04 && !b12 && !b23 && !b24) ||
  (b12 && b14 && b24 && !b01 && !b02 && !b04 && !b13 && !b23 && !b34) ||
  (b12 && b13 && b23 && !b01 && !b02 && !b03 && !b14 && !b24 && !b34) ||
  (b03 && b04 && b34 && !b01 && !b13 && !b14 && !b02 && !b23 && !b24) ||
  (b02 && b04 && b24 && !b01 && !b12 && !b14 && !b03 && !b23 && !b34) ||
  (b02 && b03 && b23 && !b01 && !b12 && !b13 && !b04 && !b24 && !b34) ||
  (b01 && b04 && b14 && !b02 && !b12 && !b24 && !b03 && !b13 && !b34) ||
  (b01 && b03 && b13 && !b02 && !b12 && !b23 && !b04 && !b14 && !b34) ||
  (b01 && b02 && b12 && !b03 && !b13 && !b23 && !b04 && !b14 && !b24)

/-- No 2-coloring of `K₅` satisfies the `s² - 4s + 1 = 0` condition on all five `K₄` subgraphs. -/
private lemma k5_case4_impossible (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) :
    (k4Case4Bool b12 b13 b14 b23 b24 b34 &&
     k4Case4Bool b02 b03 b04 b23 b24 b34 &&
     k4Case4Bool b01 b03 b04 b13 b14 b34 &&
     k4Case4Bool b01 b02 b04 b12 b14 b24 &&
     k4Case4Bool b01 b02 b03 b12 b13 b23) = false := by
  revert b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
  decide

/-- Every 2-coloring of `K₅` satisfying the `s = 3` condition on all five `K₄` subgraphs
contains a `true`-triangle whose two remaining vertices have only `false`-edges to it. -/
private lemma k5_case2_has_k3_pair (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool) :
    (!(k4Case2Bool b12 b13 b14 b23 b24 b34 &&
       k4Case2Bool b02 b03 b04 b23 b24 b34 &&
       k4Case2Bool b01 b03 b04 b13 b14 b34 &&
       k4Case2Bool b01 b02 b04 b12 b14 b24 &&
       k4Case2Bool b01 b02 b03 b12 b13 b23) ||
      k5HasK3PairBool b01 b02 b03 b04 b12 b13 b14 b23 b24 b34) = true := by
  revert b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
  decide

/-- Convert the `s = 3` degree condition on a `K₄` to `k4Case2Bool = true`. -/
private lemma k4Case2Bool_of_sDeg {q : Fin 4 → Plane} {s : ℝ}
    {e01 e02 e03 e12 e13 e23 : Bool}
    (hd : sDeg q s 0 = e01.toNat + e02.toNat + e03.toNat ∧
          sDeg q s 1 = e01.toNat + e12.toNat + e13.toNat ∧
          sDeg q s 2 = e02.toNat + e12.toNat + e23.toNat ∧
          sDeg q s 3 = e03.toNat + e13.toNat + e23.toNat)
    (hc : (∑ i : Fin 4, sDeg q s i) = 2 ∨
          ((∑ i : Fin 4, sDeg q s i) = 6 ∧ ∃ i, sDeg q s i = 0)) :
    k4Case2Bool e01 e02 e03 e12 e13 e23 = true := by
  obtain ⟨h0, h1, h2, h3⟩ := hd
  rw [Fin.sum_univ_four] at hc
  simp only [k4Case2Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hc with h2' | ⟨h6', ⟨i, hi⟩⟩
  · left; omega
  · right
    refine ⟨by omega, ?_⟩
    fin_cases i
    · left; left; left; change sDeg q s 0 = 0 at hi; omega
    · left; left; right; change sDeg q s 1 = 0 at hi; omega
    · left; right; change sDeg q s 2 = 0 at hi; omega
    · right; change sDeg q s 3 = 0 at hi; omega

/-- Convert the `s² - 4s + 1 = 0` degree condition on a `K₄` to `k4Case4Bool = true`. -/
private lemma k4Case4Bool_of_sDeg {q : Fin 4 → Plane} {s : ℝ}
    {e01 e02 e03 e12 e13 e23 : Bool}
    (hd : sDeg q s 0 = e01.toNat + e02.toNat + e03.toNat ∧
          sDeg q s 1 = e01.toNat + e12.toNat + e13.toNat ∧
          sDeg q s 2 = e02.toNat + e12.toNat + e23.toNat ∧
          sDeg q s 3 = e03.toNat + e13.toNat + e23.toNat)
    (hc : ((∑ i : Fin 4, sDeg q s i) = 4 ∧ ∃ i, sDeg q s i = 0) ∨
          ((∑ i : Fin 4, sDeg q s i) = 8 ∧ ∃ i, sDeg q s i = 3)) :
    k4Case4Bool e01 e02 e03 e12 e13 e23 = true := by
  obtain ⟨h0, h1, h2, h3⟩ := hd
  rw [Fin.sum_univ_four] at hc
  simp only [k4Case4Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hc with ⟨h4', ⟨i, hi⟩⟩ | ⟨h8', ⟨i, hi⟩⟩
  · left
    refine ⟨by omega, ?_⟩
    fin_cases i
    · left; left; left; change sDeg q s 0 = 0 at hi; omega
    · left; left; right; change sDeg q s 1 = 0 at hi; omega
    · left; right; change sDeg q s 2 = 0 at hi; omega
    · right; change sDeg q s 3 = 0 at hi; omega
  · right
    refine ⟨by omega, ?_⟩
    fin_cases i
    · left; left; left; change sDeg q s 0 = 3 at hi; omega
    · left; left; right; change sDeg q s 1 = 3 at hi; omega
    · left; right; change sDeg q s 2 = 3 at hi; omega
    · right; change sDeg q s 3 = 3 at hi; omega

/-- Five `K₄` subgraphs of `K₅` cannot all have degree sum `4` (`6 E = 20`). -/
private lemma no_k5_sum4 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : ℕ)
    (h0 : (a12 + a13 + a14) + (a12 + a23 + a24) + (a13 + a23 + a34) + (a14 + a24 + a34) = 4)
    (h1 : (a02 + a03 + a04) + (a02 + a23 + a24) + (a03 + a23 + a34) + (a04 + a24 + a34) = 4)
    (h2 : (a01 + a03 + a04) + (a01 + a13 + a14) + (a03 + a13 + a34) + (a04 + a14 + a34) = 4)
    (h3 : (a01 + a02 + a04) + (a01 + a12 + a14) + (a02 + a12 + a24) + (a04 + a14 + a24) = 4)
    (h4 : (a01 + a02 + a03) + (a01 + a12 + a13) + (a02 + a12 + a23) + (a03 + a13 + a23) = 4) :
    False := by omega

/-- If all five `K₄` subgraphs of `K₅` have degree sum `6`, every vertex of `K₅` has degree `2`. -/
private lemma k5_two_reg_of_sum6 (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : ℕ)
    (h0 : (a12 + a13 + a14) + (a12 + a23 + a24) + (a13 + a23 + a34) + (a14 + a24 + a34) = 6)
    (h1 : (a02 + a03 + a04) + (a02 + a23 + a24) + (a03 + a23 + a34) + (a04 + a24 + a34) = 6)
    (h2 : (a01 + a03 + a04) + (a01 + a13 + a14) + (a03 + a13 + a34) + (a04 + a14 + a34) = 6)
    (h3 : (a01 + a02 + a04) + (a01 + a12 + a14) + (a02 + a12 + a24) + (a04 + a14 + a24) = 6)
    (h4 : (a01 + a02 + a03) + (a01 + a12 + a13) + (a02 + a12 + a23) + (a03 + a13 + a23) = 6) :
    a01 + a02 + a03 + a04 = 2 ∧
    a01 + a12 + a13 + a14 = 2 ∧
    a02 + a12 + a23 + a24 = 2 ∧
    a03 + a13 + a23 + a34 = 2 ∧
    a04 + a14 + a24 + a34 = 2 := by omega

/-- If five points in `ℝ²` have pairwise squared distances in `{1, s}` with `s > 1`, then
`s² - 3s + 1 = 0` and up to permutation the `s`-edges form the 5-cycle `C₅`. -/
lemma rescaled_two_dist_structure {p : Fin 5 → Plane} {s : ℝ} (hs : 1 < s)
    (hdist : ∀ i j : Fin 5, i ≠ j → dist (p i) (p j) ^ 2 = 1 ∨ dist (p i) (p j) ^ 2 = s) :
    s ^ 2 - 3 * s + 1 = 0 ∧
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j →
      (isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = s) ∧
      (¬ isC5Edge i j → dist (p (σ i)) (p (σ j)) ^ 2 = 1) := by
  classical
  let b01 : Bool := decide (dist (p 0) (p 1) ^ 2 = s)
  let b02 : Bool := decide (dist (p 0) (p 2) ^ 2 = s)
  let b03 : Bool := decide (dist (p 0) (p 3) ^ 2 = s)
  let b04 : Bool := decide (dist (p 0) (p 4) ^ 2 = s)
  let b12 : Bool := decide (dist (p 1) (p 2) ^ 2 = s)
  let b13 : Bool := decide (dist (p 1) (p 3) ^ 2 = s)
  let b14 : Bool := decide (dist (p 1) (p 4) ^ 2 = s)
  let b23 : Bool := decide (dist (p 2) (p 3) ^ 2 = s)
  let b24 : Bool := decide (dist (p 2) (p 4) ^ 2 = s)
  let b34 : Bool := decide (dist (p 3) (p 4) ^ 2 = s)
  have hb01 : b01 = true ↔ dist (p 0) (p 1) ^ 2 = s := by simp [b01]
  have hb02 : b02 = true ↔ dist (p 0) (p 2) ^ 2 = s := by simp [b02]
  have hb03 : b03 = true ↔ dist (p 0) (p 3) ^ 2 = s := by simp [b03]
  have hb04 : b04 = true ↔ dist (p 0) (p 4) ^ 2 = s := by simp [b04]
  have hb12 : b12 = true ↔ dist (p 1) (p 2) ^ 2 = s := by simp [b12]
  have hb13 : b13 = true ↔ dist (p 1) (p 3) ^ 2 = s := by simp [b13]
  have hb14 : b14 = true ↔ dist (p 1) (p 4) ^ 2 = s := by simp [b14]
  have hb23 : b23 = true ↔ dist (p 2) (p 3) ^ 2 = s := by simp [b23]
  have hb24 : b24 = true ↔ dist (p 2) (p 4) ^ 2 = s := by simp [b24]
  have hb34 : b34 = true ↔ dist (p 3) (p 4) ^ 2 = s := by simp [b34]
  have hfalse : ∀ {i j : Fin 5}, i ≠ j → decide (dist (p i) (p j) ^ 2 = s) = false →
      dist (p i) (p j) ^ 2 = 1 := by
    intro i j hij hf
    rcases hdist i j hij with h | h
    · exact h
    · simp [h] at hf
  have hsub_dist : ∀ (f : Fin 4 → Fin 5), Function.Injective f →
      ∀ i j : Fin 4, i ≠ j →
        dist ((p ∘ f) i) ((p ∘ f) j) ^ 2 = 1 ∨ dist ((p ∘ f) i) ((p ∘ f) j) ^ 2 = s :=
    fun f hf i j hij => hdist (f i) (f j) (hf.ne hij)
  let f0 : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  let f1 : Fin 4 → Fin 5 := ![0, 2, 3, 4]
  let f2 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  let f3 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  let f4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  have hk0 := k4_classify hs (hsub_dist f0 (by decide))
  have hk1 := k4_classify hs (hsub_dist f1 (by decide))
  have hk2 := k4_classify hs (hsub_dist f2 (by decide))
  have hk3 := k4_classify hs (hsub_dist f3 (by decide))
  have hk4 := k4_classify hs (hsub_dist f4 (by decide))
  have hd0 := sDeg_four_eq (q := p ∘ f0) hb12 hb13 hb14 hb23 hb24 hb34
  have hd1 := sDeg_four_eq (q := p ∘ f1) hb02 hb03 hb04 hb23 hb24 hb34
  have hd2 := sDeg_four_eq (q := p ∘ f2) hb01 hb03 hb04 hb13 hb14 hb34
  have hd3 := sDeg_four_eq (q := p ∘ f3) hb01 hb02 hb04 hb12 hb14 hb24
  have hd4 := sDeg_four_eq (q := p ∘ f4) hb01 hb02 hb03 hb12 hb13 hb23
  have hsum4 : ∀ q : Fin 4 → Plane,
      (∑ i : Fin 4, sDeg q s i) = sDeg q s 0 + sDeg q s 1 + sDeg q s 2 + sDeg q s 3 :=
    fun q => Fin.sum_univ_four _
  rcases hk0 with ⟨hs2, hs0, _⟩ | ⟨hs3, hc0⟩ | ⟨hpoly, hs0, _⟩ | ⟨hpoly4, hc0⟩
  · -- Case `s = 2`: sum of the five `K₄` degree sums is `20 = 6 * E`, impossible.
    have hs1 : (∑ i : Fin 4, sDeg (p ∘ f1) s i) = 4 := by
      rcases hk1 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs2, h]
    have hs2' : (∑ i : Fin 4, sDeg (p ∘ f2) s i) = 4 := by
      rcases hk2 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs2, h]
    have hs3' : (∑ i : Fin 4, sDeg (p ∘ f3) s i) = 4 := by
      rcases hk3 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs2, h]
    have hs4' : (∑ i : Fin 4, sDeg (p ∘ f4) s i) = 4 := by
      rcases hk4 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs2, h]
    rw [hsum4, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2] at hs0
    rw [hsum4, hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2] at hs1
    rw [hsum4, hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2] at hs2'
    rw [hsum4, hd3.1, hd3.2.1, hd3.2.2.1, hd3.2.2.2] at hs3'
    rw [hsum4, hd4.1, hd4.2.1, hd4.2.2.1, hd4.2.2.2] at hs4'
    exact absurd (no_k5_sum4 _ _ _ _ _ _ _ _ _ _ hs0 hs1 hs2' hs3' hs4') id
  · -- Case `s = 3`: must contain a `K₃` with two vertices equidistant (`1`) from all three.
    have hc1 : (∑ i : Fin 4, sDeg (p ∘ f1) s i) = 2 ∨
        ((∑ i : Fin 4, sDeg (p ∘ f1) s i) = 6 ∧ ∃ i, sDeg (p ∘ f1) s i = 0) := by
      rcases hk1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs3, h]
    have hc2 : (∑ i : Fin 4, sDeg (p ∘ f2) s i) = 2 ∨
        ((∑ i : Fin 4, sDeg (p ∘ f2) s i) = 6 ∧ ∃ i, sDeg (p ∘ f2) s i = 0) := by
      rcases hk2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs3, h]
    have hc3 : (∑ i : Fin 4, sDeg (p ∘ f3) s i) = 2 ∨
        ((∑ i : Fin 4, sDeg (p ∘ f3) s i) = 6 ∧ ∃ i, sDeg (p ∘ f3) s i = 0) := by
      rcases hk3 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs3, h]
    have hc4 : (∑ i : Fin 4, sDeg (p ∘ f4) s i) = 2 ∨
        ((∑ i : Fin 4, sDeg (p ∘ f4) s i) = 6 ∧ ∃ i, sDeg (p ∘ f4) s i = 0) := by
      rcases hk4 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hs3, h]
    have hb := k5_case2_has_k3_pair b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
    rw [k4Case2Bool_of_sDeg hd0 hc0, k4Case2Bool_of_sDeg hd1 hc1, k4Case2Bool_of_sDeg hd2 hc2,
      k4Case2Bool_of_sDeg hd3 hc3, k4Case2Bool_of_sDeg hd4 hc4] at hb
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hb
    have hcontra : ∀ a b c u v : Fin 5, u ≠ v →
        dist (p a) (p b) ^ 2 = s → dist (p b) (p c) ^ 2 = s → dist (p c) (p a) ^ 2 = s →
        dist (p u) (p a) ^ 2 = 1 → dist (p u) (p b) ^ 2 = 1 → dist (p u) (p c) ^ 2 = 1 →
        dist (p v) (p a) ^ 2 = 1 → dist (p v) (p b) ^ 2 = 1 → dist (p v) (p c) ^ 2 = 1 →
        False := by
      intro a b c u v huv hab hbc hca hua hub huc hva hvb hvc
      have heq : p u = p v :=
        eq_of_equidistant_from_equilateral (by linarith) hab hbc hca hua hub huc hva hvb hvc
      have h0 : dist (p u) (p v) ^ 2 = 0 := by simp [heq]
      rcases hdist u v huv with h | h <;> linarith
    have hsym_sq : ∀ x y : Plane, dist x y ^ 2 = dist y x ^ 2 := fun x y => by rw [dist_comm]
    simp only [k5HasK3PairBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      or_assoc] at hb
    exfalso
    rcases hb with
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
      ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    · exact hcontra 2 3 4 0 1 (by decide) (hb23.mp h1) (hb34.mp h3)
        (hsym_sq _ _ ▸ hb24.mp h2) (hfalse (by decide) h4) (hfalse (by decide) h5)
        (hfalse (by decide) h6) (hfalse (by decide) h7) (hfalse (by decide) h8)
        (hfalse (by decide) h9)
    · exact hcontra 1 3 4 0 2 (by decide) (hb13.mp h1) (hb34.mp h3)
        (hsym_sq _ _ ▸ hb14.mp h2) (hfalse (by decide) h4) (hfalse (by decide) h5)
        (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hfalse (by decide) h8) (hfalse (by decide) h9)
    · exact hcontra 1 2 4 0 3 (by decide) (hb12.mp h1) (hb24.mp h3)
        (hsym_sq _ _ ▸ hb14.mp h2) (hfalse (by decide) h4) (hfalse (by decide) h5)
        (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hsym_sq _ _ ▸ hfalse (by decide) h8) (hfalse (by decide) h9)
    · exact hcontra 1 2 3 0 4 (by decide) (hb12.mp h1) (hb23.mp h3)
        (hsym_sq _ _ ▸ hb13.mp h2) (hfalse (by decide) h4) (hfalse (by decide) h5)
        (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hsym_sq _ _ ▸ hfalse (by decide) h8) (hsym_sq _ _ ▸ hfalse (by decide) h9)
    · exact hcontra 0 3 4 1 2 (by decide) (hb03.mp h1) (hb34.mp h3)
        (hsym_sq _ _ ▸ hb04.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hfalse (by decide) h5) (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hfalse (by decide) h8) (hfalse (by decide) h9)
    · exact hcontra 0 2 4 1 3 (by decide) (hb02.mp h1) (hb24.mp h3)
        (hsym_sq _ _ ▸ hb04.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hfalse (by decide) h5) (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hsym_sq _ _ ▸ hfalse (by decide) h8) (hfalse (by decide) h9)
    · exact hcontra 0 2 3 1 4 (by decide) (hb02.mp h1) (hb23.mp h3)
        (hsym_sq _ _ ▸ hb03.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hfalse (by decide) h5) (hfalse (by decide) h6) (hsym_sq _ _ ▸ hfalse (by decide) h7)
        (hsym_sq _ _ ▸ hfalse (by decide) h8) (hsym_sq _ _ ▸ hfalse (by decide) h9)
    · exact hcontra 0 1 4 2 3 (by decide) (hb01.mp h1) (hb14.mp h3)
        (hsym_sq _ _ ▸ hb04.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hsym_sq _ _ ▸ hfalse (by decide) h5) (hfalse (by decide) h6)
        (hsym_sq _ _ ▸ hfalse (by decide) h7) (hsym_sq _ _ ▸ hfalse (by decide) h8)
        (hfalse (by decide) h9)
    · exact hcontra 0 1 3 2 4 (by decide) (hb01.mp h1) (hb13.mp h3)
        (hsym_sq _ _ ▸ hb03.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hsym_sq _ _ ▸ hfalse (by decide) h5) (hfalse (by decide) h6)
        (hsym_sq _ _ ▸ hfalse (by decide) h7) (hsym_sq _ _ ▸ hfalse (by decide) h8)
        (hsym_sq _ _ ▸ hfalse (by decide) h9)
    · exact hcontra 0 1 2 3 4 (by decide) (hb01.mp h1) (hb12.mp h3)
        (hsym_sq _ _ ▸ hb02.mp h2) (hsym_sq _ _ ▸ hfalse (by decide) h4)
        (hsym_sq _ _ ▸ hfalse (by decide) h5) (hsym_sq _ _ ▸ hfalse (by decide) h6)
        (hsym_sq _ _ ▸ hfalse (by decide) h7) (hsym_sq _ _ ▸ hfalse (by decide) h8)
        (hsym_sq _ _ ▸ hfalse (by decide) h9)
  · -- Case `s² - 3s + 1 = 0`: every `K₄` has degree sum 6, so the `s`-graph is 2-regular.
    have hs1 : (∑ i : Fin 4, sDeg (p ∘ f1) s i) = 6 := by
      rcases hk1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hpoly, h]
    have hs2' : (∑ i : Fin 4, sDeg (p ∘ f2) s i) = 6 := by
      rcases hk2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hpoly, h]
    have hs3' : (∑ i : Fin 4, sDeg (p ∘ f3) s i) = 6 := by
      rcases hk3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hpoly, h]
    have hs4' : (∑ i : Fin 4, sDeg (p ∘ f4) s i) = 6 := by
      rcases hk4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | nlinarith only [hs, hpoly, h]
    rw [hsum4, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2] at hs0
    rw [hsum4, hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2] at hs1
    rw [hsum4, hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2] at hs2'
    rw [hsum4, hd3.1, hd3.2.1, hd3.2.2.1, hd3.2.2.2] at hs3'
    rw [hsum4, hd4.1, hd4.2.1, hd4.2.2.1, hd4.2.2.2] at hs4'
    obtain ⟨hdeg0, hdeg1, hdeg2, hdeg3, hdeg4⟩ :=
      k5_two_reg_of_sum6 _ _ _ _ _ _ _ _ _ _ hs0 hs1 hs2' hs3' hs4'
    let adj : Fin 5 → Fin 5 → Prop := fun i j => i ≠ j ∧ dist (p i) (p j) ^ 2 = s
    have hif : ∀ {P : Prop} [Decidable P] {b : Bool}, (b = true ↔ P) →
        (if P then 1 else 0) = b.toNat := by
      intro P _ b hb
      cases b <;> simp [← hb]
    have hdeg : ∀ i : Fin 5, (Finset.univ.filter fun j => adj i j).card = 2 := by
      have hb10 : b01 = true ↔ dist (p 1) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb01
      have hb20 : b02 = true ↔ dist (p 2) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb02
      have hb30 : b03 = true ↔ dist (p 3) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb03
      have hb40 : b04 = true ↔ dist (p 4) (p 0) ^ 2 = s := by rw [dist_comm]; exact hb04
      have hb21 : b12 = true ↔ dist (p 2) (p 1) ^ 2 = s := by rw [dist_comm]; exact hb12
      have hb31 : b13 = true ↔ dist (p 3) (p 1) ^ 2 = s := by rw [dist_comm]; exact hb13
      have hb41 : b14 = true ↔ dist (p 4) (p 1) ^ 2 = s := by rw [dist_comm]; exact hb14
      have hb32 : b23 = true ↔ dist (p 3) (p 2) ^ 2 = s := by rw [dist_comm]; exact hb23
      have hb42 : b24 = true ↔ dist (p 4) (p 2) ^ 2 = s := by rw [dist_comm]; exact hb24
      have hb43 : b34 = true ↔ dist (p 4) (p 3) ^ 2 = s := by rw [dist_comm]; exact hb34
      intro i
      fin_cases i
      · change (Finset.univ.filter fun j => adj 0 j).card = 2
        rw [Finset.card_filter, Fin.sum_univ_five]
        simp only [adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add,
          Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
        rw [hif hb01, hif hb02, hif hb03, hif hb04]; exact hdeg0
      · change (Finset.univ.filter fun j => adj 1 j).card = 2
        rw [Finset.card_filter, Fin.sum_univ_five]
        simp only [adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
          Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
        rw [hif hb10, hif hb12, hif hb13, hif hb14]; exact hdeg1
      · change (Finset.univ.filter fun j => adj 2 j).card = 2
        rw [Finset.card_filter, Fin.sum_univ_five]
        simp only [adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
          Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
        rw [hif hb20, hif hb21, hif hb23, hif hb24]; exact hdeg2
      · change (Finset.univ.filter fun j => adj 3 j).card = 2
        rw [Finset.card_filter, Fin.sum_univ_five]
        simp only [adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
          Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
        rw [hif hb30, hif hb31, hif hb32, hif hb34]; exact hdeg3
      · change (Finset.univ.filter fun j => adj 4 j).card = 2
        rw [Finset.card_filter, Fin.sum_univ_five]
        simp only [adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
          Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and]
        rw [hif hb40, hif hb41, hif hb42, hif hb43]; exact hdeg4
    obtain ⟨σ, hσ⟩ := exists_c5_perm_of_two_regular adj
      (fun i h => h.1 rfl)
      (fun i j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩)
      hdeg
    refine ⟨hpoly, σ, fun i j hij => ⟨fun hc5 => ((hσ i j).mpr hc5).2, fun hnc5 => ?_⟩⟩
    rcases hdist (σ i) (σ j) (σ.injective.ne hij) with h | h
    · exact h
    · exact absurd ((hσ i j).mp ⟨σ.injective.ne hij, h⟩) hnc5
  · -- Case `s² - 4s + 1 = 0`: impossible on 5 vertices.
    have hc1 : ((∑ i : Fin 4, sDeg (p ∘ f1) s i) = 4 ∧ ∃ i, sDeg (p ∘ f1) s i = 0) ∨
        ((∑ i : Fin 4, sDeg (p ∘ f1) s i) = 8 ∧ ∃ i, sDeg (p ∘ f1) s i = 3) := by
      rcases hk1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | nlinarith only [hs, hpoly4, h]
    have hc2 : ((∑ i : Fin 4, sDeg (p ∘ f2) s i) = 4 ∧ ∃ i, sDeg (p ∘ f2) s i = 0) ∨
        ((∑ i : Fin 4, sDeg (p ∘ f2) s i) = 8 ∧ ∃ i, sDeg (p ∘ f2) s i = 3) := by
      rcases hk2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | nlinarith only [hs, hpoly4, h]
    have hc3 : ((∑ i : Fin 4, sDeg (p ∘ f3) s i) = 4 ∧ ∃ i, sDeg (p ∘ f3) s i = 0) ∨
        ((∑ i : Fin 4, sDeg (p ∘ f3) s i) = 8 ∧ ∃ i, sDeg (p ∘ f3) s i = 3) := by
      rcases hk3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | nlinarith only [hs, hpoly4, h]
    have hc4 : ((∑ i : Fin 4, sDeg (p ∘ f4) s i) = 4 ∧ ∃ i, sDeg (p ∘ f4) s i = 0) ∨
        ((∑ i : Fin 4, sDeg (p ∘ f4) s i) = 8 ∧ ∃ i, sDeg (p ∘ f4) s i = 3) := by
      rcases hk4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | nlinarith only [hs, hpoly4, h]
    have hbot := k5_case4_impossible b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
    rw [k4Case4Bool_of_sDeg hd0 hc0, k4Case4Bool_of_sDeg hd1 hc1, k4Case4Bool_of_sDeg hd2 hc2,
      k4Case4Bool_of_sDeg hd3 hc3, k4Case4Bool_of_sDeg hd4 hc4] at hbot
    simp at hbot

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
  let e : A ≃ Fin 5 := Finset.equivFinOfCardEq hcard
  let p₀ : Fin 5 → Plane := fun i => (e.symm i : Plane)
  have hp₀_inj : Function.Injective p₀ := fun i j h => e.symm.injective (Subtype.ext h)
  have hp₀_mem : ∀ i, p₀ i ∈ A := fun i => (e.symm i).2
  have hp₀_img : Finset.univ.image p₀ = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hp₀_mem i
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [p₀]⟩
  let D : Finset ℝ := distanceSet A
  have hD_card : D.card ≤ 2 := hdist
  have hD_mem : ∀ i j : Fin 5, i ≠ j → dist (p₀ i) (p₀ j) ∈ D := by
    intro i j hij
    simp only [D, distanceSet, Finset.mem_image, Finset.mem_offDiag]
    exact ⟨(p₀ i, p₀ j), ⟨hp₀_mem i, hp₀_mem j, hp₀_inj.ne hij⟩, rfl⟩
  have hD_pos : ∀ r ∈ D, 0 < r := by
    intro r hr
    simp only [D, distanceSet, Finset.mem_image, Finset.mem_offDiag] at hr
    rcases hr with ⟨⟨x, y⟩, ⟨_, _, hxy⟩, rfl⟩
    exact dist_pos.mpr hxy
  have hD_ne : D.Nonempty := ⟨dist (p₀ 0) (p₀ 1), hD_mem 0 1 (by decide)⟩
  let a : ℝ := D.min' hD_ne
  have ha : 0 < a := hD_pos a (Finset.min'_mem D hD_ne)
  have hs_ex : ∃ s : ℝ, 1 < s ∧ ∀ r ∈ D, r ^ 2 = a ^ 2 ∨ r ^ 2 = a ^ 2 * s := by
    have h1le : 1 ≤ D.card := Finset.Nonempty.card_pos hD_ne
    rcases (by omega : D.card = 1 ∨ D.card = 2) with h1 | h2
    · refine ⟨2, by norm_num, fun r hr => Or.inl ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have ha_mem : a ∈ D := Finset.min'_mem D hD_ne
      rw [hx, Finset.mem_singleton] at ha_mem hr
      rw [hr, ha_mem]
    · let b : ℝ := D.max' hD_ne
      have ha_mem : a ∈ D := Finset.min'_mem D hD_ne
      have hb_mem : b ∈ D := Finset.max'_mem D hD_ne
      have hab : a < b := by
        rcases lt_or_eq_of_le (Finset.min'_le D b hb_mem) with hlt | heq
        · exact hlt
        · exfalso
          have hsub : D ⊆ {a} := by
            intro r hr
            have h1' : a ≤ r := Finset.min'_le D r hr
            have h2' : r ≤ b := Finset.le_max' D r hr
            have heq' : a = b := heq
            rw [Finset.mem_singleton]
            exact le_antisymm (h2'.trans heq'.symm.le) h1'
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
      have hD_eq : ({a, b} : Finset ℝ) = D := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab.ne, h2]
      refine ⟨(b / a) ^ 2, ?_, fun r hr => ?_⟩
      · have h1lt : 1 < b / a := (one_lt_div ha).mpr hab
        nlinarith
      · rw [← hD_eq, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Or.inl rfl
        · right; field_simp
  obtain ⟨s, hs, hD_sq⟩ := hs_ex
  let q : Fin 5 → Plane := fun i => a⁻¹ • p₀ i
  have hq_dist : ∀ i j : Fin 5, dist (q i) (q j) ^ 2 = a⁻¹ ^ 2 * dist (p₀ i) (p₀ j) ^ 2 := by
    intro i j
    simp only [q, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow]
  have hq_two : ∀ i j : Fin 5, i ≠ j →
      dist (q i) (q j) ^ 2 = 1 ∨ dist (q i) (q j) ^ 2 = s := by
    intro i j hij
    rw [hq_dist]
    rcases hD_sq (dist (p₀ i) (p₀ j)) (hD_mem i j hij) with h | h
    · left; rw [h]; field_simp
    · right; rw [h]; field_simp
  obtain ⟨hpoly, σ, hσ⟩ := rescaled_two_dist_structure hs hq_two
  refine ⟨p₀ ∘ σ, a, s, ha, hs, hpoly, ?_, fun i j hij => ⟨fun hc5 => ?_, fun hnc5 => ?_⟩⟩
  · rw [← hp₀_img]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩
  · have h := (hσ i j hij).1 hc5
    rw [hq_dist] at h
    field_simp at h
    exact h
  · have h := (hσ i j hij).2 hnc5
    rw [hq_dist] at h
    field_simp at h
    exact h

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
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let p0 := p i0; let p1 := p i1; let p2 := p i2
  let q0 := q i0; let q1 := q i1; let q2 := q i2
  let u1x := p1 0 - p0 0; let u1y := p1 1 - p0 1
  let u2x := p2 0 - p0 0; let u2y := p2 1 - p0 1
  let v1x := q1 0 - q0 0; let v1y := q1 1 - q0 1
  let v2x := q2 0 - q0 0; let v2y := q2 1 - q0 1
  let D := u1x * u2y - u1y * u2x
  let Dv := v1x * v2y - v1y * v2x
  have hD : D ≠ 0 := hdet
  have hsq : ∀ a b : Plane, dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  have hdist_sq : ∀ i j : Fin n,
      (q i 0 - q j 0) ^ 2 + (q i 1 - q j 1) ^ 2 =
        c ^ 2 * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by
    intro i j
    rw [← hsq, ← hsq, hdist i j, mul_pow]
  have hv1 : v1x ^ 2 + v1y ^ 2 = c ^ 2 * (u1x ^ 2 + u1y ^ 2) := hdist_sq i1 i0
  have hv2 : v2x ^ 2 + v2y ^ 2 = c ^ 2 * (u2x ^ 2 + u2y ^ 2) := hdist_sq i2 i0
  have hvdot : v1x * v2x + v1y * v2y = c ^ 2 * (u1x * u2x + u1y * u2y) := by
    have h12 := hdist_sq i1 i2
    have hid_v : 2 * (v1x * v2x + v1y * v2y) =
        (v1x ^ 2 + v1y ^ 2) + (v2x ^ 2 + v2y ^ 2) -
        ((q1 0 - q2 0) ^ 2 + (q1 1 - q2 1) ^ 2) := by
      dsimp only [v1x, v1y, v2x, v2y]; ring
    have hid_u : 2 * (u1x * u2x + u1y * u2y) =
        (u1x ^ 2 + u1y ^ 2) + (u2x ^ 2 + u2y ^ 2) -
        ((p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2) := by
      dsimp only [u1x, u1y, u2x, u2y]; ring
    have h2 : 2 * (v1x * v2x + v1y * v2y) = c ^ 2 * (2 * (u1x * u2x + u1y * u2y)) := by
      rw [hid_v, hv1, hv2, h12, hid_u]; ring
    linarith
  have hDv : Dv ≠ 0 := by
    intro h0
    have hlag_v : Dv ^ 2 = (v1x ^ 2 + v1y ^ 2) * (v2x ^ 2 + v2y ^ 2) -
        (v1x * v2x + v1y * v2y) ^ 2 := by
      dsimp only [Dv]; ring
    have hlag_u : D ^ 2 = (u1x ^ 2 + u1y ^ 2) * (u2x ^ 2 + u2y ^ 2) -
        (u1x * u2x + u1y * u2y) ^ 2 := by
      dsimp only [D]; ring
    have hpos : 0 < c ^ 4 * D ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hD)
    have heq : Dv ^ 2 = c ^ 4 * D ^ 2 := by
      rw [hlag_v, hv1, hv2, hvdot, hlag_u]; ring
    rw [h0] at heq
    linarith
  let fFun : Plane → Plane := fun x =>
    let α := ((x 0 - p0 0) * u2y - (x 1 - p0 1) * u2x) / D
    let β := (u1x * (x 1 - p0 1) - u1y * (x 0 - p0 0)) / D
    WithLp.toLp 2 ![q0 0 + α * v1x + β * v2x, q0 1 + α * v1y + β * v2y]
  let fInv : Plane → Plane := fun y =>
    let α := ((y 0 - q0 0) * v2y - (y 1 - q0 1) * v2x) / Dv
    let β := (v1x * (y 1 - q0 1) - v1y * (y 0 - q0 0)) / Dv
    WithLp.toLp 2 ![p0 0 + α * u1x + β * u2x, p0 1 + α * u1y + β * u2y]
  have hleft : Function.LeftInverse fInv fFun := by
    intro x
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hright : Function.RightInverse fInv fFun := by
    intro y
    ext k
    fin_cases k
    · simp only [fInv, fFun, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
    · simp only [fInv, fFun, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hD, hDv]
      dsimp only [D, Dv]
      ring
  have hf_dist : ∀ x y : Plane, dist (fFun x) (fFun y) = c * dist x y := by
    intro x y
    have hsq_eq : dist (fFun x) (fFun y) ^ 2 = (c * dist x y) ^ 2 := by
      rw [mul_pow, hsq, hsq]
      set dα := ((x 0 - y 0) * u2y - (x 1 - y 1) * u2x) / D
      set dβ := (u1x * (x 1 - y 1) - u1y * (x 0 - y 0)) / D
      have hfx0 : fFun x 0 - fFun y 0 = dα * v1x + dβ * v2x := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_zero, dα, dβ]
        ring
      have hfx1 : fFun x 1 - fFun y 1 = dα * v1y + dβ * v2y := by
        simp only [fFun, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, dα, dβ]
        ring
      have hux : dα * u1x + dβ * u2x = x 0 - y 0 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      have huy : dα * u1y + dβ * u2y = x 1 - y 1 := by
        simp only [dα, dβ]
        field_simp [hD]
        dsimp only [D]
        ring
      rw [hfx0, hfx1, ← hux, ← huy]
      calc (dα * v1x + dβ * v2x) ^ 2 + (dα * v1y + dβ * v2y) ^ 2
          = dα ^ 2 * (v1x ^ 2 + v1y ^ 2) + 2 * dα * dβ * (v1x * v2x + v1y * v2y) +
            dβ ^ 2 * (v2x ^ 2 + v2y ^ 2) := by ring
        _ = c ^ 2 * (dα ^ 2 * (u1x ^ 2 + u1y ^ 2) + 2 * dα * dβ * (u1x * u2x + u1y * u2y) +
            dβ ^ 2 * (u2x ^ 2 + u2y ^ 2)) := by rw [hv1, hv2, hvdot]; ring
        _ = c ^ 2 * ((dα * u1x + dβ * u2x) ^ 2 + (dα * u1y + dβ * u2y) ^ 2) := by ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)).mp hsq_eq
  let r : NNReal := ⟨c, hc.le⟩
  have hr : r ≠ 0 := by
    intro h
    have : c = 0 := congrArg NNReal.toReal h
    linarith
  let f : Plane ≃ᵈ Plane :=
    DilationEquiv.mk ⟨fFun, fInv, hleft, hright⟩ ⟨r, hr, fun x y => by
      rw [edist_dist, edist_dist, hf_dist x y, ENNReal.ofReal_mul hc.le]
      congr 1
      exact ENNReal.ofReal_eq_coe_nnreal hc.le⟩
  have hf0 : f p0 = q0 := by
    change fFun p0 = q0
    ext k
    fin_cases k <;> simp [fFun]
  have hf1 : f p1 = q1 := by
    change fFun p1 = q1
    ext k
    fin_cases k
    · change q0 0 + (u1x * u2y - u1y * u2x) / D * v1x + (u1x * u1y - u1y * u1x) / D * v2x = q1 0
      field_simp [hD]
      dsimp only [D, v1x]
      ring
    · change q0 1 + (u1x * u2y - u1y * u2x) / D * v1y + (u1x * u1y - u1y * u1x) / D * v2y = q1 1
      field_simp [hD]
      dsimp only [D, v1y]
      ring
  have hf2 : f p2 = q2 := by
    change fFun p2 = q2
    ext k
    fin_cases k
    · change q0 0 + (u2x * u2y - u2y * u2x) / D * v1x + (u1x * u2y - u1y * u2x) / D * v2x = q2 0
      field_simp [hD]
      dsimp only [D, v2x]
      ring
    · change q0 1 + (u2x * u2y - u2y * u2x) / D * v1y + (u1x * u2y - u1y * u2x) / D * v2y = q2 1
      field_simp [hD]
      dsimp only [D, v2y]
      ring
  refine ⟨f, fun i => ?_⟩
  let w := f (p i)
  have hwd : ∀ j : Fin n, dist w (f (p j)) ^ 2 = dist (q i) (q j) ^ 2 := by
    intro j
    change dist (fFun (p i)) (fFun (p j)) ^ 2 = _
    rw [hf_dist, hdist]
  have hw0 : (w 0 - q0 0) ^ 2 + (w 1 - q0 1) ^ 2 =
      (q i 0 - q0 0) ^ 2 + (q i 1 - q0 1) ^ 2 := by
    have := hwd i0
    rw [show f (p i0) = q0 from hf0, hsq, hsq] at this
    exact this
  have hw1 : (w 0 - q1 0) ^ 2 + (w 1 - q1 1) ^ 2 =
      (q i 0 - q1 0) ^ 2 + (q i 1 - q1 1) ^ 2 := by
    have := hwd i1
    rw [show f (p i1) = q1 from hf1, hsq, hsq] at this
    exact this
  have hw2 : (w 0 - q2 0) ^ 2 + (w 1 - q2 1) ^ 2 =
      (q i 0 - q2 0) ^ 2 + (q i 1 - q2 1) ^ 2 := by
    have := hwd i2
    rw [show f (p i2) = q2 from hf2, hsq, hsq] at this
    exact this
  have hlin1 : v1x * (w 0 - q i 0) + v1y * (w 1 - q i 1) = 0 := by
    have hid : 2 * (v1x * (w 0 - q i 0) + v1y * (w 1 - q i 1)) =
        ((w 0 - q0 0) ^ 2 + (w 1 - q0 1) ^ 2) - ((w 0 - q1 0) ^ 2 + (w 1 - q1 1) ^ 2) -
        ((q i 0 - q0 0) ^ 2 + (q i 1 - q0 1) ^ 2) + ((q i 0 - q1 0) ^ 2 + (q i 1 - q1 1) ^ 2) := by
      dsimp only [v1x, v1y]; ring
    linarith
  have hlin2 : v2x * (w 0 - q i 0) + v2y * (w 1 - q i 1) = 0 := by
    have hid : 2 * (v2x * (w 0 - q i 0) + v2y * (w 1 - q i 1)) =
        ((w 0 - q0 0) ^ 2 + (w 1 - q0 1) ^ 2) - ((w 0 - q2 0) ^ 2 + (w 1 - q2 1) ^ 2) -
        ((q i 0 - q0 0) ^ 2 + (q i 1 - q0 1) ^ 2) + ((q i 0 - q2 0) ^ 2 + (q i 1 - q2 1) ^ 2) := by
      dsimp only [v2x, v2y]; ring
    linarith
  have ⟨hx, hy⟩ := AquiferMemo.eq_zero_of_two_linear hlin1 hlin2 hDv
  ext k
  fin_cases k
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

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
