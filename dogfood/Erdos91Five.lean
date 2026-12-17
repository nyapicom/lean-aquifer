/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/91.lean (Apache-2.0):
`Erdos91.erdos_91.variants.five : UniqueMinimizer 5` — for `n = 5`, all 5-point subsets
of `ℝ²` minimizing the number of distinct distances are similar (the regular pentagon).

次: Section 2 (`k4_classify`), Section 3 (`five_point_two_dist_structure`),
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
  sorry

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
  sorry

/-- Degree of vertex `i` in the graph of squared-distance-`s` edges on `Fin n`. -/
noncomputable def sDeg {n : ℕ} (p : Fin n → Plane) (s : ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ dist (p i) (p j) ^ 2 = s).card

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
  sorry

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
