/-
次: Work で Section 1–4 の 10 個の `sorry` を `lean-worker` で埋める（S1: 平面幾何・行列式 3 件、S2: 球面非共線・双対・非共円射影 3 件、S3: `MvPolynomial.funext` 汎用射影・距離上界 3 件、S4: パラメータ評価 1 件）。完了後に `memo-mover` + `verify`（Finish）。

Statement from formal-conjectures, FormalConjectures/ErdosProblems/98.lean (Apache-2.0):
`Erdos98.erdos_98.variants.upper_bound` (Erdős–Füredi–Pach–Ruzsa [EFPR93]):
there exists `c > 0` such that eventually `h(n) < n * exp(c * √(log n))`, where `h(n)` is the
minimum number of distinct distances determined by `n` points in `ℝ²` in general position
(no three collinear, no four concyclic).

Proof plan (ours; following the high-dimensional sphere projection idea of [EFPR93]):
1. For large `n` (`log n ≥ 16`, `L = √(log n) ≥ 4`), set `k = ⌈L⌉₊`, `D = k + 2`,
   `M = ⌈(D * n)^(1/k)⌉₊`. By `Behrend.exists_large_sphere`, some sphere
   `Behrend.sphere D M s ⊆ {0, …, M-1}^D` has cardinality `≥ M^D / (D * M^2) ≥ n`,
   while `(2M - 1)^D < n * exp(10 * L)`.
2. Pick an `n`-element subset `S ⊆ Behrend.sphere D M s`. Because `S` lies on a Euclidean sphere
   in `ℝ^D`, every three distinct points `a, b, c ∈ S` are affinely independent in `ℝ^D`
   (`b - a` and `c - a` are linearly independent).
3. For any linear projection `projVec w : ℝ^D → ℝ²` parameterized by `w : Fin 2 × Fin D → ℝ`:
   - `S.image (projVec w)` has pairwise distances determined by differences in `(-(M-1)..(M-1))^D`,
     so `distinctDistances ≤ (2M - 1)^D`.
   - Injectivity, `NonTrilinear` (`planeOrient ≠ 0`), and `NoFourConcyclic` (`det3 ≠ 0`, the
     3×3 lifted paraboloid determinant) are each expressed as non-vanishing of finitely many
     polynomials in `MvPolynomial (Fin 2 × Fin D) ℝ`.
   - Each polynomial is non-zero at some explicit `w` built by Gram–Schmidt dual vectors:
     any 3 sphere points map to a non-collinear triple, and any 4 sphere points map to a
     non-concyclic quadruple (via scaling `(x, λy)` for `λ ∈ {1, 2}` or shear `(x+y, y)`).
   - By `MvPolynomial.funext`, their finite product is non-zero at some `w`, yielding `n` points
     in general position with `≤ (2M - 1)^D < n * exp(10 * √(log n))` distinct distances.
-/
import FormalConjectures.ErdosProblems.«98»
import AquiferMemo.Plane
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Erdős Problem 98 (`variants.upper_bound`)

Proves `∃ c > 0, ∀ᶠ n in atTop, (Erdos98.h n : ℝ) < n * Real.exp (c * √(Real.log n))`
by projecting an `n`-point subset of a high-dimensional Behrend lattice sphere generically into `ℝ²`.
-/

open EuclideanGeometry AquiferMemo Filter

namespace Erdos98UpperBound

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- ### Section 1: Planar collinearity, cocyclicity, and finite sets -/

/-- Explicit 3×3 determinant of the matrix with rows `(x₁, y₁, z₁)`, `(x₂, y₂, z₂)`, `(x₃, y₃, z₃)`. -/
def det3 (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℝ) : ℝ :=
  x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)

/-- Three collinear points in `ℝ²` have zero planar orientation (`planeOrient a b c = 0`). -/
lemma planeOrient_eq_zero_of_collinear {a b c : Plane}
    (h : Collinear ℝ ({a, b, c} : Set Plane)) :
    planeOrient a b c = 0 := by
  sorry

/-- Four cospherical points `a, b, c, e ∈ ℝ²` have vanishing lifted paraboloid 3×3 determinant. -/
lemma det3_eq_zero_of_cospherical {a b c e : Plane}
    (h : Cospherical ({a, b, c, e} : Set Plane)) :
    det3
      (b.ofLp 0 - a.ofLp 0) (b.ofLp 1 - a.ofLp 1)
        ((b.ofLp 0 - a.ofLp 0) ^ 2 + (b.ofLp 1 - a.ofLp 1) ^ 2)
      (c.ofLp 0 - a.ofLp 0) (c.ofLp 1 - a.ofLp 1)
        ((c.ofLp 0 - a.ofLp 0) ^ 2 + (c.ofLp 1 - a.ofLp 1) ^ 2)
      (e.ofLp 0 - a.ofLp 0) (e.ofLp 1 - a.ofLp 1)
        ((e.ofLp 0 - a.ofLp 0) ^ 2 + (e.ofLp 1 - a.ofLp 1) ^ 2) = 0 := by
  sorry

/-- A set of cardinality `4` (`T.ncard = 4`) contains four pairwise distinct elements. -/
lemma exists_four_distinct_of_ncard_eq_four {α : Type*} {T : Set α} (h : T.ncard = 4) :
    ∃ p1 p2 p3 p4, p1 ∈ T ∧ p2 ∈ T ∧ p3 ∈ T ∧ p4 ∈ T ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
  sorry

/- ### Section 2: Sphere non-collinearity and explicit projections `ℝ^D → ℝ²` -/

/-- Standard Euclidean dot product on `Fin D → ℝ`. -/
def dot {D : ℕ} (u v : Fin D → ℝ) : ℝ := ∑ i, u i * v i

/-- Cast a lattice vector `Fin D → ℕ` to `Fin D → ℝ`. -/
def toRealVec {D : ℕ} (a : Fin D → ℕ) : Fin D → ℝ := fun i => (a i : ℝ)

/-- Three distinct points on a Euclidean sphere `{x : Fin D → ℝ | dot x x = k}` have linearly
independent difference vectors `b - a` and `c - a`. -/
lemma sphere_diff_linIndep {D : ℕ} {a b c : Fin D → ℝ} {k : ℝ}
    (ha : dot a a = k) (hb : dot b b = k) (hc : dot c c = k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ α β : ℝ, (∀ i, α * (b i - a i) + β * (c i - a i) = 0) → α = 0 ∧ β = 0 := by
  sorry

/-- Any two linearly independent vectors `u, v : Fin D → ℝ` admit a dual pair `φ₁, φ₂ : Fin D → ℝ`
with `dot u φ₁ = 1`, `dot v φ₁ = 0`, `dot u φ₂ = 0`, `dot v φ₂ = 1`. -/
lemma exists_dual_pair {D : ℕ} {u v : Fin D → ℝ}
    (hli : ∀ α β : ℝ, (∀ i, α * u i + β * v i = 0) → α = 0 ∧ β = 0) :
    ∃ φ₁ φ₂ : Fin D → ℝ,
      dot u φ₁ = 1 ∧ dot v φ₁ = 0 ∧ dot u φ₂ = 0 ∧ dot v φ₂ = 1 := by
  sorry

/-- Any four distinct points on a Euclidean sphere in `ℝ^D` admit a linear projection
`x ↦ (dot x wx, dot x wy)` to `ℝ²` with nonzero lifted paraboloid determinant `det3`. -/
lemma exists_proj_noncocyclic {D : ℕ} {a b c e : Fin D → ℝ} {k : ℝ}
    (ha : dot a a = k) (hb : dot b b = k) (hc : dot c c = k) (he : dot e e = k)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∃ wx wy : Fin D → ℝ,
      det3
        (dot (b - a) wx) (dot (b - a) wy) ((dot (b - a) wx) ^ 2 + (dot (b - a) wy) ^ 2)
        (dot (c - a) wx) (dot (c - a) wy) ((dot (c - a) wx) ^ 2 + (dot (c - a) wy) ^ 2)
        (dot (e - a) wx) (dot (e - a) wy) ((dot (e - a) wx) ^ 2 + (dot (e - a) wy) ^ 2) ≠ 0 := by
  sorry

/- ### Section 3: Generic projection via `MvPolynomial.funext` and distance bound -/

/-- A finite family of real multivariate polynomials, each non-vanishing at some point,
admits a single point where every polynomial in the family is non-zero. -/
lemma exists_eval_ne_zero_of_finset {σ : Type*} (fs : Finset (MvPolynomial σ ℝ))
    (h : ∀ f ∈ fs, ∃ w : σ → ℝ, MvPolynomial.eval w f ≠ 0) :
    ∃ w : σ → ℝ, ∀ f ∈ fs, MvPolynomial.eval w f ≠ 0 := by
  sorry

/-- Linear projection of a lattice point `a : Fin D → ℕ` into `ℝ²` determined by
weights `w : Fin 2 × Fin D → ℝ`. -/
noncomputable def projVec {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a : Fin D → ℕ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![∑ i, (a i : ℝ) * w (0, i), ∑ i, (a i : ℝ) * w (1, i)]

/-- Every subset `S` of a Behrend lattice sphere admits a linear projection `projVec w : ℝ^D → ℝ²`
that is injective on `S` and maps `S` to a point set in general position. -/
lemma exists_general_position_proj {D M s : ℕ} (S : Finset (Fin D → ℕ))
    (hS : S ⊆ Behrend.sphere D M s) :
    ∃ w : Fin 2 × Fin D → ℝ,
      (S.image (projVec w)).card = S.card ∧
      InGeneralPosition (↑(S.image (projVec w)) : Set Plane) := by
  sorry

/-- The projection of any subset of the box `{0, …, M-1}^D` determines at most `(2 * M - 1) ^ D`
distinct Euclidean distances in `ℝ²`. -/
lemma distinctDistances_proj_le {D M : ℕ} (hM : 1 ≤ M) (w : Fin 2 × Fin D → ℝ)
    (S : Finset (Fin D → ℕ)) (hS : S ⊆ Behrend.box D M) :
    distinctDistances (S.image (projVec w)) ≤ (2 * M - 1) ^ D := by
  sorry

/- ### Section 4: Parameter choice and main theorem -/

/-- For every `n : ℕ` with `16 ≤ Real.log n`, there exist dimension `D`, box side `M ≥ 1`, and
squared radius `s` such that `Behrend.sphere D M s` has at least `n` points and
`(2 * M - 1) ^ D < n * Real.exp (10 * √(Real.log n))`. -/
lemma exists_sphere_params {n : ℕ} (hn : 16 ≤ Real.log (n : ℝ)) :
    ∃ D M s : ℕ, 1 ≤ M ∧
      n ≤ (Behrend.sphere D M s).card ∧
      (((2 * M - 1) ^ D : ℕ) : ℝ) < (n : ℝ) * Real.exp (10 * √(Real.log (n : ℝ))) := by
  sorry

/-- Erdős Problem 98 (`variants.upper_bound`): `h(n) < n * exp(c * √(log n))` eventually for some
`c > 0` (here `c = 10`). -/
theorem erdos_98_upper_bound :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (Erdos98.h n : ℝ) < (n : ℝ) * Real.exp (c * √(Real.log (n : ℝ))) := by
  refine ⟨10, by norm_num, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  filter_upwards [hlog] with n hn
  obtain ⟨D, M, s, hM, hcard, hbound⟩ := exists_sphere_params hn
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨w, hP_card, hP_gp⟩ := exists_general_position_proj S hS_sub
  have hdist : distinctDistances (S.image (projVec w)) ≤ (2 * M - 1) ^ D :=
    distinctDistances_proj_le hM w S (hS_sub.trans Behrend.sphere_subset_box)
  have hh_le : Erdos98.h n ≤ distinctDistances (S.image (projVec w)) := by
    apply Nat.sInf_le
    exact ⟨S.image (projVec w), hP_card.trans hS_card, hP_gp, rfl⟩
  calc
    (Erdos98.h n : ℝ) ≤ (distinctDistances (S.image (projVec w)) : ℝ) := by exact_mod_cast hh_le
    _ ≤ (((2 * M - 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hdist
    _ < (n : ℝ) * Real.exp (10 * √(Real.log (n : ℝ))) := hbound

example : (@Erdos98.erdos_98.variants.upper_bound : _) = @erdos_98_upper_bound := rfl

end Erdos98UpperBound
