/-
次: Work を 4 節に分けて `lean-worker`（難所 `inherit`、定型・構成節 `flash` 可）で埋める。
- 節 1: 平面の傾き・せん断・Cup/Cap の凸独立性（6 補題）
- 節 2: 上界 Cups–Caps 定理（2 補題）
- 節 3: アフィン平坦化と T(k, l) 構成（2 補題）
- 節 4: 凸独立集合の上下鎖分解と下界 2^(n-2) + 1 ≤ f(n)（4 補題）

Statement from formal-conjectures, FormalConjectures/ErdosProblems/107.lean (Apache-2.0):
`Erdos107.variants.ersz_bounds` (Erdős–Szekeres [ErSz35], [ErSz60]):
for all `n ≥ 3`, `2 ^ (n - 2) + 1 ≤ Erdos107.f n ≤ (2 * n - 4).choose (n - 2) + 1`,
where `f n` is the minimum `N` such that every `N` points in `ℝ²` with no three collinear
contain a convex `n`-gon.

Proof plan (ours; following [ErSz35] Cups–Caps and [ErSz60] parabolic block construction):
1. Represent `k`-cups and `l`-caps as maps `f : Fin k → Pt` with strictly increasing `x`-coordinates
   and strictly increasing (resp. decreasing) slopes `slope (f i) (f j) < slope (f j) (f m)`.
   A linear shear `(x, y) ↦ (x + t * y, y)` makes any finite point set `x`-distinct while preserving
   `NonTrilinear` and `HasConvexNGon`. Every `n`-cup or `n`-cap is `ConvexIndep` by strict linear
   separation (`AquiferMemo.not_mem_convexHull_of_linear_lt` with slope `(s₋ + s₊) / 2`).
2. Upper bound [ErSz35]: by induction on `k + l`, any `x`-distinct `NonTrilinear` set of size
   `≥ choose (k + l - 4) (k - 2) + 1` contains a `k`-cup or an `l`-cap (split off the set `E` of
   right endpoints of `(k-1)`-cups). Setting `k = l = n` gives `choose (2n - 4) (n - 2) + 1 ∈ cardSet n`.
3. Lower bound [ErSz60]:
   - First, an affine flatten-and-translate `(x, y) ↦ (cx + αx, cy + βy)` (`α, β > 0`) fits any
     `x`-distinct set into `(cx ± δ) × (cy ± δ)` with all internal `|slope| < ε`, preserving
     `NonTrilinear`, `¬ HasCup`, and `¬ HasCap`.
   - Recursively build `T(k, l)` of size `choose (k + l - 4) (k - 2)` with no `k`-cup and no `l`-cap
     by placing flattened `T(k-1, l)` near `(0, 0)` and `T(k, l-1)` near `(1, 1)` (`δ = 1/4, ε = 1/10`).
   - For `n ≥ 3` (`m = n - 2`), place flattened `B_i = T(i + 2, m - i + 2)` at `(i, i²)` (`i = 0..m`)
     with `δ = 1 / (20m + 10)` and `ε = 1/4`. Total size is `∑ choose m i = 2^m`; inter-block slopes
     satisfy `|slope(u, v) - (i + j)| < 1/2`, giving `NonTrilinear`.
   - Any `ConvexIndep` subset `S` splits relative to its extreme `x`-points `p₀, p₁` into an upper
     cap `U` and a lower cup `L`. If `S` lies in one block `B_a`, `|S| = |U| + |L| - 2 ≤ m`. If `S`
     spans blocks `B_a .. B_b` (`a < b`), then `S ∩ B_a ⊆ L` (`≤ a + 1`), `S ∩ B_b ⊆ U` (`≤ m - b + 1`),
     and each intermediate `S ∩ B_j` (`a < j < b`) has `≤ 1` point (otherwise `p₀, u, v ∈ L` violates
     cup slope monotonicity), so `|S| ≤ m + 1 = n - 1 < n`.
-/
import FormalConjectures.ErdosProblems.«107»
import AquiferMemo.Plane

/-!
# Erdős Problem 107 (`variants.ersz_bounds`)

Proves the classical Erdős–Szekeres bounds
`2 ^ (n - 2) + 1 ≤ Erdos107.f n ≤ (2 * n - 4).choose (n - 2) + 1` for all `n ≥ 3`.
-/

namespace Erdos107ErSzBounds

open scoped EuclideanGeometry

/-- Construct a point in `ℝ²` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : (mkPt x y).ofLp 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : (mkPt x y).ofLp 1 = y := rfl

/-- Slope `(y₂ - y₁) / (x₂ - x₁)` of the segment between two points in `ℝ²`. -/
noncomputable def slope (a b : ℝ²) : ℝ :=
  (b.ofLp 1 - a.ofLp 1) / (b.ofLp 0 - a.ofLp 0)

/-- A finite point set in `ℝ²` has pairwise distinct `x`-coordinates. -/
def XDistinct (P : Finset ℝ²) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a.ofLp 0 = b.ofLp 0 → a = b

/-- A `k`-cup: `k` points with strictly increasing `x`-coordinates and strictly increasing slopes. -/
def IsCup {k : ℕ} (f : Fin k → ℝ²) : Prop :=
  StrictMono (fun i => (f i).ofLp 0) ∧
    ∀ i j m : Fin k, i < j → j < m → slope (f i) (f j) < slope (f j) (f m)

/-- A `k`-cap: `k` points with strictly increasing `x`-coordinates and strictly decreasing slopes. -/
def IsCap {k : ℕ} (f : Fin k → ℝ²) : Prop :=
  StrictMono (fun i => (f i).ofLp 0) ∧
    ∀ i j m : Fin k, i < j → j < m → slope (f j) (f m) < slope (f i) (f j)

/-- A finite point set `P` contains a `k`-cup. -/
def HasCup (k : ℕ) (P : Finset ℝ²) : Prop :=
  ∃ f : Fin k → ℝ², (∀ i, f i ∈ P) ∧ IsCup f

/-- A finite point set `P` contains a `k`-cap. -/
def HasCap (k : ℕ) (P : Finset ℝ²) : Prop :=
  ∃ f : Fin k → ℝ², (∀ i, f i ∈ P) ∧ IsCap f

-- ### Section 1: Slopes, linear shear, and convex independence of cups and caps

/-- For three points with `a_x < b_x < c_x`, orientation sign matches slope comparison, and the
overall slope `slope a c` lies strictly between `slope a b` and `slope b c`. -/
lemma planeOrient_and_slope_between {a b c : ℝ²}
    (hab : a.ofLp 0 < b.ofLp 0) (hbc : b.ofLp 0 < c.ofLp 0) :
    (0 < AquiferMemo.planeOrient a b c ↔ slope a b < slope b c) ∧
    (AquiferMemo.planeOrient a b c < 0 ↔ slope b c < slope a b) ∧
    (AquiferMemo.planeOrient a b c = 0 ↔ slope a b = slope b c) ∧
    (slope a b < slope b c → slope a b < slope a c ∧ slope a c < slope b c) ∧
    (slope b c < slope a b → slope b c < slope a c ∧ slope a c < slope a b) := by
  sorry

/-- Adjacent slope strict monotonicity implies the full all-triples `IsCup` condition. -/
lemma isCup_of_adj {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩)) :
    IsCup f := by
  sorry

/-- Adjacent slope strict antitonicity implies the full all-triples `IsCap` condition. -/
lemma isCap_of_adj {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩) <
        slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) :
    IsCap f := by
  sorry

/-- Every finite point set in `ℝ²` can be linearly sheared to an `x`-distinct set of the same size,
preserving `NonTrilinear` and reflecting `HasConvexNGon`. -/
lemma exists_shear_xDistinct (P : Finset ℝ²) :
    ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
      XDistinct (P.image e) ∧
      (P.image e).card = P.card ∧
      (EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
        EuclideanGeometry.NonTrilinear ((P.image e : Finset ℝ²) : Set ℝ²)) ∧
      (∀ n, EuclideanGeometry.HasConvexNGon n ((P.image e : Finset ℝ²) : Set ℝ²) →
        EuclideanGeometry.HasConvexNGon n (P : Set ℝ²)) := by
  sorry

/-- Every `k`-cup is in convex position (`ConvexIndep`). -/
lemma convexIndep_of_isCup {k : ℕ} {f : Fin k → ℝ²} (h : IsCup f) :
    EuclideanGeometry.ConvexIndep (Set.range f) := by
  sorry

/-- Every `k`-cap is in convex position (`ConvexIndep`), and hence any `n`-cup or `n`-cap in `P`
yields `HasConvexNGon n P`. -/
lemma hasConvexNGon_of_hasCup_or_hasCap {n : ℕ} {P : Finset ℝ²}
    (h : HasCup n P ∨ HasCap n P) :
    EuclideanGeometry.HasConvexNGon n (P : Set ℝ²) := by
  sorry

-- ### Section 2: Upper bound — Erdős–Szekeres Cups–Caps theorem [ErSz35]

/-- Erdős–Szekeres Cups–Caps theorem: any `x`-distinct `NonTrilinear` set of at least
`choose (k + l - 4) (k - 2) + 1` points (`k, l ≥ 2`) contains a `k`-cup or an `l`-cap. -/
lemma cups_caps_theorem :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ P : Finset ℝ²,
      XDistinct P →
      EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
      (k + l - 4).choose (k - 2) + 1 ≤ P.card →
      HasCup k P ∨ HasCap l P := by
  sorry

/-- Upper bound witness: `choose (2n - 4) (n - 2) + 1 ∈ Erdos107.cardSet n` for `n ≥ 3`. -/
lemma mem_cardSet_upper {n : ℕ} (hn : 3 ≤ n) :
    (2 * n - 4).choose (n - 2) + 1 ∈ Erdos107.cardSet n := by
  intro pts hcard hnt
  obtain ⟨e, hx, hcard', hnt', hconv⟩ := exists_shear_xDistinct pts
  apply hconv n
  apply hasConvexNGon_of_hasCup_or_hasCap
  have hge : (n + n - 4).choose (n - 2) + 1 ≤ (pts.image e).card := by
    rw [hcard', hcard]
    have : n + n - 4 = 2 * n - 4 := by omega
    rw [this]
  exact cups_caps_theorem n n (by omega) (by omega) (pts.image e) hx (hnt' hnt) hge

-- ### Section 3: Affine flattening and recursive `T(k, l)` construction [ErSz60]

/-- Any finite `x`-distinct set can be affinely flattened and translated into an open box
`(cx - δ, cx + δ) × (cy - δ, cy + δ)` with all pairwise slopes in `(-ε, ε)`, preserving
cardinality, `XDistinct`, `NonTrilinear`, `¬ HasCup`, and `¬ HasCap`. -/
lemma flatten_translate (P : Finset ℝ²) (cx cy δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hx : XDistinct P) :
    ∃ Q : Finset ℝ²,
      Q.card = P.card ∧
      XDistinct Q ∧
      (EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
        EuclideanGeometry.NonTrilinear (Q : Set ℝ²)) ∧
      (∀ k, ¬ HasCup k P → ¬ HasCup k Q) ∧
      (∀ l, ¬ HasCap l P → ¬ HasCap l Q) ∧
      (∀ p ∈ Q, |p.ofLp 0 - cx| < δ ∧ |p.ofLp 1 - cy| < δ) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → |slope p q| < ε) := by
  sorry

/-- Recursive construction of a cup/cap-free point set `T(k, l)` of size
`choose (k + l - 4) (k - 2)` with no `k`-cup and no `l`-cap. -/
lemma exists_cup_cap_free :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
      ∃ P : Finset ℝ²,
        P.card = (k + l - 4).choose (k - 2) ∧
        XDistinct P ∧
        EuclideanGeometry.NonTrilinear (P : Set ℝ²) ∧
        ¬ HasCup k P ∧
        ¬ HasCap l P := by
  sorry

-- ### Section 4: Upper/lower chain decomposition and lower bound `2^(n-2) + 1 ≤ f n` [ErSz60]

/-- If an `x`-distinct finite set `Q` has strictly increasing (resp. decreasing) slopes on all
`x`-ordered triples, then `Q` contains a `|Q|`-cup (resp. `|Q|`-cap). -/
lemma hasCup_and_hasCap_card_of_forall_slope (Q : Finset ℝ²) (hx : XDistinct Q) :
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope a b < slope b c) →
      HasCup Q.card Q) ∧
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope b c < slope a b) →
      HasCap Q.card Q) := by
  sorry

/-- Upper/lower chain decomposition of a `ConvexIndep` set `S` relative to its leftmost point `p₀`
and rightmost point `p₁`: points on or above `p₀p₁` have strictly decreasing slopes (a cap), and
points on or below `p₀p₁` have strictly increasing slopes (a cup). -/
lemma convexIndep_upper_cap_lower_cup {S : Finset ℝ²} {p₀ p₁ : ℝ²}
    (hx : XDistinct S)
    (hnt : EuclideanGeometry.NonTrilinear (S : Set ℝ²))
    (hconv : EuclideanGeometry.ConvexIndep (S : Set ℝ²))
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hne : p₀ ≠ p₁)
    (hmin : ∀ p ∈ S, p₀.ofLp 0 ≤ p.ofLp 0)
    (hmax : ∀ p ∈ S, p.ofLp 0 ≤ p₁.ofLp 0) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a = p₀ ∨ a = p₁ ∨ 0 < AquiferMemo.planeOrient p₀ p₁ a) →
      (b = p₀ ∨ b = p₁ ∨ 0 < AquiferMemo.planeOrient p₀ p₁ b) →
      (c = p₀ ∨ c = p₁ ∨ 0 < AquiferMemo.planeOrient p₀ p₁ c) →
      a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope b c < slope a b) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a = p₀ ∨ a = p₁ ∨ AquiferMemo.planeOrient p₀ p₁ a < 0) →
      (b = p₀ ∨ b = p₁ ∨ AquiferMemo.planeOrient p₀ p₁ b < 0) →
      (c = p₀ ∨ c = p₁ ∨ AquiferMemo.planeOrient p₀ p₁ c < 0) →
      a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope a b < slope b c) := by
  sorry

/-- Erdős–Szekeres 1960 construction: for every `n ≥ 3`, there exists a `NonTrilinear` set of
`2 ^ (n - 2)` points in `ℝ²` containing no convex `n`-gon. -/
lemma exists_no_convexNGon {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset ℝ²,
      P.card = 2 ^ (n - 2) ∧
      EuclideanGeometry.NonTrilinear (P : Set ℝ²) ∧
      ¬ EuclideanGeometry.HasConvexNGon n (P : Set ℝ²) := by
  sorry

/-- Lower bound: `2 ^ (n - 2) + 1 ≤ Erdos107.f n` for all `n ≥ 3`. -/
lemma le_f_lower {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ Erdos107.f n := by
  have hne : (Erdos107.cardSet n).Nonempty := ⟨_, mem_cardSet_upper hn⟩
  refine le_csInf hne ?_
  intro N hN
  by_contra hlt
  have hle : N ≤ 2 ^ (n - 2) := by omega
  obtain ⟨P, hPcard, hPnt, hPno⟩ := exists_no_convexNGon hn
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (hPcard ▸ hle)
  have hQnt : EuclideanGeometry.NonTrilinear (Q : Set ℝ²) :=
    hPnt.mono (Finset.coe_subset.mpr hQsub)
  obtain ⟨S, hScard, hSsub, hSconv⟩ := hN Q hQcard hQnt
  exact hPno ⟨S, hScard, hSsub.trans (Finset.coe_subset.mpr hQsub), hSconv⟩

/-- Main theorem (`Erdos107.variants.ersz_bounds`): for every `n ≥ 3`,
`2 ^ (n - 2) + 1 ≤ Erdos107.f n ≤ (2 * n - 4).choose (n - 2) + 1`. -/
theorem erdos_107_ersz_bounds :
    ∀ n ≥ 3, 2 ^ (n - 2) + 1 ≤ Erdos107.f n ∧
      Erdos107.f n ≤ (2 * n - 4).choose (n - 2) + 1 := by
  intro n hn
  exact ⟨le_f_lower hn, Nat.sInf_le (mem_cardSet_upper hn)⟩

example : (@Erdos107.variants.ersz_bounds : _) = @erdos_107_ersz_bounds := rfl

end Erdos107ErSzBounds
