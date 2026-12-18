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

/-- Linear equivalences preserve `ConvexIndep`. -/
private lemma convexIndep_of_linearEquiv_image {e : ℝ² ≃ₗ[ℝ] ℝ²} {s : Set ℝ²}
    (hs : EuclideanGeometry.ConvexIndep s) :
    EuclideanGeometry.ConvexIndep (e '' s) := by
  rintro _ ⟨a, ha, rfl⟩ hmem
  have hdiff : e '' s \ {e a} = e '' (s \ {a}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h => hne (congrArg e h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hne (e.injective h)⟩
  have hmem' : (e : ℝ² →ₗ[ℝ] ℝ²) a ∈ (e : ℝ² →ₗ[ℝ] ℝ²) '' convexHull ℝ (s \ {a}) := by
    rw [LinearMap.image_convexHull]
    simpa [hdiff] using hmem
  rcases hmem' with ⟨b, hb, hba⟩
  exact hs a ha (e.injective hba ▸ hb)

/-- Linear equivalences reflect `Collinear` on sets. -/
private lemma collinear_of_linearEquiv_image {e : ℝ² ≃ₗ[ℝ] ℝ²} {s : Set ℝ²}
    (h : Collinear ℝ (e '' s)) : Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  rcases h with ⟨p₀, v, hp⟩
  refine ⟨e.symm p₀, e.symm v, fun p hp_mem => ?_⟩
  rcases hp (e p) ⟨p, hp_mem, rfl⟩ with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have h' := congrArg e.symm hr
  simpa [vadd_eq_add, map_add, map_smul] using h'

/-- Linear shear `(x, y) ↦ (x + t * y, y)` as a linear equivalence on `ℝ²`. -/
private noncomputable def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p.ofLp 0 + t * p.ofLp 1) (p.ofLp 1)
  invFun p := mkPt (p.ofLp 0 - t * p.ofLp 1) (p.ofLp 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp [mkPt]; ring
    · simp [mkPt]
  map_smul' c p := by
    ext i; fin_cases i
    · simp [mkPt]; ring
    · simp [mkPt]
  left_inv p := by ext i; fin_cases i <;> simp [mkPt]
  right_inv p := by ext i; fin_cases i <;> simp [mkPt]

/-- Reflection `(x, y) ↦ (x, -y)` across the `x`-axis as a linear equivalence on `ℝ²`. -/
private noncomputable def reflectYEquiv : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt (p.ofLp 0) (-p.ofLp 1)
  invFun p := mkPt (p.ofLp 0) (-p.ofLp 1)
  map_add' p q := by
    ext i; fin_cases i
    · simp [mkPt]
    · simp [mkPt]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp [mkPt]
  left_inv p := by ext i; fin_cases i <;> simp [mkPt]
  right_inv p := by ext i; fin_cases i <;> simp [mkPt]

/-- For three points with `a_x < b_x < c_x`, orientation sign matches slope comparison, and the
overall slope `slope a c` lies strictly between `slope a b` and `slope b c`. -/
lemma planeOrient_and_slope_between {a b c : ℝ²}
    (hab : a.ofLp 0 < b.ofLp 0) (hbc : b.ofLp 0 < c.ofLp 0) :
    (0 < AquiferMemo.planeOrient a b c ↔ slope a b < slope b c) ∧
    (AquiferMemo.planeOrient a b c < 0 ↔ slope b c < slope a b) ∧
    (AquiferMemo.planeOrient a b c = 0 ↔ slope a b = slope b c) ∧
    (slope a b < slope b c → slope a b < slope a c ∧ slope a c < slope b c) ∧
    (slope b c < slope a b → slope b c < slope a c ∧ slope a c < slope a b) := by
  have hdx1 : 0 < b.ofLp 0 - a.ofLp 0 := sub_pos.mpr hab
  have hdx2 : 0 < c.ofLp 0 - b.ofLp 0 := sub_pos.mpr hbc
  have hdx12 : 0 < c.ofLp 0 - a.ofLp 0 := by linarith
  have hprod : 0 < (b.ofLp 0 - a.ofLp 0) * (c.ofLp 0 - b.ofLp 0) := mul_pos hdx1 hdx2
  have horient : AquiferMemo.planeOrient a b c =
      (b.ofLp 0 - a.ofLp 0) * (c.ofLp 0 - b.ofLp 0) * (slope b c - slope a b) := by
    unfold AquiferMemo.planeOrient slope
    field_simp
    ring
  have hdiff1 : slope a c - slope a b =
      ((c.ofLp 0 - b.ofLp 0) / (c.ofLp 0 - a.ofLp 0)) * (slope b c - slope a b) := by
    unfold slope
    field_simp
    ring
  have hdiff2 : slope b c - slope a c =
      ((b.ofLp 0 - a.ofLp 0) / (c.ofLp 0 - a.ofLp 0)) * (slope b c - slope a b) := by
    unfold slope
    field_simp
    ring
  have hw1 : 0 < (c.ofLp 0 - b.ofLp 0) / (c.ofLp 0 - a.ofLp 0) := div_pos hdx2 hdx12
  have hw2 : 0 < (b.ofLp 0 - a.ofLp 0) / (c.ofLp 0 - a.ofLp 0) := div_pos hdx1 hdx12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
  · rw [horient, mul_eq_zero, or_iff_right hprod.ne', sub_eq_zero, eq_comm]
  · intro h; constructor <;> nlinarith
  · intro h; constructor <;> nlinarith

/-- In a sequence with strictly increasing `x`-coordinates and adjacent slopes, any chord slope lies
between the first and last adjacent slopes. -/
private lemma cup_slope_bounds {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩)) :
    ∀ d i : ℕ, ∀ (hi : i + d + 1 < k),
      slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) ≤
          slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ∧
        slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          slope (f ⟨i + d, by omega⟩) (f ⟨i + d + 1, hi⟩)
  | 0, i, hi => ⟨le_rfl, le_rfl⟩
  | d + 1, i, hi => by
      have ih := cup_slope_bounds hx hadj d i (by omega)
      have h_adj := hadj (i + d) (by omega)
      have h_lt : slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, by omega⟩) <
          slope (f ⟨i + d + 1, by omega⟩) (f ⟨i + d + 2, hi⟩) :=
        lt_of_le_of_lt ih.2 h_adj
      have hx1 : (f ⟨i, by omega⟩).ofLp 0 < (f ⟨i + d + 1, by omega⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hx2 : (f ⟨i + d + 1, by omega⟩).ofLp 0 < (f ⟨i + d + 2, hi⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hbet := (planeOrient_and_slope_between hx1 hx2).2.2.2.1 h_lt
      exact ⟨le_trans ih.1 hbet.1.le, hbet.2.le⟩

/-- Adjacent slope strict monotonicity implies the full all-triples `IsCup` condition. -/
lemma isCup_of_adj {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) <
        slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩)) :
    IsCup f := by
  refine ⟨hx, fun i j m hij hjm => ?_⟩
  have h1 := (cup_slope_bounds hx hadj (j.val - i.val - 1) i.val (by omega)).2
  have h2 := (cup_slope_bounds hx hadj (m.val - j.val - 1) j.val (by omega)).1
  have h_adj := hadj (j.val - 1) (by omega)
  have hj1 : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj2 : (⟨i.val + (j.val - i.val - 1), by omega⟩ : Fin k) = ⟨j.val - 1, by omega⟩ := by
    ext; simp; omega
  have hj3 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj4 : (⟨j.val - 1 + 2, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := by
    ext; simp; omega
  have hm1 : (⟨j.val + (m.val - j.val - 1) + 1, by omega⟩ : Fin k) = m := by
    ext; simp; omega
  rw [hj1, hj2] at h1
  rw [hm1] at h2
  rw [hj3, hj4] at h_adj
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h_adj h2)

/-- In a sequence with strictly increasing `x`-coordinates and strictly decreasing adjacent slopes,
any chord slope lies between the last and first adjacent slopes. -/
private lemma cap_slope_bounds {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩) <
        slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) :
    ∀ d i : ℕ, ∀ (hi : i + d + 1 < k),
      slope (f ⟨i + d, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ∧
        slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, hi⟩) ≤
          slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)
  | 0, i, hi => ⟨le_rfl, le_rfl⟩
  | d + 1, i, hi => by
      have ih := cap_slope_bounds hx hadj d i (by omega)
      have h_adj := hadj (i + d) (by omega)
      have h_lt : slope (f ⟨i + d + 1, by omega⟩) (f ⟨i + d + 2, hi⟩) <
          slope (f ⟨i, by omega⟩) (f ⟨i + d + 1, by omega⟩) :=
        lt_of_lt_of_le h_adj ih.1
      have hx1 : (f ⟨i, by omega⟩).ofLp 0 < (f ⟨i + d + 1, by omega⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hx2 : (f ⟨i + d + 1, by omega⟩).ofLp 0 < (f ⟨i + d + 2, hi⟩).ofLp 0 :=
        hx (by simp [Fin.lt_def])
      have hbet := (planeOrient_and_slope_between hx1 hx2).2.2.2.2 h_lt
      exact ⟨hbet.1.le, le_trans hbet.2.le ih.2⟩

/-- Adjacent slope strict antitonicity implies the full all-triples `IsCap` condition. -/
lemma isCap_of_adj {k : ℕ} {f : Fin k → ℝ²}
    (hx : StrictMono (fun i => (f i).ofLp 0))
    (hadj : ∀ (i : ℕ) (h : i + 2 < k),
      slope (f ⟨i + 1, by omega⟩) (f ⟨i + 2, by omega⟩) <
        slope (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) :
    IsCap f := by
  refine ⟨hx, fun i j m hij hjm => ?_⟩
  have h1 := (cap_slope_bounds hx hadj (j.val - i.val - 1) i.val (by omega)).1
  have h2 := (cap_slope_bounds hx hadj (m.val - j.val - 1) j.val (by omega)).2
  have h_adj := hadj (j.val - 1) (by omega)
  have hj1 : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj2 : (⟨i.val + (j.val - i.val - 1), by omega⟩ : Fin k) = ⟨j.val - 1, by omega⟩ := by
    ext; simp; omega
  have hj3 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := by
    ext; simp; omega
  have hj4 : (⟨j.val - 1 + 2, by omega⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := by
    ext; simp; omega
  have hm1 : (⟨j.val + (m.val - j.val - 1) + 1, by omega⟩ : Fin k) = m := by
    ext; simp; omega
  rw [hj1, hj2] at h1
  rw [hm1] at h2
  rw [hj3, hj4] at h_adj
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le h_adj h1)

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
  classical
  let bad : Finset ℝ :=
    (P ×ˢ P).image (fun ab => -(ab.1.ofLp 0 - ab.2.ofLp 0) / (ab.1.ofLp 1 - ab.2.ofLp 1))
  let t : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  have ht : t ∉ bad := by
    intro hmem
    have hne : bad.Nonempty := ⟨t, hmem⟩
    have hle := Finset.le_max' bad t hmem
    dsimp [t] at hle
    simp only [hne, ↓reduceDIte] at hle
    linarith
  refine ⟨shearEquiv t, ?_, Finset.card_image_of_injective P (shearEquiv t).injective, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hx_eq : a.ofLp 0 + t * a.ofLp 1 = b.ofLp 0 + t * b.ofLp 1 := by
      simpa [shearEquiv] using huv
    by_cases hy : a.ofLp 1 = b.ofLp 1
    · have hx : a.ofLp 0 = b.ofLp 0 := by rw [hy] at hx_eq; linarith
      have hab : a = b := by
        ext i; fin_cases i <;> [exact hx; exact hy]
      rw [hab]
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      have hne : a.ofLp 1 - b.ofLp 1 ≠ 0 := sub_ne_zero.mpr hy
      field_simp
      linarith
  · intro hNT
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hxy hyz hxz hcol
    have hab : a ≠ b := fun h => hxy (congrArg (shearEquiv t) h)
    have hbc : b ≠ c := fun h => hyz (congrArg (shearEquiv t) h)
    have hac : a ≠ c := fun h => hxz (congrArg (shearEquiv t) h)
    have himg : ({shearEquiv t a, shearEquiv t b, shearEquiv t c} : Set ℝ²) =
        (shearEquiv t) '' ({a, b, c} : Set ℝ²) := by
      ext p; simp
    rw [himg] at hcol
    exact hNT ha hb hc hab hbc hac (collinear_of_linearEquiv_image hcol)
  · rintro n ⟨S, hcard, hsub, hconv⟩
    refine ⟨S.image (shearEquiv t).symm,
      Finset.card_image_of_injective S (shearEquiv t).symm.injective |>.trans hcard, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨y, hy, rfl⟩
      have hyP : y ∈ P.image (shearEquiv t) := Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr hy))
      rcases Finset.mem_image.mp hyP with ⟨a, ha, rfl⟩
      simpa using ha
    · rw [Finset.coe_image]
      exact convexIndep_of_linearEquiv_image hconv

/-- Every `k`-cup is in convex position (`ConvexIndep`). -/
lemma convexIndep_of_isCup {k : ℕ} {f : Fin k → ℝ²} (h : IsCup f) :
    EuclideanGeometry.ConvexIndep (Set.range f) := by
  rintro _ ⟨i, rfl⟩ hmem
  by_cases hi0 : i.val = 0
  · let L : ℝ² →ₗ[ℝ] ℝ :=
      { toFun := fun p => -p.ofLp 0
        map_add' := fun p q => by simp; ring
        map_smul' := fun c p => by simp }
    refine AquiferMemo.not_mem_convexHull_of_linear_lt L ?_ hmem
    rintro q ⟨⟨j, rfl⟩, hne⟩
    have hij : i < j := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (fun heq => hne (congrArg f heq.symm))
    exact neg_lt_neg (h.1 hij)
  · by_cases hik : i.val + 1 = k
    · let L : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun p => p.ofLp 0
          map_add' := fun p q => by simp
          map_smul' := fun c p => by simp }
      refine AquiferMemo.not_mem_convexHull_of_linear_lt L ?_ hmem
      rintro q ⟨⟨j, rfl⟩, hne⟩
      have hji : j < i := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (fun heq => hne (congrArg f heq))
      exact h.1 hji
    · let iM : Fin k := ⟨i.val - 1, by omega⟩
      let iP : Fin k := ⟨i.val + 1, by omega⟩
      have hiMi : iM < i := Fin.lt_def.mpr (by simp [iM]; omega)
      have hiiP : i < iP := Fin.lt_def.mpr (by simp [iP])
      let sM : ℝ := slope (f iM) (f i)
      let sP : ℝ := slope (f i) (f iP)
      have hsMP : sM < sP := h.2 iM i iP hiMi hiiP
      let m : ℝ := (sM + sP) / 2
      have hmM : sM < m := by dsimp [m]; linarith
      have hmP : m < sP := by dsimp [m]; linarith
      let L : ℝ² →ₗ[ℝ] ℝ :=
        { toFun := fun p => m * p.ofLp 0 - p.ofLp 1
          map_add' := fun p q => by simp; ring
          map_smul' := fun c p => by simp; ring }
      refine AquiferMemo.not_mem_convexHull_of_linear_lt L ?_ hmem
      rintro q ⟨⟨j, rfl⟩, hne⟩
      have hji_or_ij : j < i ∨ i < j := lt_or_gt_of_ne (fun heq => hne (congrArg f heq))
      rcases hji_or_ij with hji | hij
      · have hslope_le : slope (f j) (f i) ≤ sM := by
          by_cases hjM : j = iM
          · subst hjM; exact le_rfl
          · have hjM_lt : j < iM := lt_of_le_of_ne (Fin.le_def.mpr (by simp [iM]; omega)) hjM
            have hbet := (planeOrient_and_slope_between (h.1 hjM_lt) (h.1 hiMi)).2.2.2.1
              (h.2 j iM i hjM_lt hiMi)
            exact hbet.2.le
        have hdx : 0 < (f i).ofLp 0 - (f j).ofLp 0 := sub_pos.mpr (h.1 hji)
        have hdy : (f i).ofLp 1 - (f j).ofLp 1 = slope (f j) (f i) * ((f i).ofLp 0 - (f j).ofLp 0) := by
          unfold slope; field_simp [hdx.ne']
        have hlt : (f i).ofLp 1 - (f j).ofLp 1 < m * ((f i).ofLp 0 - (f j).ofLp 0) := by
          rw [hdy]
          exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hslope_le hmM) hdx
        dsimp [L]
        linarith
      · have hslope_ge : sP ≤ slope (f i) (f j) := by
          by_cases hjP : j = iP
          · subst hjP; exact le_rfl
          · have hiPj_lt : iP < j := lt_of_le_of_ne (Fin.le_def.mpr (by simp [iP]; omega)) (Ne.symm hjP)
            have hbet := (planeOrient_and_slope_between (h.1 hiiP) (h.1 hiPj_lt)).2.2.2.1
              (h.2 i iP j hiiP hiPj_lt)
            exact hbet.1.le
        have hdx : 0 < (f j).ofLp 0 - (f i).ofLp 0 := sub_pos.mpr (h.1 hij)
        have hdy : (f j).ofLp 1 - (f i).ofLp 1 = slope (f i) (f j) * ((f j).ofLp 0 - (f i).ofLp 0) := by
          unfold slope; field_simp [hdx.ne']
        have hlt : m * ((f j).ofLp 0 - (f i).ofLp 0) < (f j).ofLp 1 - (f i).ofLp 1 := by
          rw [hdy]
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hmP hslope_ge) hdx
        dsimp [L]
        linarith

/-- Every `k`-cap is in convex position (`ConvexIndep`), by reflecting across the `x`-axis to a cup. -/
private lemma convexIndep_of_isCap {k : ℕ} {f : Fin k → ℝ²} (h : IsCap f) :
    EuclideanGeometry.ConvexIndep (Set.range f) := by
  let g : Fin k → ℝ² := fun i => reflectYEquiv (f i)
  have hg : IsCup g := by
    refine ⟨fun i j hij => by simpa [g, reflectYEquiv] using h.1 hij, fun i j m hij hjm => ?_⟩
    have hsl : ∀ a b, slope (reflectYEquiv a) (reflectYEquiv b) = -slope a b := by
      intro a b
      unfold slope
      simp [reflectYEquiv]
      ring
    dsimp [g]
    rw [hsl, hsl]
    exact neg_lt_neg (h.2 i j m hij hjm)
  have hconv : EuclideanGeometry.ConvexIndep (Set.range g) := convexIndep_of_isCup hg
  have hrange : Set.range f = reflectYEquiv.symm '' Set.range g := by
    ext p
    simp [g]
  rw [hrange]
  exact convexIndep_of_linearEquiv_image hconv

/-- Every `k`-cap is in convex position (`ConvexIndep`), and hence any `n`-cup or `n`-cap in `P`
yields `HasConvexNGon n P`. -/
lemma hasConvexNGon_of_hasCup_or_hasCap {n : ℕ} {P : Finset ℝ²}
    (h : HasCup n P ∨ HasCap n P) :
    EuclideanGeometry.HasConvexNGon n (P : Set ℝ²) := by
  classical
  have aux : ∀ {f : Fin n → ℝ²},
      (∀ i, f i ∈ P) → StrictMono (fun i => (f i).ofLp 0) →
      EuclideanGeometry.ConvexIndep (Set.range f) →
      EuclideanGeometry.HasConvexNGon n (P : Set ℝ²) := by
    intro f hfP hx hconv
    have hinj : Function.Injective f := fun i j hij =>
      hx.injective (congrArg (fun p : ℝ² => p.ofLp 0) hij)
    refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · simp [Finset.card_image_of_injective _ hinj]
    · intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mpr (hfP i)
    · simpa [Finset.coe_image] using hconv
  rcases h with ⟨f, hfP, hcup⟩ | ⟨f, hfP, hcap⟩
  · exact aux hfP hcup.1 (convexIndep_of_isCup hcup)
  · exact aux hfP hcap.1 (convexIndep_of_isCap hcap)

-- ### Section 2: Upper bound — Erdős–Szekeres Cups–Caps theorem [ErSz35]

/-- Erdős–Szekeres Cups–Caps theorem: any `x`-distinct `NonTrilinear` set of at least
`choose (k + l - 4) (k - 2) + 1` points (`k, l ≥ 2`) contains a `k`-cup or an `l`-cap. -/
lemma cups_caps_theorem :
    ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ P : Finset ℝ²,
      XDistinct P →
      EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
      (k + l - 4).choose (k - 2) + 1 ≤ P.card →
      HasCup k P ∨ HasCap l P := by
  classical
  have two_pts : ∀ {P : Finset ℝ²}, XDistinct P → 2 ≤ P.card →
      ∃ a ∈ P, ∃ b ∈ P, a.ofLp 0 < b.ofLp 0 := by
    intro P hX hcard
    rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨x, hx⟩
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (P.erase x).card) with ⟨y, hy⟩
    rw [Finset.mem_erase] at hy
    have hne : x.ofLp 0 ≠ y.ofLp 0 := fun h => hy.1 (hX x hx y hy.2 h).symm
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, hx, y, hy.2, hxy⟩
    · exact ⟨y, hy.2, x, hx, hyx⟩
  have base_cup : ∀ {l : ℕ} {P : Finset ℝ²}, 2 ≤ l → XDistinct P →
      (2 + l - 4).choose (2 - 2) + 1 ≤ P.card → HasCup 2 P := by
    intro l P hl hX hcard
    have h2 : 2 ≤ P.card := by simpa using hcard
    rcases two_pts hX h2 with ⟨a, ha, b, hb, hab⟩
    refine ⟨![a, b], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j m hij hjm
      omega
  have base_cap : ∀ {k : ℕ} {P : Finset ℝ²}, 2 ≤ k → XDistinct P →
      (k + 2 - 4).choose (k - 2) + 1 ≤ P.card → HasCap 2 P := by
    intro k P hk hX hcard
    have hEq : k + 2 - 4 = k - 2 := by omega
    have h2 : 2 ≤ P.card := by
      rw [hEq, Nat.choose_self] at hcard
      exact hcard
    rcases two_pts hX h2 with ⟨a, ha, b, hb, hab⟩
    refine ⟨![a, b], fun i => by fin_cases i <;> assumption, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j m hij hjm
      omega
  have main : ∀ s k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l → ∀ P : Finset ℝ²,
      XDistinct P →
      EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
      (k + l - 4).choose (k - 2) + 1 ≤ P.card →
      HasCup k P ∨ HasCap l P := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro k l hsum hk hl P hX hNT hcard
      by_cases hk2 : k = 2
      · subst hk2
        exact Or.inl (base_cup hl hX hcard)
      · by_cases hl2 : l = 2
        · subst hl2
          exact Or.inr (base_cap hk hX hcard)
        · have hk3 : 3 ≤ k := by omega
          have hl3 : 3 ≤ l := by omega
          let E : Finset ℝ² :=
            P.filter (fun p => ∃ f : Fin (k - 1) → ℝ²,
              (∀ i, f i ∈ P) ∧ IsCup f ∧ f ⟨k - 2, by omega⟩ = p)
          let R : Finset ℝ² := P \ E
          have hEP : E ⊆ P := Finset.filter_subset _ P
          have hRP : R ⊆ P := Finset.sdiff_subset
          have hXR : XDistinct R := fun a ha b hb => hX a (hRP ha) b (hRP hb)
          have hXE : XDistinct E := fun a ha b hb => hX a (hEP ha) b (hEP hb)
          have hNTR : EuclideanGeometry.NonTrilinear (R : Set ℝ²) :=
            fun a ha b hb c hc => hNT (hRP ha) (hRP hb) (hRP hc)
          have hNTE : EuclideanGeometry.NonTrilinear (E : Set ℝ²) :=
            fun a ha b hb c hc => hNT (hEP ha) (hEP hb) (hEP hc)
          have hsplit : R.card + E.card = P.card := Finset.card_sdiff_add_card_eq_card hEP
          have hchoose : (k + l - 4).choose (k - 2) =
              (k + l - 5).choose (k - 3) + (k + l - 5).choose (k - 2) := by
            have h1 : k + l - 4 = (k + l - 5) + 1 := by omega
            have h2 : k - 2 = (k - 3) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          by_cases hR : (k + l - 5).choose (k - 3) + 1 ≤ R.card
          · have hR' : ((k - 1) + l - 4).choose ((k - 1) - 2) + 1 ≤ R.card := by
              have ha : (k - 1) + l - 4 = k + l - 5 := by omega
              have hb : (k - 1) - 2 = k - 3 := by omega
              rw [ha, hb]
              exact hR
            rcases ih (s - 1) (by omega) (k - 1) l (by omega) (by omega) hl R hXR hNTR hR' with
              ⟨f, hfR, hfcup⟩ | ⟨g, hgR, hgcap⟩
            · exfalso
              have hmemR : f ⟨k - 2, by omega⟩ ∈ R := hfR ⟨k - 2, by omega⟩
              have hnotE : f ⟨k - 2, by omega⟩ ∉ E := (Finset.mem_sdiff.mp hmemR).2
              apply hnotE
              refine Finset.mem_filter.mpr ⟨hRP hmemR, f, fun i => hRP (hfR i), hfcup, rfl⟩
            · exact Or.inr ⟨g, fun i => hRP (hgR i), hgcap⟩
          · have hE : (k + l - 5).choose (k - 2) + 1 ≤ E.card := by omega
            have hE' : (k + (l - 1) - 4).choose (k - 2) + 1 ≤ E.card := by
              have ha : k + (l - 1) - 4 = k + l - 5 := by omega
              rw [ha]
              exact hE
            rcases ih (s - 1) (by omega) k (l - 1) (by omega) hk (by omega) E hXE hNTE hE' with
              ⟨f, hfE, hfcup⟩ | ⟨g, hgE, hgcap⟩
            · exact Or.inl ⟨f, fun i => hEP (hfE i), hfcup⟩
            · have hbE : g ⟨0, by omega⟩ ∈ E := hgE ⟨0, by omega⟩
              rcases Finset.mem_filter.mp hbE with ⟨hbP, f, hfP, hfcup, hfeq⟩
              let a : ℝ² := f ⟨k - 3, by omega⟩
              let b : ℝ² := g ⟨0, by omega⟩
              let c : ℝ² := g ⟨1, by omega⟩
              have haP : a ∈ P := hfP ⟨k - 3, by omega⟩
              have hcP : c ∈ P := hEP (hgE ⟨1, by omega⟩)
              have hab_x : a.ofLp 0 < b.ofLp 0 := by
                have hlt : (⟨k - 3, by omega⟩ : Fin (k - 1)) < ⟨k - 2, by omega⟩ :=
                  Fin.lt_def.mpr (by simp; omega)
                simpa [a, b, hfeq] using hfcup.1 hlt
              have hbc_x : b.ofLp 0 < c.ofLp 0 := by
                have hlt : (⟨0, by omega⟩ : Fin (l - 1)) < ⟨1, by omega⟩ :=
                  Fin.lt_def.mpr (by simp)
                exact hgcap.1 hlt
              have hab : a ≠ b := fun h => by
                have := congrArg (fun p : ℝ² => p.ofLp 0) h
                linarith
              have hbc : b ≠ c := fun h => by
                have := congrArg (fun p : ℝ² => p.ofLp 0) h
                linarith
              have hac : a ≠ c := fun h => by
                have := congrArg (fun p : ℝ² => p.ofLp 0) h
                linarith
              have hncol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
                hNT haP hbP hcP hab hbc hac
              have hor : AquiferMemo.planeOrient a b c ≠ 0 :=
                fun h0 => hncol (AquiferMemo.collinear_of_planeOrient_eq_zero h0)
              have hne_slope : slope a b ≠ slope b c :=
                mt (planeOrient_and_slope_between hab_x hbc_x).2.2.1.mpr hor
              rcases lt_or_gt_of_ne hne_slope with hsl | hsl
              · left
                let f' : Fin k → ℝ² := fun i =>
                  if hi : i.val < k - 1 then f ⟨i.val, hi⟩ else c
                refine ⟨f', fun i => ?_, isCup_of_adj ?_ ?_⟩
                · dsimp [f']
                  split_ifs <;> [exact hfP _; exact hcP]
                · intro i j hij
                  dsimp [f']
                  split_ifs with hi hj
                  · exact hfcup.1 (Fin.lt_def.mpr hij)
                  · have hle : (⟨i.val, hi⟩ : Fin (k - 1)) ≤ ⟨k - 2, by omega⟩ :=
                      Fin.le_def.mpr (by simp; omega)
                    have hxle : (f ⟨i.val, hi⟩).ofLp 0 ≤ b.ofLp 0 := by
                      simpa [b, hfeq] using hfcup.1.monotone hle
                    exact lt_of_le_of_lt hxle hbc_x
                  · omega
                  · omega
                · intro i hi
                  dsimp [f']
                  by_cases hik : i + 2 < k - 1
                  · have hi0 : i < k - 1 := by omega
                    have hi1 : i + 1 < k - 1 := by omega
                    simp only [hi0, hi1, hik, ↓reduceDIte]
                    exact hfcup.2 ⟨i, hi0⟩ ⟨i + 1, hi1⟩ ⟨i + 2, hik⟩
                      (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp))
                  · have hik0 : i < k - 1 := by omega
                    have hik1 : i + 1 < k - 1 := by omega
                    have hik2 : ¬ (i + 2 < k - 1) := hik
                    simp only [hik0, hik1, hik2, ↓reduceDIte]
                    have heq0 : (⟨i, hik0⟩ : Fin (k - 1)) = ⟨k - 3, by omega⟩ := by
                      ext; simp; omega
                    have heq1 : (⟨i + 1, hik1⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ := by
                      ext; simp; omega
                    rw [heq0, heq1, hfeq]
                    exact hsl
              · right
                let g' : Fin l → ℝ² := fun i =>
                  if hi : i.val = 0 then a else g ⟨i.val - 1, by omega⟩
                refine ⟨g', fun i => ?_, isCap_of_adj ?_ ?_⟩
                · dsimp [g']
                  split_ifs <;> [exact haP; exact hEP (hgE _)]
                · intro i j hij
                  dsimp [g']
                  split_ifs with hi hj
                  · omega
                  · have hle : (⟨0, by omega⟩ : Fin (l - 1)) ≤ ⟨j.val - 1, by omega⟩ :=
                      Fin.le_def.mpr (by simp)
                    have hxle : b.ofLp 0 ≤ (g ⟨j.val - 1, by omega⟩).ofLp 0 := by
                      simpa [b] using hgcap.1.monotone hle
                    exact lt_of_lt_of_le hab_x hxle
                  · omega
                  · exact hgcap.1 (Fin.lt_def.mpr (by simp; omega))
                · intro i hi
                  by_cases hi0 : i = 0
                  · subst hi0
                    have h0 : g' ⟨0, by omega⟩ = a := by simp [g']
                    have h1 : g' ⟨0 + 1, by omega⟩ = g ⟨0, by omega⟩ := by simp [g']
                    have h2 : g' ⟨0 + 2, by omega⟩ = g ⟨1, by omega⟩ := by simp [g']
                    rw [h0, h1, h2]
                    exact hsl
                  · have h0 : g' ⟨i, by omega⟩ = g ⟨i - 1, by omega⟩ := by simp [g', hi0]
                    have h1 : g' ⟨i + 1, by omega⟩ = g ⟨i, by omega⟩ := by simp [g']
                    have h2 : g' ⟨i + 2, by omega⟩ = g ⟨i + 1, by omega⟩ := by simp [g']
                    rw [h0, h1, h2]
                    exact hgcap.2 ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ⟨i + 1, by omega⟩
                      (Fin.lt_def.mpr (by simp; omega)) (Fin.lt_def.mpr (by simp))
  exact fun k l hk hl P hX hNT hcard => main (k + l) k l rfl hk hl P hX hNT hcard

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
  classical
  let Mx : ℝ := 1 + ∑ p ∈ P, |p.ofLp 0|
  let My : ℝ := 1 + ∑ p ∈ P, |p.ofLp 1|
  let Ms : ℝ := 1 + ∑ p ∈ P, ∑ q ∈ P, |slope p q|
  have hMx : 0 < Mx := by
    have hnonneg : 0 ≤ ∑ p ∈ P, |p.ofLp 0| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hMy : 0 < My := by
    have hnonneg : 0 ≤ ∑ p ∈ P, |p.ofLp 1| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hMs : 0 < Ms := by
    have hnonneg : 0 ≤ ∑ p ∈ P, ∑ q ∈ P, |slope p q| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hboundX : ∀ p ∈ P, |p.ofLp 0| < Mx := fun p hp => by
    have hle := Finset.single_le_sum (fun q _ => abs_nonneg (q.ofLp 0)) hp
    dsimp [Mx]
    linarith
  have hboundY : ∀ p ∈ P, |p.ofLp 1| < My := fun p hp => by
    have hle := Finset.single_le_sum (fun q _ => abs_nonneg (q.ofLp 1)) hp
    dsimp [My]
    linarith
  have hboundS : ∀ p ∈ P, ∀ q ∈ P, |slope p q| < Ms := fun p hp q hq => by
    have hle1 : |slope p q| ≤ ∑ q' ∈ P, |slope p q'| :=
      Finset.single_le_sum (fun q' _ => abs_nonneg (slope p q')) hq
    have hle2 : ∑ q' ∈ P, |slope p q'| ≤ ∑ p' ∈ P, ∑ q' ∈ P, |slope p' q'| :=
      Finset.single_le_sum (f := fun p' => ∑ q' ∈ P, |slope p' q'|)
        (fun p' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hp
    dsimp [Ms]
    linarith
  let α : ℝ := δ / Mx
  let β : ℝ := min (δ / My) (ε * α / Ms)
  have hα : 0 < α := div_pos hδ hMx
  have hβ : 0 < β := lt_min (div_pos hδ hMy) (div_pos (mul_pos hε hα) hMs)
  have hβ_box : β ≤ δ / My := min_le_left _ _
  have hβ_slope : β ≤ ε * α / Ms := min_le_right _ _
  let f : ℝ² → ℝ² := fun p => mkPt (cx + α * p.ofLp 0) (cy + β * p.ofLp 1)
  let fInv : ℝ² → ℝ² := fun q => mkPt ((q.ofLp 0 - cx) / α) ((q.ofLp 1 - cy) / β)
  have hfInv_f : ∀ p : ℝ², fInv (f p) = p := by
    intro p
    ext i
    fin_cases i
    · dsimp [fInv, f]
      field_simp [hα.ne']; ring
    · dsimp [fInv, f]
      field_simp [hβ.ne']; ring
  have hf_inj : Function.Injective f := fun a b hab => by
    have := congrArg fInv hab
    rwa [hfInv_f, hfInv_f] at this
  have hslope_f : ∀ a b : ℝ², slope (f a) (f b) = (β / α) * slope a b := by
    intro a b
    unfold slope
    dsimp [f]
    have hnum : (cy + β * b.ofLp 1) - (cy + β * a.ofLp 1) = β * (b.ofLp 1 - a.ofLp 1) := by ring
    have hden : (cx + α * b.ofLp 0) - (cx + α * a.ofLp 0) = α * (b.ofLp 0 - a.ofLp 0) := by ring
    rw [hnum, hden, div_mul_div_comm]
  have hslope_fInv : ∀ u v : ℝ², slope (fInv u) (fInv v) = (α / β) * slope u v := by
    intro u v
    unfold slope
    dsimp [fInv]
    have hnum : (v.ofLp 1 - cy) / β - (u.ofLp 1 - cy) / β = (v.ofLp 1 - u.ofLp 1) / β := by
      ring
    have hden : (v.ofLp 0 - cx) / α - (u.ofLp 0 - cx) / α = (v.ofLp 0 - u.ofLp 0) / α := by
      ring
    rw [hnum, hden]
    field_simp [hα.ne', hβ.ne']
  refine ⟨P.image f, Finset.card_image_of_injective P hf_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hx_eq : cx + α * a.ofLp 0 = cx + α * b.ofLp 0 := by
      simpa [f] using huv
    have hx_ab : a.ofLp 0 = b.ofLp 0 := mul_left_cancel₀ hα.ne' (by linarith)
    rw [hx a ha b hb hx_ab]
  · intro hnt
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ huv hvw huw hcol
    have hab : a ≠ b := fun h => huv (congrArg f h)
    have hbc : b ≠ c := fun h => hvw (congrArg f h)
    have hac : a ≠ c := fun h => huw (congrArg f h)
    have hor_f : AquiferMemo.planeOrient (f a) (f b) (f c) = 0 :=
      AquiferMemo.planeOrient_eq_zero_of_collinear hcol
    have hor_eq : AquiferMemo.planeOrient (f a) (f b) (f c) =
        α * β * AquiferMemo.planeOrient a b c := by
      unfold AquiferMemo.planeOrient
      dsimp [f]
      ring
    have hor : AquiferMemo.planeOrient a b c = 0 := by
      rw [hor_eq, mul_eq_zero] at hor_f
      exact hor_f.resolve_left (mul_pos hα hβ).ne'
    exact hnt ha hb hc hab hbc hac (AquiferMemo.collinear_of_planeOrient_eq_zero hor)
  · rintro k hno ⟨g, hgQ, hgcup⟩
    apply hno
    refine ⟨fun i => fInv (g i), fun i => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp (hgQ i) with ⟨p, hp, hp_eq⟩
      dsimp only
      rw [← hp_eq, hfInv_f]
      exact hp
    · intro i j hij
      dsimp [fInv]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hgcup.1 hij) cx) hα
    · intro i j m hij hjm
      rw [hslope_fInv, hslope_fInv]
      exact mul_lt_mul_of_pos_left (hgcup.2 i j m hij hjm) (div_pos hα hβ)
  · rintro l hno ⟨g, hgQ, hgcap⟩
    apply hno
    refine ⟨fun i => fInv (g i), fun i => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp (hgQ i) with ⟨p, hp, hp_eq⟩
      dsimp only
      rw [← hp_eq, hfInv_f]
      exact hp
    · intro i j hij
      dsimp [fInv]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hgcap.1 hij) cx) hα
    · intro i j m hij hjm
      rw [hslope_fInv, hslope_fInv]
      exact mul_lt_mul_of_pos_left (hgcap.2 i j m hij hjm) (div_pos hα hβ)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    constructor
    · have hsub : (f a).ofLp 0 - cx = α * a.ofLp 0 := by
        dsimp [f]; ring
      rw [hsub, abs_mul, abs_of_pos hα]
      calc α * |a.ofLp 0| < α * Mx := mul_lt_mul_of_pos_left (hboundX a ha) hα
        _ = δ := by dsimp [α]; field_simp [hMx.ne']
    · have hsub : (f a).ofLp 1 - cy = β * a.ofLp 1 := by
        dsimp [f]; ring
      rw [hsub, abs_mul, abs_of_pos hβ]
      calc β * |a.ofLp 1| ≤ (δ / My) * |a.ofLp 1| := mul_le_mul_of_nonneg_right hβ_box (abs_nonneg _)
        _ < (δ / My) * My := mul_lt_mul_of_pos_left (hboundY a ha) (div_pos hδ hMy)
        _ = δ := by field_simp [hMy.ne']
  · intro p hp q hq _hpq
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    rw [hslope_f, abs_mul, abs_of_pos (div_pos hβ hα)]
    have hba : β / α ≤ ε / Ms := by
      rw [div_le_iff₀ hα]
      calc β ≤ ε * α / Ms := hβ_slope
        _ = (ε / Ms) * α := by ring
    calc (β / α) * |slope a b| ≤ (ε / Ms) * |slope a b| :=
          mul_le_mul_of_nonneg_right hba (abs_nonneg _)
      _ < (ε / Ms) * Ms := mul_lt_mul_of_pos_left (hboundS a ha b hb) (div_pos hε hMs)
      _ = ε := by field_simp [hMs.ne']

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
  classical
  have main : ∀ s k l : ℕ, k + l = s → 2 ≤ k → 2 ≤ l →
      ∃ P : Finset ℝ²,
        P.card = (k + l - 4).choose (k - 2) ∧
        XDistinct P ∧
        EuclideanGeometry.NonTrilinear (P : Set ℝ²) ∧
        ¬ HasCup k P ∧
        ¬ HasCap l P := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro k l hsum hk hl
      by_cases hbase : k = 2 ∨ l = 2
      · have hch : (k + l - 4).choose (k - 2) = 1 := by
          rcases hbase with rfl | rfl
          · simp
          · have hEq : k + 2 - 4 = k - 2 := by omega
            rw [hEq, Nat.choose_self]
        refine ⟨{mkPt 0 0}, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hch]
        · intro a ha b hb _
          rw [Finset.mem_singleton] at ha hb
          rw [ha, hb]
        · intro a ha b hb c hc hab
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact absurd (ha.trans hb.symm) hab
        · rintro ⟨f, hfP, hfcup⟩
          have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
          have hlt := hfcup.1 h01
          have h0 : f ⟨0, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨0, by omega⟩)
          have h1 : f ⟨1, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨1, by omega⟩)
          dsimp only at hlt
          rw [h0, h1] at hlt
          exact lt_irrefl _ hlt
        · rintro ⟨f, hfP, hfcap⟩
          have h01 : (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by simp)
          have hlt := hfcap.1 h01
          have h0 : f ⟨0, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨0, by omega⟩)
          have h1 : f ⟨1, by omega⟩ = mkPt 0 0 := Finset.mem_singleton.mp (hfP ⟨1, by omega⟩)
          dsimp only at hlt
          rw [h0, h1] at hlt
          exact lt_irrefl _ hlt
      · push Not at hbase
        have hk3 : 3 ≤ k := by omega
        have hl3 : 3 ≤ l := by omega
        rcases ih (s - 1) (by omega) (k - 1) l (by omega) (by omega) hl with
          ⟨P₁, hcard₁, hX₁, hNT₁, hNoCup₁, hNoCap₁⟩
        rcases ih (s - 1) (by omega) k (l - 1) (by omega) hk (by omega) with
          ⟨P₂, hcard₂, hX₂, hNT₂, hNoCup₂, hNoCap₂⟩
        rcases flatten_translate P₁ 0 0 (1 / 4) (1 / 10) (by norm_num) (by norm_num) hX₁ with
          ⟨A, hAcard, hXA, hNTA_imp, hANoCup_imp, hANoCap_imp, hAbox, hAslope⟩
        rcases flatten_translate P₂ 1 1 (1 / 4) (1 / 10) (by norm_num) (by norm_num) hX₂ with
          ⟨B, hBcard, hXB, hNTB_imp, hBNoCup_imp, hBNoCap_imp, hBbox, hBslope⟩
        have hNTA : EuclideanGeometry.NonTrilinear (A : Set ℝ²) := hNTA_imp hNT₁
        have hNTB : EuclideanGeometry.NonTrilinear (B : Set ℝ²) := hNTB_imp hNT₂
        have hANoCup : ¬ HasCup (k - 1) A := hANoCup_imp (k - 1) hNoCup₁
        have hANoCap : ¬ HasCap l A := hANoCap_imp l hNoCap₁
        have hBNoCup : ¬ HasCup k B := hBNoCup_imp k hNoCup₂
        have hBNoCap : ¬ HasCap (l - 1) B := hBNoCap_imp (l - 1) hNoCap₂
        have hA_bounds : ∀ a ∈ A, (-1 / 4 < a.ofLp 0 ∧ a.ofLp 0 < 1 / 4) ∧
            (-1 / 4 < a.ofLp 1 ∧ a.ofLp 1 < 1 / 4) := fun a ha => by
          obtain ⟨hxA, hyA⟩ := hAbox a ha
          rw [sub_zero, abs_lt] at hxA hyA
          constructor <;> constructor <;> linarith
        have hB_bounds : ∀ b ∈ B, (3 / 4 < b.ofLp 0 ∧ b.ofLp 0 < 5 / 4) ∧
            (3 / 4 < b.ofLp 1 ∧ b.ofLp 1 < 5 / 4) := fun b hb => by
          obtain ⟨hxB, hyB⟩ := hBbox b hb
          rw [abs_lt] at hxB hyB
          constructor <;> constructor <;> linarith
        have hAB_x : ∀ a ∈ A, ∀ b ∈ B, a.ofLp 0 < b.ofLp 0 := fun a ha b hb => by
          have := (hA_bounds a ha).1.2
          have := (hB_bounds b hb).1.1
          linarith
        have hAB_slope : ∀ a ∈ A, ∀ b ∈ B, 1 / 3 < slope a b := fun a ha b hb => by
          have hax := (hA_bounds a ha).1
          have hay := (hA_bounds a ha).2
          have hbx := (hB_bounds b hb).1
          have hby := (hB_bounds b hb).2
          have hdx : 0 < b.ofLp 0 - a.ofLp 0 := by linarith
          unfold slope
          rw [lt_div_iff₀ hdx]
          linarith
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB => by
          linarith [hAB_x a haA a haB]
        have hXA_lt : ∀ p ∈ A ∪ B, p.ofLp 0 < 1 / 4 → p ∈ A := fun p hp hlt => by
          rcases Finset.mem_union.mp hp with hpA | hpB
          · exact hpA
          · exfalso; linarith [(hB_bounds p hpB).1.1]
        have hXB_gt : ∀ p ∈ A ∪ B, 3 / 4 < p.ofLp 0 → p ∈ B := fun p hp hgt => by
          rcases Finset.mem_union.mp hp with hpA | hpB
          · exfalso; linarith [(hA_bounds p hpA).1.2]
          · exact hpB
        refine ⟨A ∪ B, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, hcard₁, hcard₂]
          have ha1 : (k - 1) + l - 4 = k + l - 5 := by omega
          have ha2 : (k - 1) - 2 = k - 3 := by omega
          have hb1 : k + (l - 1) - 4 = k + l - 5 := by omega
          have hc1 : k + l - 4 = (k + l - 5) + 1 := by omega
          have hc2 : k - 2 = (k - 3) + 1 := by omega
          rw [ha1, ha2, hb1, hc1, hc2, Nat.choose_succ_succ]
        · intro u hu v hv huv
          rcases Finset.mem_union.mp hu with huA | huB <;>
            rcases Finset.mem_union.mp hv with hvA | hvB
          · exact hXA u huA v hvA huv
          · exfalso; linarith [hAB_x u huA v hvB]
          · exfalso; linarith [hAB_x v hvA u huB]
          · exact hXB u huB v hvB huv
        · have hX_union : XDistinct (A ∪ B) := by
            intro u hu v hv huv
            rcases Finset.mem_union.mp hu with huA | huB <;>
              rcases Finset.mem_union.mp hv with hvA | hvB
            · exact hXA u huA v hvA huv
            · exfalso; linarith [hAB_x u huA v hvB]
            · exfalso; linarith [hAB_x v hvA u huB]
            · exact hXB u huB v hvB huv
          have hord_ncol : ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B,
              u.ofLp 0 < v.ofLp 0 → v.ofLp 0 < w.ofLp 0 →
              ¬ Collinear ℝ ({u, v, w} : Set ℝ²) := by
            intro u hu v hv w hw huv hvw hcol
            have hor : AquiferMemo.planeOrient u v w = 0 :=
              AquiferMemo.planeOrient_eq_zero_of_collinear hcol
            have hsl_eq : slope u v = slope v w :=
              (planeOrient_and_slope_between huv hvw).2.2.1.mp hor
            have hne_uv : u ≠ v := fun h => by rw [h] at huv; exact lt_irrefl _ huv
            have hne_vw : v ≠ w := fun h => by rw [h] at hvw; exact lt_irrefl _ hvw
            have hne_uw : u ≠ w := fun h => by rw [h] at huv; linarith
            rcases Finset.mem_union.mp hu with huA | huB
            · rcases Finset.mem_union.mp hv with hvA | hvB
              · rcases Finset.mem_union.mp hw with hwA | hwB
                · exact hNTA huA hvA hwA hne_uv hne_vw hne_uw hcol
                · have hs1 : slope u v < 1 / 10 := (abs_lt.mp (hAslope u huA v hvA hne_uv)).2
                  have hs2 : 1 / 3 < slope v w := hAB_slope v hvA w hwB
                  linarith
              · have hwB : w ∈ B := hXB_gt w hw (by linarith [(hB_bounds v hvB).1.1])
                have hs1 : 1 / 3 < slope u v := hAB_slope u huA v hvB
                have hs2 : slope v w < 1 / 10 := (abs_lt.mp (hBslope v hvB w hwB hne_vw)).2
                linarith
            · have hvB : v ∈ B := hXB_gt v hv (by linarith [(hB_bounds u huB).1.1])
              have hwB : w ∈ B := hXB_gt w hw (by linarith [(hB_bounds v hvB).1.1])
              exact hNTB huB hvB hwB hne_uv hne_vw hne_uw hcol
          intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23 h13 hcol
          have hx12 : p₁.ofLp 0 ≠ p₂.ofLp 0 := fun h => h12 (hX_union p₁ hp₁ p₂ hp₂ h)
          have hx23 : p₂.ofLp 0 ≠ p₃.ofLp 0 := fun h => h23 (hX_union p₂ hp₂ p₃ hp₃ h)
          have hx13 : p₁.ofLp 0 ≠ p₃.ofLp 0 := fun h => h13 (hX_union p₁ hp₁ p₃ hp₃ h)
          have sort3 : ∃ u ∈ A ∪ B, ∃ v ∈ A ∪ B, ∃ w ∈ A ∪ B,
              u.ofLp 0 < v.ofLp 0 ∧ v.ofLp 0 < w.ofLp 0 ∧
              ({u, v, w} : Set ℝ²) = {p₁, p₂, p₃} := by
            rcases lt_or_gt_of_ne hx12 with h_12 | h_21
            · rcases lt_or_gt_of_ne hx23 with h_23 | h_32
              · exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h_12, h_23, rfl⟩
              · rcases lt_or_gt_of_ne hx13 with h_13 | h_31
                · refine ⟨p₁, hp₁, p₃, hp₃, p₂, hp₂, h_13, h_32, ?_⟩
                  ext q; simp; tauto
                · refine ⟨p₃, hp₃, p₁, hp₁, p₂, hp₂, h_31, h_12, ?_⟩
                  ext q; simp; tauto
            · rcases lt_or_gt_of_ne hx13 with h_13 | h_31
              · refine ⟨p₂, hp₂, p₁, hp₁, p₃, hp₃, h_21, h_13, ?_⟩
                ext q; simp; tauto
              · rcases lt_or_gt_of_ne hx23 with h_23 | h_32
                · refine ⟨p₂, hp₂, p₃, hp₃, p₁, hp₁, h_23, h_31, ?_⟩
                  ext q; simp; tauto
                · refine ⟨p₃, hp₃, p₂, hp₂, p₁, hp₁, h_32, h_21, ?_⟩
                  ext q; simp; tauto
          rcases sort3 with ⟨u, hu, v, hv, w, hw, huv, hvw, hset⟩
          rw [← hset] at hcol
          exact hord_ncol u hu v hv w hw huv hvw hcol
        · rintro ⟨f, hfP, hfcup⟩
          by_cases hA_mid : f ⟨k - 2, by omega⟩ ∈ A
          · apply hANoCup
            refine ⟨fun i => f ⟨i.val, by omega⟩, fun i => ?_, ?_, ?_⟩
            · apply hXA_lt _ (hfP ⟨i.val, by omega⟩)
              have hle : (⟨i.val, by omega⟩ : Fin k) ≤ ⟨k - 2, by omega⟩ :=
                Fin.le_def.mpr (by simp; omega)
              have hxle := hfcup.1.monotone hle
              linarith [(hA_bounds _ hA_mid).1.2]
            · intro i j hij
              exact hfcup.1 (Fin.lt_def.mpr hij)
            · intro i j m hij hjm
              exact hfcup.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨m.val, by omega⟩
                (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)
          · have hB_mid : f ⟨k - 2, by omega⟩ ∈ B :=
              (Finset.mem_union.mp (hfP ⟨k - 2, by omega⟩)).resolve_left hA_mid
            have hlt_mid_last : (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ :=
              Fin.lt_def.mpr (by simp; omega)
            have hB_last : f ⟨k - 1, by omega⟩ ∈ B :=
              hXB_gt _ (hfP ⟨k - 1, by omega⟩)
                (lt_trans (hB_bounds _ hB_mid).1.1 (hfcup.1 hlt_mid_last))
            by_cases hA_zero : f ⟨0, by omega⟩ ∈ A
            · have hlt_0_mid : (⟨0, by omega⟩ : Fin k) < ⟨k - 2, by omega⟩ :=
                Fin.lt_def.mpr (by simp; omega)
              have hsl_cup := hfcup.2 ⟨0, by omega⟩ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
                hlt_0_mid hlt_mid_last
              have hne_mid_last : f ⟨k - 2, by omega⟩ ≠ f ⟨k - 1, by omega⟩ := fun h => by
                have := congrArg (fun p : ℝ² => p.ofLp 0) h
                linarith [hfcup.1 hlt_mid_last]
              have hs1 : 1 / 3 < slope (f ⟨0, by omega⟩) (f ⟨k - 2, by omega⟩) :=
                hAB_slope _ hA_zero _ hB_mid
              have hs2 : slope (f ⟨k - 2, by omega⟩) (f ⟨k - 1, by omega⟩) < 1 / 10 :=
                (abs_lt.mp (hBslope _ hB_mid _ hB_last hne_mid_last)).2
              linarith
            · have hB_zero : f ⟨0, by omega⟩ ∈ B :=
                (Finset.mem_union.mp (hfP ⟨0, by omega⟩)).resolve_left hA_zero
              apply hBNoCup
              refine ⟨f, fun i => ?_, hfcup⟩
              apply hXB_gt _ (hfP i)
              have hle : (⟨0, by omega⟩ : Fin k) ≤ i := Fin.le_def.mpr (by simp)
              exact lt_of_lt_of_le (hB_bounds _ hB_zero).1.1 (hfcup.1.monotone hle)
        · rintro ⟨f, hfP, hfcap⟩
          by_cases hB_one : f ⟨1, by omega⟩ ∈ B
          · apply hBNoCap
            refine ⟨fun i => f ⟨i.val + 1, by omega⟩, fun i => ?_, ?_, ?_⟩
            · apply hXB_gt _ (hfP ⟨i.val + 1, by omega⟩)
              have hle : (⟨1, by omega⟩ : Fin l) ≤ ⟨i.val + 1, by omega⟩ :=
                Fin.le_def.mpr (by simp)
              exact lt_of_lt_of_le (hB_bounds _ hB_one).1.1 (hfcap.1.monotone hle)
            · intro i j hij
              exact hfcap.1 (Fin.lt_def.mpr (by simp; exact hij))
            · intro i j m hij hjm
              exact hfcap.2 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩
                (Fin.lt_def.mpr (by simp; exact hij)) (Fin.lt_def.mpr (by simp; exact hjm))
          · have hA_one : f ⟨1, by omega⟩ ∈ A :=
              (Finset.mem_union.mp (hfP ⟨1, by omega⟩)).resolve_right hB_one
            have hlt_0_1 : (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ :=
              Fin.lt_def.mpr (by simp)
            have hA_zero : f ⟨0, by omega⟩ ∈ A :=
              hXA_lt _ (hfP ⟨0, by omega⟩)
                (lt_trans (hfcap.1 hlt_0_1) (hA_bounds _ hA_one).1.2)
            by_cases hB_last : f ⟨l - 1, by omega⟩ ∈ B
            · have hlt_1_last : (⟨1, by omega⟩ : Fin l) < ⟨l - 1, by omega⟩ :=
                Fin.lt_def.mpr (by simp; omega)
              have hsl_cap := hfcap.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨l - 1, by omega⟩
                hlt_0_1 hlt_1_last
              have hne_0_1 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
                have := congrArg (fun p : ℝ² => p.ofLp 0) h
                linarith [hfcap.1 hlt_0_1]
              have hs1 : slope (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) < 1 / 10 :=
                (abs_lt.mp (hAslope _ hA_zero _ hA_one hne_0_1)).2
              have hs2 : 1 / 3 < slope (f ⟨1, by omega⟩) (f ⟨l - 1, by omega⟩) :=
                hAB_slope _ hA_one _ hB_last
              linarith
            · have hA_last : f ⟨l - 1, by omega⟩ ∈ A :=
                (Finset.mem_union.mp (hfP ⟨l - 1, by omega⟩)).resolve_right hB_last
              apply hANoCap
              refine ⟨f, fun i => ?_, hfcap⟩
              apply hXA_lt _ (hfP i)
              have hle : i ≤ ⟨l - 1, by omega⟩ := Fin.le_def.mpr (by simp; omega)
              exact lt_of_le_of_lt (hfcap.1.monotone hle) (hA_bounds _ hA_last).1.2
  exact fun k l hk hl => main (k + l) k l rfl hk hl

-- ### Section 4: Upper/lower chain decomposition and lower bound `2^(n-2) + 1 ≤ f n` [ErSz60]

/-- Restricting a `k'`-cup to its first `k ≤ k'` points yields a `k`-cup. -/
private lemma hasCup_of_le {k k' : ℕ} {P : Finset ℝ²} (h : k ≤ k') (hcup : HasCup k' P) :
    HasCup k P := by
  rcases hcup with ⟨f, hfP, hfmono, hfslope⟩
  exact ⟨fun i => f ⟨i.val, by omega⟩, fun i => hfP _,
    fun i j hij => hfmono (Fin.lt_def.mpr hij),
    fun i j m hij hjm => hfslope _ _ _ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)⟩

/-- Restricting a `k'`-cap to its first `k ≤ k'` points yields a `k`-cap. -/
private lemma hasCap_of_le {k k' : ℕ} {P : Finset ℝ²} (h : k ≤ k') (hcap : HasCap k' P) :
    HasCap k P := by
  rcases hcap with ⟨f, hfP, hfmono, hfslope⟩
  exact ⟨fun i => f ⟨i.val, by omega⟩, fun i => hfP _,
    fun i j hij => hfmono (Fin.lt_def.mpr hij),
    fun i j m hij hjm => hfslope _ _ _ (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjm)⟩

/-- If an `x`-distinct finite set `Q` has strictly increasing (resp. decreasing) slopes on all
`x`-ordered triples, then `Q` contains a `|Q|`-cup (resp. `|Q|`-cap). -/
lemma hasCup_and_hasCap_card_of_forall_slope (Q : Finset ℝ²) (hx : XDistinct Q) :
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope a b < slope b c) →
      HasCup Q.card Q) ∧
    ((∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
        a.ofLp 0 < b.ofLp 0 → b.ofLp 0 < c.ofLp 0 → slope b c < slope a b) →
      HasCap Q.card Q) := by
  classical
  let xs : Finset ℝ := Q.image (fun p => p.ofLp 0)
  have hxs_card : xs.card = Q.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hx a ha b hb hab)
  let emb : Fin Q.card ↪o ℝ := xs.orderEmbOfFin hxs_card
  have hex : ∀ i : Fin Q.card, ∃ p ∈ Q, p.ofLp 0 = emb i := fun i =>
    Finset.mem_image.mp (xs.orderEmbOfFin_mem hxs_card i)
  let f : Fin Q.card → ℝ² := fun i => Classical.choose (hex i)
  have hf_mem : ∀ i, f i ∈ Q := fun i => (Classical.choose_spec (hex i)).1
  have hf_x : ∀ i, (f i).ofLp 0 = emb i := fun i => (Classical.choose_spec (hex i)).2
  have hf_mono : StrictMono (fun i => (f i).ofLp 0) := by
    intro i j hij
    dsimp only
    rw [hf_x, hf_x]
    exact emb.strictMono hij
  constructor
  · intro hcup
    exact ⟨f, hf_mem, hf_mono, fun i j m hij hjm =>
      hcup _ (hf_mem i) _ (hf_mem j) _ (hf_mem m) (hf_mono hij) (hf_mono hjm)⟩
  · intro hcap
    exact ⟨f, hf_mem, hf_mono, fun i j m hij hjm =>
      hcap _ (hf_mem i) _ (hf_mem j) _ (hf_mem m) (hf_mono hij) (hf_mono hjm)⟩

/-- If `q` and `r` both lie in `convexHull ℝ t` with the same `x`-coordinate as `b` and their
`y`-coordinates strictly bracket `b.ofLp 1`, then `b ∈ convexHull ℝ t`. -/
private lemma mem_convexHull_of_vertical_sandwich {t : Set ℝ²} {b q r : ℝ²}
    (hq : q ∈ convexHull ℝ t) (hr : r ∈ convexHull ℝ t)
    (hqx : q.ofLp 0 = b.ofLp 0) (hrx : r.ofLp 0 = b.ofLp 0)
    (hlow : r.ofLp 1 < b.ofLp 1) (hhigh : b.ofLp 1 < q.ofLp 1) :
    b ∈ convexHull ℝ t := by
  let u : ℝ := (b.ofLp 1 - r.ofLp 1) / (q.ofLp 1 - r.ofLp 1)
  have hden : 0 < q.ofLp 1 - r.ofLp 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
  have hu1 : 0 ≤ 1 - u := by
    have : u ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have heq : (1 - u) • r + u • q = b := by
    ext i
    fin_cases i
    · change (1 - u) * r.ofLp 0 + u * q.ofLp 0 = b.ofLp 0
      rw [hqx, hrx]
      ring
    · change (1 - u) * r.ofLp 1 + u * q.ofLp 1 = b.ofLp 1
      dsimp [u]
      field_simp [hden.ne']
      ring
  rw [← heq]
  exact convex_convexHull ℝ t hr hq hu1 hu0 (by ring)

/-- For `u, v ∈ t` with `u.x < b.x < v.x`, the point on segment `uv` with the same `x`-coordinate
as `b` lies in `convexHull ℝ t` and satisfies
`b.y - w.y = planeOrient u v b / (v.x - u.x)`. -/
private lemma exists_vertical_point_in_convexHull {t : Set ℝ²} {u v b : ℝ²}
    (hu : u ∈ t) (hv : v ∈ t)
    (hub : u.ofLp 0 < b.ofLp 0) (hbv : b.ofLp 0 < v.ofLp 0) :
    ∃ w ∈ convexHull ℝ t, w.ofLp 0 = b.ofLp 0 ∧
      b.ofLp 1 - w.ofLp 1 = AquiferMemo.planeOrient u v b / (v.ofLp 0 - u.ofLp 0) := by
  let s : ℝ := (b.ofLp 0 - u.ofLp 0) / (v.ofLp 0 - u.ofLp 0)
  have hden : 0 < v.ofLp 0 - u.ofLp 0 := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : 0 ≤ 1 - s := by
    have : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  refine ⟨(1 - s) • u + s • v,
    convex_convexHull ℝ t (subset_convexHull ℝ t hu) (subset_convexHull ℝ t hv) hs1 hs0 (by ring),
    ?_, ?_⟩
  · change (1 - s) * u.ofLp 0 + s * v.ofLp 0 = b.ofLp 0
    dsimp [s]; field_simp [hden.ne']; ring
  · change b.ofLp 1 - ((1 - s) * u.ofLp 1 + s * v.ofLp 1) =
      AquiferMemo.planeOrient u v b / (v.ofLp 0 - u.ofLp 0)
    unfold AquiferMemo.planeOrient
    dsimp [s]; field_simp [hden.ne']; ring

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
  have _ : XDistinct S := hx
  have _ : p₀ ≠ p₁ := hne
  have hswap_last : ∀ u v w : ℝ²,
      AquiferMemo.planeOrient u w v = -AquiferMemo.planeOrient u v w := fun u v w => by
    unfold AquiferMemo.planeOrient; ring
  constructor
  · intro a ha b hb c hc _ hb_up _ hab hbc
    have hp0b : p₀.ofLp 0 < b.ofLp 0 := lt_of_le_of_lt (hmin a ha) hab
    have hbp1 : b.ofLp 0 < p₁.ofLp 0 := lt_of_lt_of_le hbc (hmax c hc)
    have hne_bp0 : b ≠ p₀ := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_bp1 : b ≠ p₁ := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_ab : a ≠ b := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_bc : b ≠ c := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_ac : a ≠ c := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hor_b : 0 < AquiferMemo.planeOrient p₀ p₁ b :=
      (hb_up.resolve_left hne_bp0).resolve_left hne_bp1
    have hor_abc_ne : AquiferMemo.planeOrient a b c ≠ 0 := fun h0 =>
      hnt ha hb hc hne_ab hne_bc hne_ac (AquiferMemo.collinear_of_planeOrient_eq_zero h0)
    have hne_sl : slope a b ≠ slope b c :=
      mt (planeOrient_and_slope_between hab hbc).2.2.1.mpr hor_abc_ne
    by_contra hnot
    have hsl : slope a b < slope b c := lt_of_le_of_ne (not_lt.mp hnot) hne_sl
    have hor_abc : 0 < AquiferMemo.planeOrient a b c :=
      (planeOrient_and_slope_between hab hbc).1.mpr hsl
    have hp0_mem : p₀ ∈ (S : Set ℝ²) \ {b} := ⟨hp₀, hne_bp0.symm⟩
    have hp1_mem : p₁ ∈ (S : Set ℝ²) \ {b} := ⟨hp₁, hne_bp1.symm⟩
    have ha_mem : a ∈ (S : Set ℝ²) \ {b} := ⟨ha, hne_ab⟩
    have hc_mem : c ∈ (S : Set ℝ²) \ {b} := ⟨hc, hne_bc.symm⟩
    obtain ⟨r, hr_mem, hrx, hry⟩ :=
      exists_vertical_point_in_convexHull hp0_mem hp1_mem hp0b hbp1
    obtain ⟨q, hq_mem, hqx, hqy⟩ :=
      exists_vertical_point_in_convexHull ha_mem hc_mem hab hbc
    have hr_lt : r.ofLp 1 < b.ofLp 1 := by
      have hpos : 0 < AquiferMemo.planeOrient p₀ p₁ b / (p₁.ofLp 0 - p₀.ofLp 0) :=
        div_pos hor_b (by linarith)
      linarith
    have hq_gt : b.ofLp 1 < q.ofLp 1 := by
      have hneg : AquiferMemo.planeOrient a c b / (c.ofLp 0 - a.ofLp 0) < 0 := by
        rw [hswap_last]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    exact hconv b hb (mem_convexHull_of_vertical_sandwich hq_mem hr_mem hqx hrx hr_lt hq_gt)
  · intro a ha b hb c hc _ hb_dn _ hab hbc
    have hp0b : p₀.ofLp 0 < b.ofLp 0 := lt_of_le_of_lt (hmin a ha) hab
    have hbp1 : b.ofLp 0 < p₁.ofLp 0 := lt_of_lt_of_le hbc (hmax c hc)
    have hne_bp0 : b ≠ p₀ := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_bp1 : b ≠ p₁ := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_ab : a ≠ b := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_bc : b ≠ c := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hne_ac : a ≠ c := fun h => by
      have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
    have hor_b : AquiferMemo.planeOrient p₀ p₁ b < 0 :=
      (hb_dn.resolve_left hne_bp0).resolve_left hne_bp1
    have hor_abc_ne : AquiferMemo.planeOrient a b c ≠ 0 := fun h0 =>
      hnt ha hb hc hne_ab hne_bc hne_ac (AquiferMemo.collinear_of_planeOrient_eq_zero h0)
    have hne_sl : slope a b ≠ slope b c :=
      mt (planeOrient_and_slope_between hab hbc).2.2.1.mpr hor_abc_ne
    by_contra hnot
    have hsl : slope b c < slope a b := lt_of_le_of_ne (not_lt.mp hnot) hne_sl.symm
    have hor_abc : AquiferMemo.planeOrient a b c < 0 :=
      (planeOrient_and_slope_between hab hbc).2.1.mpr hsl
    have hp0_mem : p₀ ∈ (S : Set ℝ²) \ {b} := ⟨hp₀, hne_bp0.symm⟩
    have hp1_mem : p₁ ∈ (S : Set ℝ²) \ {b} := ⟨hp₁, hne_bp1.symm⟩
    have ha_mem : a ∈ (S : Set ℝ²) \ {b} := ⟨ha, hne_ab⟩
    have hc_mem : c ∈ (S : Set ℝ²) \ {b} := ⟨hc, hne_bc.symm⟩
    obtain ⟨r, hr_mem, hrx, hry⟩ :=
      exists_vertical_point_in_convexHull hp0_mem hp1_mem hp0b hbp1
    obtain ⟨q, hq_mem, hqx, hqy⟩ :=
      exists_vertical_point_in_convexHull ha_mem hc_mem hab hbc
    have hr_gt : b.ofLp 1 < r.ofLp 1 := by
      have hneg : AquiferMemo.planeOrient p₀ p₁ b / (p₁.ofLp 0 - p₀.ofLp 0) < 0 :=
        div_neg_of_neg_of_pos hor_b (by linarith)
      linarith
    have hq_lt : q.ofLp 1 < b.ofLp 1 := by
      have hpos : 0 < AquiferMemo.planeOrient a c b / (c.ofLp 0 - a.ofLp 0) := by
        rw [hswap_last]
        exact div_pos (by linarith) (by linarith)
      linarith
    exact hconv b hb (mem_convexHull_of_vertical_sandwich hr_mem hq_mem hrx hqx hq_lt hr_gt)

/-- Erdős–Szekeres 1960 construction: for every `n ≥ 3`, there exists a `NonTrilinear` set of
`2 ^ (n - 2)` points in `ℝ²` containing no convex `n`-gon. -/
lemma exists_no_convexNGon {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Finset ℝ²,
      P.card = 2 ^ (n - 2) ∧
      EuclideanGeometry.NonTrilinear (P : Set ℝ²) ∧
      ¬ EuclideanGeometry.HasConvexNGon n (P : Set ℝ²) := by
  classical
  let m : ℕ := n - 2
  have hm1 : 1 ≤ m := by omega
  let δ : ℝ := 1 / (20 * (m : ℝ) + 10)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < 20 * (m : ℝ) + 10 := by linarith
  have hδ_pos : 0 < δ := div_pos zero_lt_one hden_pos
  have hδ_le : δ ≤ 1 / 30 := by
    dsimp [δ]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hδ_prod : (1 + 2 * (m : ℝ)) * (2 * δ) = 1 / 5 := by
    dsimp [δ]
    field_simp [hden_pos.ne']
    ring
  have hblock_exists : ∀ i : Fin (m + 1),
      ∃ Q : Finset ℝ²,
        Q.card = m.choose i.val ∧
        XDistinct Q ∧
        EuclideanGeometry.NonTrilinear (Q : Set ℝ²) ∧
        ¬ HasCup (i.val + 2) Q ∧
        ¬ HasCap (m - i.val + 2) Q ∧
        (∀ p ∈ Q, |p.ofLp 0 - (i.val : ℝ)| < δ ∧ |p.ofLp 1 - (i.val : ℝ) ^ 2| < δ) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → |slope p q| < 1 / 4) := by
    intro i
    obtain ⟨T, hTcard, hTX, hTNT, hTNoCup, hTNoCap⟩ :=
      exists_cup_cap_free (i.val + 2) (m - i.val + 2) (by omega) (by omega)
    obtain ⟨Q, hQcard, hQX, hQNT_imp, hQNoCup_imp, hQNoCap_imp, hQbox, hQslope⟩ :=
      flatten_translate T (i.val : ℝ) ((i.val : ℝ) ^ 2) δ (1 / 4) hδ_pos (by norm_num) hTX
    have hch : (i.val + 2 + (m - i.val + 2) - 4).choose (i.val + 2 - 2) = m.choose i.val := by
      have h1 : i.val + 2 + (m - i.val + 2) - 4 = m := by omega
      have h2 : i.val + 2 - 2 = i.val := by omega
      rw [h1, h2]
    exact ⟨Q, by rw [hQcard, hTcard, hch], hQX, hQNT_imp hTNT,
      hQNoCup_imp _ hTNoCup, hQNoCap_imp _ hTNoCap, hQbox, hQslope⟩
  let B : Fin (m + 1) → Finset ℝ² := fun i => Classical.choose (hblock_exists i)
  have hBcard : ∀ i, (B i).card = m.choose i.val :=
    fun i => (Classical.choose_spec (hblock_exists i)).1
  have hBX : ∀ i, XDistinct (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.1
  have hBNT : ∀ i, EuclideanGeometry.NonTrilinear (B i : Set ℝ²) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.1
  have hBNoCup : ∀ i, ¬ HasCup (i.val + 2) (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.1
  have hBNoCap : ∀ i, ¬ HasCap (m - i.val + 2) (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.2.1
  have hBbox : ∀ i, ∀ p ∈ B i,
      |p.ofLp 0 - (i.val : ℝ)| < δ ∧ |p.ofLp 1 - (i.val : ℝ) ^ 2| < δ :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.2.2.1
  have hBslope : ∀ i, ∀ p ∈ B i, ∀ q ∈ B i, p ≠ q → |slope p q| < 1 / 4 :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.2.2.2
  have hBx_lt : ∀ {i j : Fin (m + 1)}, i < j → ∀ u ∈ B i, ∀ v ∈ B j, u.ofLp 0 < v.ofLp 0 := by
    intro i j hij u hu v hv
    have hij_r : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      have : i.val + 1 ≤ j.val := hij
      exact_mod_cast this
    have hu_x := abs_lt.mp (hBbox i u hu).1
    have hv_x := abs_lt.mp (hBbox j v hv).1
    linarith
  have hBdisj : ∀ {i j : Fin (m + 1)}, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact lt_irrefl _ (hBx_lt hlt p hpi p hpj)
    · exact lt_irrefl _ (hBx_lt hgt p hpj p hpi)
  have hinter_slope : ∀ {i j : Fin (m + 1)}, i < j → ∀ u ∈ B i, ∀ v ∈ B j,
      ((i.val : ℝ) + (j.val : ℝ)) - 1 / 4 < slope u v ∧
        slope u v < ((i.val : ℝ) + (j.val : ℝ)) + 1 / 4 := by
    intro i j hij u hu v hv
    have hij_r : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
      have : i.val + 1 ≤ j.val := hij
      have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
      linarith
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hi_le : (i.val : ℝ) ≤ (m : ℝ) := by
      have : i.val ≤ m := by omega
      exact_mod_cast this
    have hj_le : (j.val : ℝ) ≤ (m : ℝ) := by
      have : j.val ≤ m := by omega
      exact_mod_cast this
    have hu_x := abs_lt.mp (hBbox i u hu).1
    have hu_y := abs_lt.mp (hBbox i u hu).2
    have hv_x := abs_lt.mp (hBbox j v hv).1
    have hv_y := abs_lt.mp (hBbox j v hv).2
    let di : ℝ := (j.val : ℝ) - (i.val : ℝ)
    let si : ℝ := (i.val : ℝ) + (j.val : ℝ)
    let dx : ℝ := v.ofLp 0 - u.ofLp 0
    let dy : ℝ := v.ofLp 1 - u.ofLp 1
    have hdx_err1 : -2 * δ < dx - di := by dsimp [dx, di]; linarith
    have hdx_err2 : dx - di < 2 * δ := by dsimp [dx, di]; linarith
    have hdy_err1 : -2 * δ < dy - di * si := by
      have hsq : (j.val : ℝ) ^ 2 - (i.val : ℝ) ^ 2 = di * si := by dsimp [di, si]; ring
      dsimp [dy]; linarith
    have hdy_err2 : dy - di * si < 2 * δ := by
      have hsq : (j.val : ℝ) ^ 2 - (i.val : ℝ) ^ 2 = di * si := by dsimp [di, si]; ring
      dsimp [dy]; linarith
    have hdx_lb : 14 / 15 < dx := by dsimp [dx, di]; linarith
    have hdx_pos : 0 < dx := by linarith
    have hsi_nn : 0 ≤ si := by dsimp [si]; linarith
    have hsi_le : si ≤ 2 * (m : ℝ) := by dsimp [si]; linarith
    have herr_bd : (1 + si) * (2 * δ) ≤ 1 / 5 := by
      have : (1 + si) * (2 * δ) ≤ (1 + 2 * (m : ℝ)) * (2 * δ) := by nlinarith
      linarith
    have hnum_lo : -(1 / 5) < dy - si * dx := by
      have h1 : si * (dx - di) ≤ si * (2 * δ) := by nlinarith
      have h2 : dy - si * dx = (dy - di * si) - si * (dx - di) := by ring
      linarith
    have hnum_hi : dy - si * dx < 1 / 5 := by
      have h1 : -(si * (2 * δ)) ≤ si * (dx - di) := by nlinarith
      have h2 : dy - si * dx = (dy - di * si) - si * (dx - di) := by ring
      linarith
    constructor
    · unfold slope
      rw [lt_div_iff₀ hdx_pos]
      change (si - 1 / 4) * dx < dy
      linarith
    · unfold slope
      rw [div_lt_iff₀ hdx_pos]
      change dy < (si + 1 / 4) * dx
      linarith
  have hinter_gt : ∀ {i j : Fin (m + 1)}, i < j → ∀ u ∈ B i, ∀ v ∈ B j,
      3 / 4 < slope u v := by
    intro i j hij u hu v hv
    have h1 : (1 : ℝ) ≤ (i.val : ℝ) + (j.val : ℝ) := by
      have : 1 ≤ i.val + j.val := by omega
      exact_mod_cast this
    linarith [(hinter_slope hij u hu v hv).1]
  let P : Finset ℝ² := Finset.univ.biUnion B
  have hPcard : P.card = 2 ^ (n - 2) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hBdisj hij)]
    simp_rw [hBcard]
    rw [Fin.sum_univ_eq_sum_range (fun k => m.choose k) (m + 1), Nat.sum_range_choose]
  have hPX : XDistinct P := by
    intro u hu v hv huv
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    by_cases hij : i = j
    · subst hij; exact hBX i u hui v hvj huv
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hBx_lt hlt u hui v hvj]
      · linarith [hBx_lt hgt v hvj u hui]
  have hPor_ne : ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P,
      u.ofLp 0 < v.ofLp 0 → v.ofLp 0 < w.ofLp 0 → AquiferMemo.planeOrient u v w ≠ 0 := by
    intro u hu v hv w hw huv hvw
    rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
    have hij : i ≤ j := by
      by_contra hlt
      exact absurd (hBx_lt (not_le.mp hlt) v hvj u hui) (not_lt.mpr huv.le)
    have hjk : j ≤ k := by
      by_contra hlt
      exact absurd (hBx_lt (not_le.mp hlt) w hwk v hvj) (not_lt.mpr hvw.le)
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : i = k
      · subst h2
        have hne_uv : u ≠ v := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hne_vw : v ≠ w := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hne_uw : u ≠ w := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        exact fun h0 =>
          hBNT i hui hvj hwk hne_uv hne_vw hne_uw (AquiferMemo.collinear_of_planeOrient_eq_zero h0)
      · have hik : i < k := lt_of_le_of_ne hjk h2
        have hne_uv : u ≠ v := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hs1 : slope u v < 1 / 4 := (abs_lt.mp (hBslope i u hui v hvj hne_uv)).2
        have hs2 : 3 / 4 < slope v w := hinter_gt hik v hvj w hwk
        exact mt (planeOrient_and_slope_between huv hvw).2.2.1.mp (by linarith)
    · have hij_lt : i < j := lt_of_le_of_ne hij h1
      by_cases h2 : j = k
      · subst h2
        have hne_vw : v ≠ w := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hs1 : 3 / 4 < slope u v := hinter_gt hij_lt u hui v hvj
        have hs2 : slope v w < 1 / 4 := (abs_lt.mp (hBslope j v hvj w hwk hne_vw)).2
        exact mt (planeOrient_and_slope_between huv hvw).2.2.1.mp (by linarith)
      · have hjk_lt : j < k := lt_of_le_of_ne hjk h2
        have hs1 := (hinter_slope hij_lt u hui v hvj).2
        have hs2 := (hinter_slope hjk_lt v hvj w hwk).1
        have hik_gap : (i.val : ℝ) + 2 ≤ (k.val : ℝ) := by
          have : i.val + 2 ≤ k.val := by omega
          exact_mod_cast this
        exact mt (planeOrient_and_slope_between huv hvw).2.2.1.mp (by linarith)
  have hPNT : EuclideanGeometry.NonTrilinear (P : Set ℝ²) := by
    intro a ha b hb c hc hab hbc hac hcol
    have hor0 : AquiferMemo.planeOrient a b c = 0 :=
      AquiferMemo.planeOrient_eq_zero_of_collinear hcol
    have hxa_ne_b : a.ofLp 0 ≠ b.ofLp 0 := fun h => hab (hPX a ha b hb h)
    have hxb_ne_c : b.ofLp 0 ≠ c.ofLp 0 := fun h => hbc (hPX b hb c hc h)
    have hxa_ne_c : a.ofLp 0 ≠ c.ofLp 0 := fun h => hac (hPX a ha c hc h)
    have hor_acb : AquiferMemo.planeOrient a c b = 0 := by
      have : AquiferMemo.planeOrient a c b = -AquiferMemo.planeOrient a b c := by
        unfold AquiferMemo.planeOrient; ring
      linarith
    have hor_bac : AquiferMemo.planeOrient b a c = 0 := by
      have : AquiferMemo.planeOrient b a c = -AquiferMemo.planeOrient a b c := by
        unfold AquiferMemo.planeOrient; ring
      linarith
    have hor_bca : AquiferMemo.planeOrient b c a = 0 := by
      have : AquiferMemo.planeOrient b c a = AquiferMemo.planeOrient a b c := by
        unfold AquiferMemo.planeOrient; ring
      linarith
    have hor_cab : AquiferMemo.planeOrient c a b = 0 := by
      have : AquiferMemo.planeOrient c a b = AquiferMemo.planeOrient a b c := by
        unfold AquiferMemo.planeOrient; ring
      linarith
    have hor_cba : AquiferMemo.planeOrient c b a = 0 := by
      have : AquiferMemo.planeOrient c b a = -AquiferMemo.planeOrient a b c := by
        unfold AquiferMemo.planeOrient; ring
      linarith
    rcases lt_or_gt_of_ne hxa_ne_b with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxb_ne_c with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxa_ne_c with h3 | h3
    · exact hPor_ne a ha b hb c hc h1 h2 hor0
    · linarith
    · exact hPor_ne a ha c hc b hb h3 h2 hor_acb
    · exact hPor_ne c hc a ha b hb h3 h1 hor_cab
    · exact hPor_ne b hb a ha c hc h1 h3 hor_bac
    · exact hPor_ne b hb c hc a ha h2 h3 hor_bca
    · linarith
    · exact hPor_ne c hc b hb a ha h2 h1 hor_cba
  refine ⟨P, hPcard, hPNT, ?_⟩
  rintro ⟨S, hScard, hSsub_coe, hSconv⟩
  have hSsub : S ⊆ P := Finset.coe_subset.mp hSsub_coe
  have hSX : XDistinct S := fun u hu v hv => hPX u (hSsub hu) v (hSsub hv)
  have hSNT : EuclideanGeometry.NonTrilinear (S : Set ℝ²) := hPNT.mono hSsub_coe
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S (fun p => p.ofLp 0) hSne
  obtain ⟨p₁, hp₁, hmax⟩ := Finset.exists_max_image S (fun p => p.ofLp 0) hSne
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have hsub1 : S ⊆ {p₀} := by
      intro p hp
      rw [Finset.mem_singleton]
      have hx_eq : p.ofLp 0 = p₀.ofLp 0 := le_antisymm (by simpa [← h] using hmax p hp) (hmin p hp)
      exact hSX p hp p₀ hp₀ hx_eq
    have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
    omega
  obtain ⟨hupper, hlower⟩ :=
    convexIndep_upper_cap_lower_cup hSX hSNT hSconv hp₀ hp₁ hp01 hmin hmax
  rcases Finset.mem_biUnion.mp (hSsub hp₀) with ⟨a, _, hp₀a⟩
  rcases Finset.mem_biUnion.mp (hSsub hp₁) with ⟨b, _, hp₁b⟩
  have hS_block_range : ∀ p ∈ S, ∀ j : Fin (m + 1), p ∈ B j → a ≤ j ∧ j ≤ b := by
    intro p hp j hpj
    constructor
    · by_contra hlt
      exact absurd (hBx_lt (not_le.mp hlt) p hpj p₀ hp₀a) (not_lt.mpr (hmin p hp))
    · by_contra hlt
      exact absurd (hBx_lt (not_le.mp hlt) p₁ hp₁b p hpj) (not_lt.mpr (hmax p hp))
  have hab_le : a ≤ b := (hS_block_range p₀ hp₀ a hp₀a).2
  have hswap_last : ∀ u v w : ℝ²,
      AquiferMemo.planeOrient u w v = -AquiferMemo.planeOrient u v w := fun u v w => by
    unfold AquiferMemo.planeOrient; ring
  by_cases hab_eq : a = b
  · subst hab_eq
    have hS_in_Ba : S ⊆ B a := by
      intro p hp
      rcases Finset.mem_biUnion.mp (hSsub hp) with ⟨j, _, hpj⟩
      have hj : j = a := le_antisymm (hS_block_range p hp j hpj).2 (hS_block_range p hp j hpj).1
      rwa [← hj]
    let U : Finset ℝ² :=
      S.filter (fun p => p = p₀ ∨ p = p₁ ∨ 0 < AquiferMemo.planeOrient p₀ p₁ p)
    let L : Finset ℝ² :=
      S.filter (fun p => p = p₀ ∨ p = p₁ ∨ AquiferMemo.planeOrient p₀ p₁ p < 0)
    have hUL_union : U ∪ L = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, U, L]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases h0 : p = p₀
        · exact Or.inl ⟨hp, Or.inl h0⟩
        · by_cases h1 : p = p₁
          · exact Or.inl ⟨hp, Or.inr (Or.inl h1)⟩
          · have hor_ne : AquiferMemo.planeOrient p₀ p₁ p ≠ 0 := fun hor0 =>
              hSNT hp₀ hp₁ hp hp01 (Ne.symm h1) (Ne.symm h0)
                (AquiferMemo.collinear_of_planeOrient_eq_zero hor0)
            rcases lt_or_gt_of_ne hor_ne with hlt | hgt
            · exact Or.inr ⟨hp, Or.inr (Or.inr hlt)⟩
            · exact Or.inl ⟨hp, Or.inr (Or.inr hgt)⟩
    have hUL_inter : ({p₀, p₁} : Finset ℝ²) ⊆ U ∩ L := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_inter, Finset.mem_filter, U, L]
      rcases hp with rfl | rfl
      · exact ⟨⟨hp₀, Or.inl rfl⟩, ⟨hp₀, Or.inl rfl⟩⟩
      · exact ⟨⟨hp₁, Or.inr (Or.inl rfl)⟩, ⟨hp₁, Or.inr (Or.inl rfl)⟩⟩
    have hcard_inter : 2 ≤ (U ∩ L).card := by
      calc 2 = ({p₀, p₁} : Finset ℝ²).card := by rw [Finset.card_pair hp01]
        _ ≤ (U ∩ L).card := Finset.card_le_card hUL_inter
    have hcard_sum : S.card + 2 ≤ U.card + L.card := by
      have h := Finset.card_union_add_card_inter U L
      rw [hUL_union] at h
      omega
    have hU_sub_S : U ⊆ S := Finset.filter_subset _ S
    have hL_sub_S : L ⊆ S := Finset.filter_subset _ S
    have hU_card : U.card ≤ m - a.val + 1 := by
      by_contra hgt
      have hge : m - a.val + 2 ≤ U.card := by omega
      have hXU : XDistinct U := fun u hu v hv => hSX u (hU_sub_S hu) v (hU_sub_S hv)
      have hcapU : HasCap U.card U :=
        (hasCup_and_hasCap_card_of_forall_slope U hXU).2 fun x hx y hy z hz hxy hyz =>
          hupper x (hU_sub_S hx) y (hU_sub_S hy) z (hU_sub_S hz)
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
            hxy hyz
      rcases hasCap_of_le hge hcapU with ⟨f, hfU, hfcap⟩
      exact hBNoCap a ⟨f, fun i => hS_in_Ba (hU_sub_S (hfU i)), hfcap⟩
    have hL_card : L.card ≤ a.val + 1 := by
      by_contra hgt
      have hge : a.val + 2 ≤ L.card := by omega
      have hXL : XDistinct L := fun u hu v hv => hSX u (hL_sub_S hu) v (hL_sub_S hv)
      have hcupL : HasCup L.card L :=
        (hasCup_and_hasCap_card_of_forall_slope L hXL).1 fun x hx y hy z hz hxy hyz =>
          hlower x (hL_sub_S hx) y (hL_sub_S hy) z (hL_sub_S hz)
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
            hxy hyz
      rcases hasCup_of_le hge hcupL with ⟨f, hfL, hfcup⟩
      exact hBNoCup a ⟨f, fun i => hS_in_Ba (hL_sub_S (hfL i)), hfcup⟩
    omega
  · have hab_lt : a < b := lt_of_le_of_ne hab_le hab_eq
    have hBa_lower : ∀ q ∈ S ∩ B a,
        q = p₀ ∨ q = p₁ ∨ AquiferMemo.planeOrient p₀ p₁ q < 0 := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hqS, hqa⟩
      by_cases hqp0 : q = p₀
      · exact Or.inl hqp0
      · right; right
        have hp0q : p₀.ofLp 0 < q.ofLp 0 :=
          lt_of_le_of_ne (hmin q hqS) (fun h => hqp0 (hSX q hqS p₀ hp₀ h.symm))
        have hqp1 : q.ofLp 0 < p₁.ofLp 0 := hBx_lt hab_lt q hqa p₁ hp₁b
        have hs1 : slope p₀ q < 1 / 4 := (abs_lt.mp (hBslope a p₀ hp₀a q hqa (Ne.symm hqp0))).2
        have hs2 : 3 / 4 < slope q p₁ := hinter_gt hab_lt q hqa p₁ hp₁b
        have hor : 0 < AquiferMemo.planeOrient p₀ q p₁ :=
          (planeOrient_and_slope_between hp0q hqp1).1.mpr (by linarith)
        rw [hswap_last]
        linarith
    have hBa_card : (S ∩ B a).card ≤ a.val + 1 := by
      by_contra hgt
      have hge : a.val + 2 ≤ (S ∩ B a).card := by omega
      have hXBa : XDistinct (S ∩ B a) := fun u hu v hv =>
        hSX u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      have hcupBa : HasCup (S ∩ B a).card (S ∩ B a) :=
        (hasCup_and_hasCap_card_of_forall_slope (S ∩ B a) hXBa).1 fun x hx y hy z hz hxy hyz =>
          hlower x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
            z (Finset.mem_inter.mp hz).1
            (hBa_lower x hx) (hBa_lower y hy) (hBa_lower z hz) hxy hyz
      rcases hasCup_of_le hge hcupBa with ⟨f, hf, hfcup⟩
      exact hBNoCup a ⟨f, fun i => (Finset.mem_inter.mp (hf i)).2, hfcup⟩
    have hBb_upper : ∀ q ∈ S ∩ B b,
        q = p₀ ∨ q = p₁ ∨ 0 < AquiferMemo.planeOrient p₀ p₁ q := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hqS, hqb⟩
      by_cases hqp1 : q = p₁
      · exact Or.inr (Or.inl hqp1)
      · right; right
        have hp0q : p₀.ofLp 0 < q.ofLp 0 := hBx_lt hab_lt p₀ hp₀a q hqb
        have hqp1_x : q.ofLp 0 < p₁.ofLp 0 :=
          lt_of_le_of_ne (hmax q hqS) (fun h => hqp1 (hSX q hqS p₁ hp₁ h))
        have hs1 : 3 / 4 < slope p₀ q := hinter_gt hab_lt p₀ hp₀a q hqb
        have hs2 : slope q p₁ < 1 / 4 := (abs_lt.mp (hBslope b q hqb p₁ hp₁b hqp1)).2
        have hor : AquiferMemo.planeOrient p₀ q p₁ < 0 :=
          (planeOrient_and_slope_between hp0q hqp1_x).2.1.mpr (by linarith)
        rw [hswap_last]
        linarith
    have hBb_card : (S ∩ B b).card ≤ m - b.val + 1 := by
      by_contra hgt
      have hge : m - b.val + 2 ≤ (S ∩ B b).card := by omega
      have hXBb : XDistinct (S ∩ B b) := fun u hu v hv =>
        hSX u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      have hcapBb : HasCap (S ∩ B b).card (S ∩ B b) :=
        (hasCup_and_hasCap_card_of_forall_slope (S ∩ B b) hXBb).2 fun x hx y hy z hz hxy hyz =>
          hupper x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
            z (Finset.mem_inter.mp hz).1
            (hBb_upper x hx) (hBb_upper y hy) (hBb_upper z hz) hxy hyz
      rcases hasCap_of_le hge hcapBb with ⟨f, hf, hfcap⟩
      exact hBNoCap b ⟨f, fun i => (Finset.mem_inter.mp (hf i)).2, hfcap⟩
    have hmid_card : ∀ j : Fin (m + 1), a < j → j < b → (S ∩ B j).card ≤ 1 := by
      intro j haj hjb
      by_contra hgt
      have h1lt : 1 < (S ∩ B j).card := by omega
      obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp h1lt
      have hmid_lower : ∀ w ∈ S ∩ B j, AquiferMemo.planeOrient p₀ p₁ w < 0 := by
        intro w hw
        have hwj : w ∈ B j := (Finset.mem_inter.mp hw).2
        have hp0w : p₀.ofLp 0 < w.ofLp 0 := hBx_lt haj p₀ hp₀a w hwj
        have hwp1 : w.ofLp 0 < p₁.ofLp 0 := hBx_lt hjb w hwj p₁ hp₁b
        have hs1 := (hinter_slope haj p₀ hp₀a w hwj).2
        have hs2 := (hinter_slope hjb w hwj p₁ hp₁b).1
        have hab_gap : (a.val : ℝ) + 2 ≤ (b.val : ℝ) := by
          have : a.val + 2 ≤ b.val := by omega
          exact_mod_cast this
        have hor : 0 < AquiferMemo.planeOrient p₀ w p₁ :=
          (planeOrient_and_slope_between hp0w hwp1).1.mpr (by linarith)
        rw [hswap_last]
        linarith
      have hcontra_pair : ∀ x ∈ S ∩ B j, ∀ y ∈ S ∩ B j, x.ofLp 0 < y.ofLp 0 → False := by
        intro x hx y hy hxy
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxj⟩
        rcases Finset.mem_inter.mp hy with ⟨hyS, hyj⟩
        have hne_xy : x ≠ y := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hp0x : p₀.ofLp 0 < x.ofLp 0 := hBx_lt haj p₀ hp₀a x hxj
        have hsl_cup : slope p₀ x < slope x y :=
          hlower p₀ hp₀ x hxS y hyS (Or.inl rfl)
            (Or.inr (Or.inr (hmid_lower x hx))) (Or.inr (Or.inr (hmid_lower y hy))) hp0x hxy
        have hs1 : 3 / 4 < slope p₀ x := hinter_gt haj p₀ hp₀a x hxj
        have hs2 : slope x y < 1 / 4 := (abs_lt.mp (hBslope j x hxj y hyj hne_xy)).2
        linarith
      rcases lt_or_gt_of_ne (fun h => huv_ne (hBX j u (Finset.mem_inter.mp hu).2
        v (Finset.mem_inter.mp hv).2 h)) with hlt | hgt
      · exact hcontra_pair u hu v hv hlt
      · exact hcontra_pair v hv u hu hgt
    let Sblk : ℕ → Finset ℝ² := fun k => if hk : k < m + 1 then S ∩ B ⟨k, hk⟩ else ∅
    have hS_eq_biUnion : S = (Finset.Icc a.val b.val).biUnion Sblk := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro hp
        rcases Finset.mem_biUnion.mp (hSsub hp) with ⟨j, _, hpj⟩
        have hr := hS_block_range p hp j hpj
        refine ⟨j.val, ⟨hr.1, hr.2⟩, ?_⟩
        simp only [Sblk, j.isLt, ↓reduceDIte]
        exact Finset.mem_inter.mpr ⟨hp, hpj⟩
      · rintro ⟨k, ⟨_, hkb⟩, hpk⟩
        have hk : k < m + 1 := by omega
        simp only [Sblk, hk, ↓reduceDIte] at hpk
        exact (Finset.mem_inter.mp hpk).1
    have hSblk_disj : Set.PairwiseDisjoint (Finset.Icc a.val b.val : Set ℕ) Sblk := by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
      have hk1 : k₁ < m + 1 := by omega
      have hk2 : k₂ < m + 1 := by omega
      simp only [Function.onFun, Sblk, hk1, hk2, ↓reduceDIte]
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hBdisj ?_)
      intro heq
      exact hne (congrArg Fin.val heq)
    have hIcc_split : Finset.Icc a.val b.val =
        insert a.val (insert b.val (Finset.Ioo a.val b.val)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have ha_not_mem : a.val ∉ insert b.val (Finset.Ioo a.val b.val) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hb_not_mem : b.val ∉ Finset.Ioo a.val b.val := by
      simp only [Finset.mem_Ioo]
      omega
    have hS_sum : S.card =
        (S ∩ B a).card + (S ∩ B b).card + ∑ k ∈ Finset.Ioo a.val b.val, (Sblk k).card := by
      conv_lhs => rw [hS_eq_biUnion]
      rw [Finset.card_biUnion hSblk_disj, hIcc_split,
        Finset.sum_insert ha_not_mem, Finset.sum_insert hb_not_mem]
      have ha_eq : Sblk a.val = S ∩ B a := by simp only [Sblk, a.isLt, ↓reduceDIte]
      have hb_eq : Sblk b.val = S ∩ B b := by simp only [Sblk, b.isLt, ↓reduceDIte]
      rw [ha_eq, hb_eq]
      omega
    have hmid_sum : ∑ k ∈ Finset.Ioo a.val b.val, (Sblk k).card ≤ b.val - a.val - 1 := by
      calc ∑ k ∈ Finset.Ioo a.val b.val, (Sblk k).card
          ≤ ∑ _k ∈ Finset.Ioo a.val b.val, 1 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ioo] at hk
            have hk_lt : k < m + 1 := by omega
            simp only [Sblk, hk_lt, ↓reduceDIte]
            exact hmid_card ⟨k, hk_lt⟩ (Fin.lt_def.mpr hk.1) (Fin.lt_def.mpr hk.2)
        _ = (Finset.Ioo a.val b.val).card := by simp
        _ = b.val - a.val - 1 := by simp [Nat.card_Ioo]
    omega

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
