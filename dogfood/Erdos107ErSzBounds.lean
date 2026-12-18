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
      simp [mkPt]
      field_simp [hα.ne']
    · dsimp [fInv, f]
      simp [mkPt]
      field_simp [hβ.ne']
  have hf_inj : Function.Injective f := fun a b hab => by
    have := congrArg fInv hab
    rwa [hfInv_f, hfInv_f] at this
  have hslope_f : ∀ a b : ℝ², slope (f a) (f b) = (β / α) * slope a b := by
    intro a b
    unfold slope
    dsimp [f]
    simp only [mkPt_zero, mkPt_one]
    have hnum : (cy + β * b.ofLp 1) - (cy + β * a.ofLp 1) = β * (b.ofLp 1 - a.ofLp 1) := by ring
    have hden : (cx + α * b.ofLp 0) - (cx + α * a.ofLp 0) = α * (b.ofLp 0 - a.ofLp 0) := by ring
    rw [hnum, hden, div_mul_div_comm]
  have hslope_fInv : ∀ u v : ℝ², slope (fInv u) (fInv v) = (α / β) * slope u v := by
    intro u v
    unfold slope
    dsimp [fInv]
    simp only [mkPt_zero, mkPt_one]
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
      simp only [mkPt_zero, mkPt_one]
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
      simp only [mkPt_zero]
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
      simp only [mkPt_zero]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hgcap.1 hij) cx) hα
    · intro i j m hij hjm
      rw [hslope_fInv, hslope_fInv]
      exact mul_lt_mul_of_pos_left (hgcap.2 i j m hij hjm) (div_pos hα hβ)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    constructor
    · have hsub : (f a).ofLp 0 - cx = α * a.ofLp 0 := by
        dsimp [f]; simp only [mkPt_zero]; ring
      rw [hsub, abs_mul, abs_of_pos hα]
      calc α * |a.ofLp 0| < α * Mx := mul_lt_mul_of_pos_left (hboundX a ha) hα
        _ = δ := by dsimp [α]; field_simp [hMx.ne']
    · have hsub : (f a).ofLp 1 - cy = β * a.ofLp 1 := by
        dsimp [f]; simp only [mkPt_one]; ring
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
