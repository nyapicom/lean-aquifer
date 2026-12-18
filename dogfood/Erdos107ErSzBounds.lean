/-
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

-- ### Section 1: Linear shear and convex position of cups and caps

/-- Every finite point set in `ℝ²` can be linearly sheared to an `x`-distinct set of the same size,
preserving `NonTrilinear` and reflecting `HasConvexNGon`. -/
lemma exists_shear_xDistinct (P : Finset ℝ²) :
    ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
      AquiferMemo.XDistinct (P.image e) ∧
      (P.image e).card = P.card ∧
      (EuclideanGeometry.NonTrilinear (P : Set ℝ²) →
        EuclideanGeometry.NonTrilinear ((P.image e : Finset ℝ²) : Set ℝ²)) ∧
      (∀ n, EuclideanGeometry.HasConvexNGon n ((P.image e : Finset ℝ²) : Set ℝ²) →
        EuclideanGeometry.HasConvexNGon n (P : Set ℝ²)) := by
  classical
  obtain ⟨t, ht⟩ := AquiferMemo.exists_shearX_xDistinct P
  let e : ℝ² ≃ₗ[ℝ] ℝ² := AquiferMemo.shearX t
  refine ⟨e, ht, Finset.card_image_of_injective P e.injective, ?_, ?_⟩
  · intro hNT
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hxy hyz hxz hcol
    have hab : a ≠ b := fun h => hxy (congrArg e h)
    have hbc : b ≠ c := fun h => hyz (congrArg e h)
    have hac : a ≠ c := fun h => hxz (congrArg e h)
    have himg : ({e a, e b, e c} : Set ℝ²) = e '' ({a, b, c} : Set ℝ²) := by
      ext p; simp
    rw [himg] at hcol
    exact hNT ha hb hc hab hbc hac (AquiferMemo.collinear_of_linearEquiv_image e hcol)
  · rintro n ⟨S, hcard, hsub, hconv⟩
    refine ⟨S.image e.symm,
      Finset.card_image_of_injective S e.symm.injective |>.trans hcard, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨y, hy, rfl⟩
      have hyP : y ∈ P.image e := Finset.mem_coe.mp (hsub (Finset.mem_coe.mpr hy))
      rcases Finset.mem_image.mp hyP with ⟨a, ha, rfl⟩
      simpa using ha
    · rw [Finset.coe_image]
      exact AquiferMemo.convexPosition_of_linearEquiv_image e.symm hconv

/-- Every `n`-cup or `n`-cap in `P` yields `HasConvexNGon n P`. -/
lemma hasConvexNGon_of_hasCup_or_hasCap {n : ℕ} {P : Finset ℝ²}
    (h : AquiferMemo.HasCup n P ∨ AquiferMemo.HasCap n P) :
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
  · exact aux hfP hcup.1 (AquiferMemo.not_mem_convexHull_sdiff_of_isCup hcup)
  · exact aux hfP hcap.1 (AquiferMemo.not_mem_convexHull_sdiff_of_isCap hcap)

-- ### Section 2: Upper bound — Erdős–Szekeres Cups–Caps theorem [ErSz35]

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
  exact AquiferMemo.cups_caps_theorem n n (by omega) (by omega) (pts.image e) hx
    (fun a ha b hb c hc => hnt' hnt ha hb hc) hge

-- ### Section 3: Lower bound `2^(n-2) + 1 ≤ f n` [ErSz60]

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
        AquiferMemo.XDistinct Q ∧
        (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) ∧
        ¬ AquiferMemo.HasCup (i.val + 2) Q ∧
        ¬ AquiferMemo.HasCap (m - i.val + 2) Q ∧
        (∀ p ∈ Q, |p.ofLp 0 - (i.val : ℝ)| < δ ∧ |p.ofLp 1 - (i.val : ℝ) ^ 2| < δ) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → |AquiferMemo.planeSlope p q| < 1 / 4) := by
    intro i
    obtain ⟨T, hTcard, hTX, hTNT, hTNoCup, hTNoCap⟩ :=
      AquiferMemo.exists_cup_cap_free (i.val + 2) (m - i.val + 2) (by omega) (by omega)
    obtain ⟨Q, hQcard, hQX, hQNT_imp, hQNoCup_imp, hQNoCap_imp, hQbox, hQslope⟩ :=
      AquiferMemo.flatten_translate T (i.val : ℝ) ((i.val : ℝ) ^ 2) δ (1 / 4) hδ_pos (by norm_num) hTX
    have hch : (i.val + 2 + (m - i.val + 2) - 4).choose (i.val + 2 - 2) = m.choose i.val := by
      have h1 : i.val + 2 + (m - i.val + 2) - 4 = m := by omega
      have h2 : i.val + 2 - 2 = i.val := by omega
      rw [h1, h2]
    exact ⟨Q, by rw [hQcard, hTcard, hch], hQX, hQNT_imp hTNT,
      hQNoCup_imp _ hTNoCup, hQNoCap_imp _ hTNoCap, hQbox, hQslope⟩
  let B : Fin (m + 1) → Finset ℝ² := fun i => Classical.choose (hblock_exists i)
  have hBcard : ∀ i, (B i).card = m.choose i.val :=
    fun i => (Classical.choose_spec (hblock_exists i)).1
  have hBX : ∀ i, AquiferMemo.XDistinct (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.1
  have hBNT : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, ∀ c ∈ B i, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.1
  have hBNoCup : ∀ i, ¬ AquiferMemo.HasCup (i.val + 2) (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.1
  have hBNoCap : ∀ i, ¬ AquiferMemo.HasCap (m - i.val + 2) (B i) :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.2.1
  have hBbox : ∀ i, ∀ p ∈ B i,
      |p.ofLp 0 - (i.val : ℝ)| < δ ∧ |p.ofLp 1 - (i.val : ℝ) ^ 2| < δ :=
    fun i => (Classical.choose_spec (hblock_exists i)).2.2.2.2.2.1
  have hBslope : ∀ i, ∀ p ∈ B i, ∀ q ∈ B i, p ≠ q → |AquiferMemo.planeSlope p q| < 1 / 4 :=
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
      ((i.val : ℝ) + (j.val : ℝ)) - 1 / 4 < AquiferMemo.planeSlope u v ∧
        AquiferMemo.planeSlope u v < ((i.val : ℝ) + (j.val : ℝ)) + 1 / 4 := by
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
    · unfold AquiferMemo.planeSlope
      rw [lt_div_iff₀ hdx_pos]
      change (si - 1 / 4) * dx < dy
      linarith
    · unfold AquiferMemo.planeSlope
      rw [div_lt_iff₀ hdx_pos]
      change dy < (si + 1 / 4) * dx
      linarith
  have hinter_gt : ∀ {i j : Fin (m + 1)}, i < j → ∀ u ∈ B i, ∀ v ∈ B j,
      3 / 4 < AquiferMemo.planeSlope u v := by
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
  have hPX : AquiferMemo.XDistinct P := by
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
          hBNT i u hui v hvj w hwk hne_uv hne_vw hne_uw (AquiferMemo.collinear_of_planeOrient_eq_zero h0)
      · have hik : i < k := lt_of_le_of_ne hjk h2
        have hne_uv : u ≠ v := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hs1 : AquiferMemo.planeSlope u v < 1 / 4 := (abs_lt.mp (hBslope i u hui v hvj hne_uv)).2
        have hs2 : 3 / 4 < AquiferMemo.planeSlope v w := hinter_gt hik v hvj w hwk
        exact mt (AquiferMemo.planeOrient_and_planeSlope_between huv hvw).2.2.1.mp (by linarith)
    · have hij_lt : i < j := lt_of_le_of_ne hij h1
      by_cases h2 : j = k
      · subst h2
        have hne_vw : v ≠ w := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hs1 : 3 / 4 < AquiferMemo.planeSlope u v := hinter_gt hij_lt u hui v hvj
        have hs2 : AquiferMemo.planeSlope v w < 1 / 4 := (abs_lt.mp (hBslope j v hvj w hwk hne_vw)).2
        exact mt (AquiferMemo.planeOrient_and_planeSlope_between huv hvw).2.2.1.mp (by linarith)
      · have hjk_lt : j < k := lt_of_le_of_ne hjk h2
        have hs1 := (hinter_slope hij_lt u hui v hvj).2
        have hs2 := (hinter_slope hjk_lt v hvj w hwk).1
        have hik_gap : (i.val : ℝ) + 2 ≤ (k.val : ℝ) := by
          have : i.val + 2 ≤ k.val := by omega
          exact_mod_cast this
        exact mt (AquiferMemo.planeOrient_and_planeSlope_between huv hvw).2.2.1.mp (by linarith)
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
  have hSX : AquiferMemo.XDistinct S := fun u hu v hv => hPX u (hSsub hu) v (hSsub hv)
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
    AquiferMemo.convexPosition_upper_cap_lower_cup
      (fun a ha b hb c hc => hSNT ha hb hc) hSconv hp₀ hp₁ hmin hmax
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
      have hXU : AquiferMemo.XDistinct U := fun u hu v hv => hSX u (hU_sub_S hu) v (hU_sub_S hv)
      have hcapU : AquiferMemo.HasCap U.card U :=
        (AquiferMemo.hasCup_and_hasCap_card_of_forall_slope U hXU).2 fun x hx y hy z hz hxy hyz =>
          hupper x (hU_sub_S hx) y (hU_sub_S hy) z (hU_sub_S hz)
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
            hxy hyz
      rcases AquiferMemo.hasCap_of_le hge hcapU with ⟨f, hfU, hfcap⟩
      exact hBNoCap a ⟨f, fun i => hS_in_Ba (hU_sub_S (hfU i)), hfcap⟩
    have hL_card : L.card ≤ a.val + 1 := by
      by_contra hgt
      have hge : a.val + 2 ≤ L.card := by omega
      have hXL : AquiferMemo.XDistinct L := fun u hu v hv => hSX u (hL_sub_S hu) v (hL_sub_S hv)
      have hcupL : AquiferMemo.HasCup L.card L :=
        (AquiferMemo.hasCup_and_hasCap_card_of_forall_slope L hXL).1 fun x hx y hy z hz hxy hyz =>
          hlower x (hL_sub_S hx) y (hL_sub_S hy) z (hL_sub_S hz)
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
            hxy hyz
      rcases AquiferMemo.hasCup_of_le hge hcupL with ⟨f, hfL, hfcup⟩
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
        have hs1 : AquiferMemo.planeSlope p₀ q < 1 / 4 :=
          (abs_lt.mp (hBslope a p₀ hp₀a q hqa (Ne.symm hqp0))).2
        have hs2 : 3 / 4 < AquiferMemo.planeSlope q p₁ := hinter_gt hab_lt q hqa p₁ hp₁b
        have hor : 0 < AquiferMemo.planeOrient p₀ q p₁ :=
          (AquiferMemo.planeOrient_and_planeSlope_between hp0q hqp1).1.mpr (by linarith)
        rw [hswap_last]
        linarith
    have hBa_card : (S ∩ B a).card ≤ a.val + 1 := by
      by_contra hgt
      have hge : a.val + 2 ≤ (S ∩ B a).card := by omega
      have hXBa : AquiferMemo.XDistinct (S ∩ B a) := fun u hu v hv =>
        hSX u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      have hcupBa : AquiferMemo.HasCup (S ∩ B a).card (S ∩ B a) :=
        (AquiferMemo.hasCup_and_hasCap_card_of_forall_slope (S ∩ B a) hXBa).1
          fun x hx y hy z hz hxy hyz =>
          hlower x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
            z (Finset.mem_inter.mp hz).1
            (hBa_lower x hx) (hBa_lower y hy) (hBa_lower z hz) hxy hyz
      rcases AquiferMemo.hasCup_of_le hge hcupBa with ⟨f, hf, hfcup⟩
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
        have hs1 : 3 / 4 < AquiferMemo.planeSlope p₀ q := hinter_gt hab_lt p₀ hp₀a q hqb
        have hs2 : AquiferMemo.planeSlope q p₁ < 1 / 4 :=
          (abs_lt.mp (hBslope b q hqb p₁ hp₁b hqp1)).2
        have hor : AquiferMemo.planeOrient p₀ q p₁ < 0 :=
          (AquiferMemo.planeOrient_and_planeSlope_between hp0q hqp1_x).2.1.mpr (by linarith)
        rw [hswap_last]
        linarith
    have hBb_card : (S ∩ B b).card ≤ m - b.val + 1 := by
      by_contra hgt
      have hge : m - b.val + 2 ≤ (S ∩ B b).card := by omega
      have hXBb : AquiferMemo.XDistinct (S ∩ B b) := fun u hu v hv =>
        hSX u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
      have hcapBb : AquiferMemo.HasCap (S ∩ B b).card (S ∩ B b) :=
        (AquiferMemo.hasCup_and_hasCap_card_of_forall_slope (S ∩ B b) hXBb).2
          fun x hx y hy z hz hxy hyz =>
          hupper x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
            z (Finset.mem_inter.mp hz).1
            (hBb_upper x hx) (hBb_upper y hy) (hBb_upper z hz) hxy hyz
      rcases AquiferMemo.hasCap_of_le hge hcapBb with ⟨f, hf, hfcap⟩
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
          (AquiferMemo.planeOrient_and_planeSlope_between hp0w hwp1).1.mpr (by linarith)
        rw [hswap_last]
        linarith
      have hcontra_pair : ∀ x ∈ S ∩ B j, ∀ y ∈ S ∩ B j, x.ofLp 0 < y.ofLp 0 → False := by
        intro x hx y hy hxy
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxj⟩
        rcases Finset.mem_inter.mp hy with ⟨hyS, hyj⟩
        have hne_xy : x ≠ y := fun h => by
          have := congrArg (fun p : ℝ² => p.ofLp 0) h; linarith
        have hp0x : p₀.ofLp 0 < x.ofLp 0 := hBx_lt haj p₀ hp₀a x hxj
        have hsl_cup : AquiferMemo.planeSlope p₀ x < AquiferMemo.planeSlope x y :=
          hlower p₀ hp₀ x hxS y hyS (Or.inl rfl)
            (Or.inr (Or.inr (hmid_lower x hx))) (Or.inr (Or.inr (hmid_lower y hy))) hp0x hxy
        have hs1 : 3 / 4 < AquiferMemo.planeSlope p₀ x := hinter_gt haj p₀ hp₀a x hxj
        have hs2 : AquiferMemo.planeSlope x y < 1 / 4 :=
          (abs_lt.mp (hBslope j x hxj y hyj hne_xy)).2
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
