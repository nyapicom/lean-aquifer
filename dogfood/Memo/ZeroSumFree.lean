/-
Memo entries on zero-sum-free subsets of finite abelian groups and Olson's theorem (Aquifer dogfooding, 2026-12).
-/
import AquiferMemo.SumsetGrowth
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-! Zero-sum-free subsets of additive commutative groups: basic subset-sum properties, disjoint union unique-zero Moser–Scherk lower bound, Olson's quadratic subset-sum bound `|S.subsetSum| > 1 + |S|^2 / 9` (Thm 3.2), and Olson's cardinality bound `|S| < 3√|G|` (Cor 3.2.1). -/

namespace AquiferMemo

open Finset
open scoped Pointwise

/-- A finite subset `S` of an additive commutative monoid is *zero-sum-free* if no nonempty
subset `T ⊆ S` has sum `0`. -/
def IsZeroSumFree {G : Type*} [AddCommMonoid G] (S : Finset G) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, x ≠ 0

/-- Any subset of a zero-sum-free set is zero-sum-free. -/
theorem isZeroSumFree_subset {G : Type*} [AddCommMonoid G] {S T : Finset G}
    (hTS : T ⊆ S) (hzsf : IsZeroSumFree S) : IsZeroSumFree T :=
  fun U hUT hUne hsum => hzsf U (hUT.trans hTS) hUne hsum

/-- For disjoint subsets `P, R` of a zero-sum-free set `S`, `0 ∉ P.subsetSum + R`.
Use to bound `|R|` against `|P.subsetSumᶜ|` or show `P.subsetSum ≠ Finset.univ`. -/
theorem zero_notMem_subsetSum_add_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S P R : Finset G} (hzsf : IsZeroSumFree S) (hPS : P ⊆ S) (hRS : R ⊆ S)
    (hdisj : Disjoint P R) :
    (0 : G) ∉ P.subsetSum + R := by
  intro h0
  rcases Finset.mem_add.mp h0 with ⟨b, hb, x, hx, hbx⟩
  rcases Finset.mem_subsetSum_iff.mp hb with ⟨T, hTP, rfl⟩
  have hxT : x ∉ T := fun h => Finset.disjoint_left.mp hdisj (hTP h) hx
  have hsub : insert x T ⊆ S := Finset.insert_subset (hRS hx) (hTP.trans hPS)
  have hsum : ∑ y ∈ insert x T, y = 0 := by rw [Finset.sum_insert hxT, add_comm]; exact hbx
  exact hzsf (insert x T) hsub (Finset.insert_nonempty x T) hsum

/-- If `P, R ⊆ S` are disjoint with `R` nonempty and `S` zero-sum-free, then
`P.subsetSum ≠ Finset.univ` and `R.card ≤ P.subsetSumᶜ.card`. -/
theorem subsetSum_ne_univ_and_card_le_compl {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {S P R : Finset G} (hzsf : IsZeroSumFree S) (hPS : P ⊆ S) (hRS : R ⊆ S)
    (hdisj : Disjoint P R) (hRne : R.Nonempty) :
    P.subsetSum ≠ Finset.univ ∧ R.card ≤ P.subsetSumᶜ.card := by
  have h0 : (0 : G) ∉ P.subsetSum + R :=
    zero_notMem_subsetSum_add_of_zeroSumFree hzsf hPS hRS hdisj
  refine ⟨?_, ?_⟩
  · intro huniv
    obtain ⟨x, hx⟩ := hRne
    exact h0 (Finset.mem_add.mpr ⟨-x, huniv ▸ Finset.mem_univ (-x), x, hx, neg_add_cancel x⟩)
  · have hne : P.subsetSum + R ≠ Finset.univ := fun huniv => h0 (huniv ▸ Finset.mem_univ 0)
    have hle : P.subsetSum.card + R.card ≤ Fintype.card G := by
      by_contra hlt
      exact hne (add_eq_univ_of_card_lt_add (Nat.lt_of_not_ge hlt))
    have hcompl : P.subsetSum.card + P.subsetSumᶜ.card = Fintype.card G :=
      Finset.card_add_card_compl _
    omega

/-- Any two distinct elements of a zero-sum-free set have `4` distinct subset sums. -/
theorem card_subsetSum_pair_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hzsf : IsZeroSumFree S) {a₀ a₁ : G}
    (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S) (hne : a₀ ≠ a₁) :
    ({a₀, a₁} : Finset G).subsetSum.card = 4 := by
  have ha₀_ne0 : a₀ ≠ 0 := by
    simpa using hzsf {a₀} (Finset.singleton_subset_iff.mpr ha₀) (Finset.singleton_nonempty a₀)
  have ha₁_ne0 : a₁ ≠ 0 := by
    simpa using hzsf {a₁} (Finset.singleton_subset_iff.mpr ha₁) (Finset.singleton_nonempty a₁)
  have ha₀₁_ne0 : a₀ + a₁ ≠ 0 := by
    have hsub : ({a₀, a₁} : Finset G) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha₀
      · exact (Finset.mem_singleton.mp hx1) ▸ ha₁
    have hsum := hzsf {a₀, a₁} hsub (Finset.insert_nonempty a₀ {a₁})
    rwa [Finset.sum_pair hne] at hsum
  have h1 : ({a₁} : Finset G).subsetSum = {0, a₁} := by
    have := (subsetSum_insert_of_notMem (A := (∅ : Finset G)) (Finset.notMem_empty a₁)).1
    simpa [Finset.subsetSum] using this
  have h2 : ({a₀, a₁} : Finset G).subsetSum = {0, a₁, a₀, a₁ + a₀} := by
    have hnot : a₀ ∉ ({a₁} : Finset G) := by simp [hne]
    rw [(subsetSum_insert_of_notMem hnot).1, h1]
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    aesop
  rw [h2]
  have hne1 : (0 : G) ∉ ({a₁, a₀, a₁ + a₀} : Finset G) := by
    simp [ha₁_ne0.symm, ha₀_ne0.symm, add_comm a₁ a₀, ha₀₁_ne0.symm]
  have hne2 : a₁ ∉ ({a₀, a₁ + a₀} : Finset G) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne.symm, fun h => ha₀_ne0 ?_⟩
    calc a₀ = (a₁ + a₀) - a₁ := by abel
      _ = a₁ - a₁ := by rw [← h]
      _ = 0 := sub_self a₁
  have hne3 : a₀ ∉ ({a₁ + a₀} : Finset G) := by
    simp only [Finset.mem_singleton]
    intro h
    apply ha₁_ne0
    calc a₁ = (a₁ + a₀) - a₀ := by abel
      _ = a₀ - a₀ := by rw [← h]
      _ = 0 := sub_self a₀
  rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_insert_of_notMem hne3, Finset.card_singleton]

/-- Subset sums of a disjoint union equal the pointwise sum of the subset sums, and when the
union is zero-sum-free, `0` has the unique representation `0 + 0` in `A.subsetSum + B.subsetSum`.
Use to split subset sums across a partition of a zero-sum-free set. -/
theorem subsetSum_union_and_unique_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hdisj : Disjoint A B) (hzsf : IsZeroSumFree (A ∪ B)) :
    (A ∪ B).subsetSum = A.subsetSum + B.subsetSum ∧
      ∀ a ∈ A.subsetSum, ∀ b ∈ B.subsetSum, a + b = 0 → a = 0 ∧ b = 0 := by
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Finset.mem_subsetSum_iff, Finset.mem_add]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hTA : T ∩ A ⊆ A := Finset.inter_subset_right
      have hTB : T ∩ B ⊆ B := Finset.inter_subset_right
      have hT_eq : T = (T ∩ A) ∪ (T ∩ B) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hT hx) with hxA | hxB
          · left; exact ⟨hx, hxA⟩
          · right; exact ⟨hx, hxB⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hT_disj : Disjoint (T ∩ A) (T ∩ B) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      refine ⟨∑ x ∈ T ∩ A, x, ⟨T ∩ A, hTA, rfl⟩, ∑ x ∈ T ∩ B, x, ⟨T ∩ B, hTB, rfl⟩, ?_⟩
      conv_rhs => rw [hT_eq, Finset.sum_union hT_disj]
    · rintro ⟨a, ⟨T₁, hT₁, rfl⟩, b, ⟨T₂, hT₂, rfl⟩, rfl⟩
      exact ⟨T₁ ∪ T₂, Finset.union_subset_union hT₁ hT₂, Finset.sum_union (hdisj.mono hT₁ hT₂)⟩
  · intro a ha b hb hab
    rcases Finset.mem_subsetSum_iff.mp ha with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_subsetSum_iff.mp hb with ⟨T₂, hT₂, rfl⟩
    have hT_disj : Disjoint T₁ T₂ := hdisj.mono hT₁ hT₂
    have hT_sub : T₁ ∪ T₂ ⊆ A ∪ B := Finset.union_subset_union hT₁ hT₂
    have hsum : ∑ x ∈ T₁ ∪ T₂, x = 0 := by rw [Finset.sum_union hT_disj]; exact hab
    have hnotne : ¬ (T₁ ∪ T₂).Nonempty := fun hne => hzsf (T₁ ∪ T₂) hT_sub hne hsum
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hnotne
    rcases hnotne with ⟨rfl, rfl⟩
    simp

/-- For disjoint sets `A, B` whose union is zero-sum-free,
`|A.subsetSum| + |B.subsetSum| ≤ |(A ∪ B).subsetSum| + 1`.
Use via Moser–Scherk when inducting on a partition of a zero-sum-free set. -/
theorem card_subsetSum_union_ge_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hdisj : Disjoint A B) (hzsf : IsZeroSumFree (A ∪ B)) :
    A.subsetSum.card + B.subsetSum.card ≤ (A ∪ B).subsetSum.card + 1 := by
  have ⟨hsum, huniq⟩ := subsetSum_union_and_unique_zero hdisj hzsf
  have hms := moser_scherk_zero A.subsetSum B.subsetSum
    Finset.zero_mem_subsetSum Finset.zero_mem_subsetSum
  have hfilt : A.subsetSum.filter (fun a => -a ∈ B.subsetSum) ⊆ ({0} : Finset G) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haA, hnaB⟩
    rw [Finset.mem_singleton]
    exact (huniq a haA (-a) hnaB (add_neg_cancel a)).1
  have hfilt_card : (A.subsetSum.filter (fun a => -a ∈ B.subsetSum)).card ≤ 1 :=
    (Finset.card_le_card hfilt).trans_eq (Finset.card_singleton 0)
  rw [hsum]
  omega

private noncomputable def olsonY (s : ℕ) : ℕ → ℝ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | t + 1 =>
    let prev := olsonY s t
    prev + min ((prev + 1) / 2) (((s : ℝ) - (t + 1 : ℝ) + 3) / 4)

private lemma olsonY_succ (s t : ℕ) (ht : 2 ≤ t) :
    olsonY s (t + 1) =
      olsonY s t + min ((olsonY s t + 1) / 2) (((s : ℝ) - (t + 1 : ℝ) + 3) / 4) := by
  rcases t with _ | _ | k <;> [omega; omega; rfl]

private lemma olsonY_ge_four {s t : ℕ} (ht : 2 ≤ t) (hts : t ≤ s) : 4 ≤ olsonY s t := by
  induction t, ht using Nat.le_induction with
  | base => simp [olsonY]
  | succ k hk ih =>
    rw [olsonY_succ s k hk]
    have h4 := ih (Nat.le_of_succ_le hts)
    have hks : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hts
    have hmin : 0 ≤ min ((olsonY s k + 1) / 2) (((s : ℝ) - (k + 1 : ℝ) + 3) / 4) :=
      le_min (by linarith) (by linarith)
    linarith

private lemma olsonY_mono {s t k : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hks : k ≤ s) :
    olsonY s t ≤ olsonY s k := by
  induction k, htk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 := ih (Nat.le_of_succ_le hks)
    rw [olsonY_succ s m (le_trans ht hm)]
    have h4 := olsonY_ge_four (le_trans ht hm) (Nat.le_of_succ_le hks)
    have hms : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hks
    have hmin : 0 ≤ min ((olsonY s m + 1) / 2) (((s : ℝ) - (m + 1 : ℝ) + 3) / 4) :=
      le_min (by linarith) (by linarith)
    linarith

private lemma olsonY_large_u_helper {u : ℕ} (hu : 10 ≤ u) :
    18 * ((u : ℝ) - 2) < 10 * (3 / 2 : ℝ) ^ (u - 3) + ((u : ℝ) - 3) := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow7 : (3 / 2 : ℝ) ^ 7 ≤ (3 / 2 : ℝ) ^ (k - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow4 : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ (k - 3) := by
      have : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 7 := by norm_num
      linarith
    rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
    push_cast
    linarith

private lemma olsonY_step_mono {x y c : ℝ} (hxy : x ≤ y) :
    x + min ((x + 1) / 2) c ≤ y + min ((y + 1) / 2) c :=
  add_le_add hxy (le_min (le_trans (min_le_left _ _) (by linarith)) (min_le_right _ _))

private lemma olsonY_lower_bound {s : ℕ} (hs : 3 ≤ s) :
    ∃ Δ : ℝ, Δ < (s : ℝ) ^ 2 / 72 ∧
      ∀ t : ℕ, 2 ≤ t → t ≤ s →
        4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) - ((s : ℝ) - t) * ((s : ℝ) - t + 5)) / 8 - Δ ≤
          olsonY s t := by
  classical
  let F : ℕ → ℝ := fun t =>
    4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) - ((s : ℝ) - t) * ((s : ℝ) - t + 5)) / 8
  have hF2 : F 2 = 4 := by dsimp [F]; ring
  have hFsucc : ∀ t : ℕ, F (t + 1) - F t = ((s : ℝ) - (t + 1 : ℝ) + 3) / 4 := by
    intro t; dsimp [F]; push_cast; ring
  let P : ℕ → Prop := fun t => (olsonY s t + 1) / 2 < ((s : ℝ) - (t + 1 : ℝ) + 3) / 4
  have hnotPs : ¬ P s := by
    have h4 := olsonY_ge_four (by omega : 2 ≤ s) le_rfl
    dsimp [P]; linarith
  have hex : ∃ u, 2 ≤ u ∧ ¬ P u := ⟨s, by omega, hnotPs⟩
  let u := Nat.find hex
  have hu_spec : 2 ≤ u ∧ ¬ P u := Nat.find_spec hex
  have hu2 : 2 ≤ u := hu_spec.1
  have hnotPu : ¬ P u := hu_spec.2
  have hus : u ≤ s := Nat.find_min' hex ⟨by omega, hnotPs⟩
  have hu_min : ∀ t, 2 ≤ t → t < u → P t := fun t ht htu => by
    by_contra hnt; exact Nat.find_min hex htu ⟨ht, hnt⟩
  have hnotP_ge : ∀ k, u ≤ k → k ≤ s → ¬ P k := by
    intro k huk hks hPk
    have hy := olsonY_mono hu2 huk hks
    have hku : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast huk
    dsimp [P] at hnotPu hPk; apply hnotPu; linarith
  have hy_pow : ∀ t, 2 ≤ t → t ≤ u → olsonY s t = 5 * (3 / 2 : ℝ) ^ (t - 2) - 1 := by
    intro t ht htu
    induction t, ht using Nat.le_induction with
    | base => norm_num [olsonY]
    | succ k hk ih =>
      have hPk := hu_min k hk (by omega)
      rw [olsonY_succ s k hk, min_eq_left (le_of_lt hPk), ih (Nat.le_of_succ_le htu)]
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
  have h_up : ∀ a b, 2 ≤ a → a ≤ b → b ≤ u → F a - olsonY s a ≤ F b - olsonY s b := by
    intro a b ha hab hbu
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hbu)
      have ham : 2 ≤ m := le_trans ha hm
      have hPm := hu_min m ham (by omega)
      have hF := hFsucc m
      rw [olsonY_succ s m ham, min_eq_left (le_of_lt hPm)]
      dsimp [P] at hPm; linarith
  have h_eq : ∀ b, u ≤ b → b ≤ s → F b - olsonY s b = F u - olsonY s u := by
    intro b hub hbs
    induction b, hub using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hbs)
      have hnotPm := hnotP_ge m hm (Nat.le_of_succ_le hbs)
      have hle : ((s : ℝ) - (m + 1 : ℝ) + 3) / 4 ≤ (olsonY s m + 1) / 2 := by
        dsimp [P] at hnotPm; linarith
      have hF := hFsucc m
      rw [olsonY_succ s m (le_trans hu2 hm), min_eq_right hle]
      linarith
  let Δ : ℝ := F u - olsonY s u
  refine ⟨Δ, ?_, ?_⟩
  · by_cases hu2_eq : u = 2
    · have hΔ0 : Δ = 0 := by dsimp [Δ]; rw [hu2_eq, hF2]; simp [olsonY]
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      rw [hΔ0]; positivity
    · have hu3 : 3 ≤ u := by omega
      have hyu : olsonY s u = 5 * (3 / 2 : ℝ) ^ (u - 2) - 1 := hy_pow u hu2 le_rfl
      have hΔ_eq :
          Δ = (2 * (s : ℝ) * ((u : ℝ) - 2) + (u : ℝ) * (5 - (u : ℝ)) + 34 -
            40 * (3 / 2 : ℝ) ^ (u - 2)) / 8 := by
        dsimp [Δ, F]; rw [hyu]; ring
      by_cases hu9 : u ≤ 9
      · suffices h : 0 < (s : ℝ) ^ 2 - 72 * Δ by linarith
        have hsq : 0 ≤ ((s : ℝ) - 9 * ((u : ℝ) - 2)) ^ 2 := sq_nonneg _
        interval_cases u <;> norm_num at hΔ_eq hsq ⊢ <;> nlinarith
      · have hu10 : 10 ≤ u := by omega
        have hu_sub : 2 ≤ u - 1 := by omega
        have hPu1 := hu_min (u - 1) hu_sub (by omega)
        have hyu1 := hy_pow (u - 1) hu_sub (by omega)
        dsimp [P] at hPu1
        rw [hyu1, show u - 1 - 2 = u - 3 by omega] at hPu1
        have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hu_cast] at hPu1
        have hlt_s : 10 * (3 / 2 : ℝ) ^ (u - 3) + ((u : ℝ) - 3) < (s : ℝ) := by linarith
        have h18 : 18 * ((u : ℝ) - 2) < (s : ℝ) :=
          lt_trans (olsonY_large_u_helper hu10) hlt_s
        have huR : (10 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu10
        have hpow_pos : (0 : ℝ) ≤ 40 * (3 / 2 : ℝ) ^ (u - 2) := by positivity
        have hquad : (u : ℝ) * (5 - (u : ℝ)) + 34 < 0 := by nlinarith
        have hΔ_lt : Δ < 2 * (s : ℝ) * ((u : ℝ) - 2) / 8 := by linarith
        have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hmul : 18 * ((u : ℝ) - 2) * (s : ℝ) < (s : ℝ) * (s : ℝ) :=
          mul_lt_mul_of_pos_right h18 hs0
        linarith
  · intro t ht hts
    have htle : F t - olsonY s t ≤ Δ :=
      if htu : t ≤ u then h_up t u ht htu le_rfl else (h_eq t (by omega) hts).le
    dsimp [Δ, F] at htle ⊢; linarith

private lemma card_image_filter_ge {G : Type*} [DecidableEq G] {n : ℕ}
    (a : Fin n ↪ G) (t : ℕ) (_ht : t ≤ n) :
    ((Finset.univ.filter (fun i : Fin n => t ≤ i.1)).image a).card = n - t := by
  rw [Finset.card_image_of_injective _ a.injective]
  have hbij : Finset.univ.filter (fun i : Fin n => t ≤ i.1) =
      (Finset.Ico t n).attach.map
        ⟨fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩, fun j₁ j₂ h => by
          ext; exact congrArg Fin.val h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hit => ⟨i.1, ⟨hit, i.2⟩, rfl⟩, fun ⟨_, ⟨htk, _⟩, h⟩ => h ▸ htk⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]

private lemma olson_greedy_growth {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (hs : 3 ≤ S.card) (_hgen : AddSubgroup.closure (S : Set G) = ⊤)
    (hzsf : IsZeroSumFree S) :
    ∃ (a : Fin S.card ↪ G) (q : ℕ) (Δ : ℝ),
      (∀ i, a i ∈ S) ∧ 2 ≤ q ∧ q ≤ S.card ∧ Δ < (S.card : ℝ) ^ 2 / 72 ∧
      (∀ t : ℕ, 2 ≤ t → t ≤ q →
        4 + (((S.card : ℝ) - 2) * ((S.card : ℝ) + 3) -
            ((S.card : ℝ) - t) * ((S.card : ℝ) - t + 5)) / 8 - Δ ≤
          (((Finset.univ.filter (fun i : Fin S.card => i.1 < t)).image a).subsetSum.card : ℝ)) ∧
      (q < S.card →
        let Sq := ((Finset.univ.filter (fun i : Fin S.card => i.1 < q)).image a).subsetSum
        let H := AddSubgroup.closure
          (((Finset.univ.filter (fun i : Fin S.card => q ≤ i.1)).image a) : Set G)
        H ≠ ⊤ ∧ Nat.card H < 2 * min Sq.card Sqᶜ.card) := by
  classical
  have hchain : ∀ k, 2 ≤ k → k ≤ S.card →
      ∃ L : List G, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧
        ∀ t (ht2 : 2 ≤ t) (htk : t < k) (htL : t < L.length),
          ∀ x ∈ S \ (L.take t).toFinset,
            boundaryCard (L.take t).toFinset.subsetSum x ≤
              boundaryCard (L.take t).toFinset.subsetSum (L[t]'htL) := by
    intro k hk hks
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₀]; omega : 0 < (S.erase a₀).card)
      rcases Finset.mem_erase.mp ha₁ with ⟨hne, ha₁S⟩
      refine ⟨[a₀, a₁], rfl, by simp [hne.symm], ?_, fun t ht2 htk => by omega⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    | succ k hk ih =>
      obtain ⟨L, hlen, hnodup, hLS, hgreedy⟩ := ih (Nat.le_of_succ_le hks)
      have hLcard : L.toFinset.card = k := by rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hLsub : L.toFinset ⊆ S := fun x hx => hLS x (List.mem_toFinset.mp hx)
      have hRne : (S \ L.toFinset).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub, hLcard]; omega
      set f := boundaryCard L.toFinset.subsetSum
      obtain ⟨x, hxR, hx_max⟩ := Finset.exists_mem_eq_sup' hRne f
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxR).1
      have hxnotL : x ∉ L := fun h => (Finset.mem_sdiff.mp hxR).2 (List.mem_toFinset.mpr h)
      refine ⟨L ++ [x], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton x, fun y hy z hz => ?_⟩
        simp only [List.mem_singleton] at hz; subst hz
        exact fun heq => hxnotL (heq ▸ hy)
      · intro y hy
        rcases List.mem_append.mp hy with hyL | hyx
        · exact hLS y hyL
        · simp only [List.mem_singleton] at hyx; exact hyx ▸ hxS
      · intro t ht2 htk htL y hy
        by_cases htk_lt : t < k
        · have htL' : t < L.length := by omega
          have htake : (L ++ [x]).take t = L.take t := List.take_append_of_le_length (by omega)
          rw [List.getElem_append_left htL']
          simp only [htake] at hy ⊢
          exact hgreedy t ht2 htk_lt htL' y hy
        · have htk_eq : t = k := by omega
          have htake : (L ++ [x]).take t = L := by rw [htk_eq, ← hlen]; exact List.take_left' rfl
          have hget : (L ++ [x])[t]'htL = x := by
            rw [List.getElem_append_right (by omega : L.length ≤ t)]
            simp [show t - L.length = 0 by omega]
          rw [hget]
          simp only [htake] at hy ⊢
          calc boundaryCard L.toFinset.subsetSum y
              ≤ (S \ L.toFinset).sup' hRne f := Finset.le_sup' f hy
            _ = boundaryCard L.toFinset.subsetSum x := hx_max
  obtain ⟨L, hlen, hnodup, hLS, hgreedy⟩ := hchain S.card (by omega) le_rfl
  let a : Fin S.card ↪ G :=
    ⟨fun i => L[i.1]'(by rw [hlen]; exact i.2), fun i j hij => Fin.ext ((hnodup.getElem_inj_iff).mp hij)⟩
  have haS : ∀ i, a i ∈ S := fun i => hLS _ (List.getElem_mem (by rw [hlen]; exact i.2))
  have hL_eq_S : L.toFinset = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => hLS x (List.mem_toFinset.mp hx)) ?_
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  let P : ℕ → Finset G := fun t => (Finset.univ.filter (fun i : Fin S.card => i.1 < t)).image a
  let Ssum : ℕ → Finset G := fun t => (P t).subsetSum
  let R : ℕ → Finset G := fun t => (Finset.univ.filter (fun i : Fin S.card => t ≤ i.1)).image a
  let H : ℕ → AddSubgroup G := fun t => AddSubgroup.closure (R t : Set G)
  have hP_take : ∀ t, t ≤ S.card → P t = (L.take t).toFinset := by
    intro t ht; ext y
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hit, rfl⟩
      have hitake : i.1 < (L.take t).length := by simp [List.length_take, hlen, hit, i.2]
      have ha_eq : a i = (L.take t)[i.1]'hitake := by
        change L[i.1]'(by rw [hlen]; exact i.2) = (L.take t)[i.1]'hitake
        exact List.getElem_take.symm
      rw [ha_eq]; exact List.getElem_mem hitake
    · intro hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hkt : k < t := lt_of_lt_of_le (by simpa [List.length_take] using hk) (min_le_left _ _)
      have hkS : k < S.card := by omega
      exact ⟨⟨k, hkS⟩, hkt, List.getElem_take.symm⟩
  have hP_sub : ∀ t, P t ⊆ S := fun t y hy => by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact haS i
  have hR_sub : ∀ t, R t ⊆ S := fun t y hy => by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact haS i
  have hPR_disj : ∀ t, Disjoint (P t) (R t) := by
    intro t; rw [Finset.disjoint_left]; intro y hyP hyR
    rcases Finset.mem_image.mp hyP with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hyR with ⟨j, hj, hij⟩
    have := a.injective hij.symm; subst this
    have hi' : i.1 < t := (Finset.mem_filter.mp hi).2
    have hj' : t ≤ i.1 := (Finset.mem_filter.mp hj).2
    omega
  have hR_eq_sdiff : ∀ t, t ≤ S.card → R t = S \ P t := by
    intro t ht; apply Finset.Subset.antisymm
    · intro y hyR; exact Finset.mem_sdiff.mpr ⟨hR_sub t hyR, Finset.disjoint_right.mp (hPR_disj t) hyR⟩
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyP⟩
      rw [← hL_eq_S, List.mem_toFinset] at hyS
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hyS
      have hkS : k < S.card := hlen ▸ hk
      have hkt : t ≤ k := by
        by_contra hlt; apply hyP
        exact Finset.mem_image.mpr ⟨⟨k, hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨k, hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
  have hR_card : ∀ t, t ≤ S.card → (R t).card = S.card - t := fun t ht => card_image_filter_ge a t ht
  let Q : Prop := ∃ t, 2 ≤ t ∧ t < S.card ∧ Nat.card (H t) < 2 * min (Ssum t).card (Ssum t)ᶜ.card
  let q : ℕ := if hQ : Q then Nat.find hQ else S.card
  have hq2 : 2 ≤ q := by
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte]; exact (Nat.find_spec hQ).1
    · simp only [q, hQ, ↓reduceDIte]; omega
  have hqs : q ≤ S.card := by
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte]; exact le_of_lt (Nat.find_spec hQ).2.1
    · simp only [q, hQ, ↓reduceDIte]; exact le_rfl
  have hq_min : ∀ t, 2 ≤ t → t < q → 2 * min (Ssum t).card (Ssum t)ᶜ.card ≤ Nat.card (H t) := by
    intro t ht htq
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte] at htq
      by_contra hlt
      exact Nat.find_min hQ htq ⟨ht, lt_trans htq (Nat.find_spec hQ).2.1, Nat.lt_of_not_ge hlt⟩
    · simp only [q, hQ, ↓reduceDIte] at htq
      by_contra hlt
      exact hQ ⟨t, ht, htq, Nat.lt_of_not_ge hlt⟩
  have hgrowth : ∀ t, 2 ≤ t → t ≤ q → olsonY S.card t ≤ ((Ssum t).card : ℝ) := by
    intro t ht htq
    induction t, ht using Nat.le_induction with
    | base =>
      have ha01_ne : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ := fun h => by
        have := a.injective h; simp at this
      have hP2 : P 2 = {a ⟨0, by omega⟩, a ⟨1, by omega⟩} := by
        ext y
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi2, rfl⟩
          rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
          · left; exact congrArg a (Fin.ext h0)
          · right; exact congrArg a (Fin.ext h1)
        · rintro (rfl | rfl) <;> [exact ⟨⟨0, by omega⟩, by simp, rfl⟩; exact ⟨⟨1, by omega⟩, by simp, rfl⟩]
      have hcard4 : (Ssum 2).card = 4 := by
        dsimp [Ssum]; rw [hP2]; exact card_subsetSum_pair_of_zeroSumFree hzsf (haS _) (haS _) ha01_ne
      simp [olsonY, hcard4]
    | succ k hk ih =>
      have hkq : k < q := by omega
      have hks : k < S.card := lt_of_lt_of_le hkq hqs
      have hPsucc : P (k + 1) = insert (a ⟨k, hks⟩) (P k) := by
        ext y
        simp only [P, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hik, rfl⟩
          by_cases hik_eq : i.1 = k
          · left; exact congrArg a (Fin.ext hik_eq)
          · right; exact ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hik, rfl⟩)
          · exact ⟨⟨k, hks⟩, Nat.lt_succ_self k, rfl⟩
          · exact ⟨i, by omega, rfl⟩
      have hnotP : a ⟨k, hks⟩ ∉ P k := by
        intro h
        rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
        have hval : i.1 = k := congrArg Fin.val (a.injective heq)
        have hi' : i.1 < k := (Finset.mem_filter.mp hi).2
        omega
      have hSsum_succ :
          (Ssum (k + 1)).card = (Ssum k).card + boundaryCard (Ssum k) (a ⟨k, hks⟩) := by
        dsimp [Ssum]; rw [hPsucc]; exact (subsetSum_insert_of_notMem hnotP).2
      have hRne : (R k).Nonempty := by rw [← Finset.card_pos, hR_card k (le_of_lt hks)]; omega
      have hSsum_compl := subsetSum_ne_univ_and_card_le_compl hzsf (hP_sub k) (hR_sub k)
        (hPR_disj k) hRne
      have h0R : (0 : G) ∉ R k := fun h0 => by
        have := hzsf {0} (Finset.singleton_subset_iff.mpr (hR_sub k h0)) (Finset.singleton_nonempty 0)
        simp at this
      obtain ⟨x, hxR, hx_bd⟩ := exists_boundaryCard_ge (Ssum k) (R k) Finset.subsetSum_nonempty
        hSsum_compl.1 h0R (hq_min k hk hkq)
      have hx_greedy : boundaryCard (Ssum k) x ≤ boundaryCard (Ssum k) (a ⟨k, hks⟩) := by
        have hx' : x ∈ S \ (L.take k).toFinset := by
          rw [← hP_take k (le_of_lt hks), ← hR_eq_sdiff k (le_of_lt hks)]; exact hxR
        have hSsum_take : Ssum k = (L.take k).toFinset.subsetSum := by
          dsimp [Ssum]; rw [hP_take k (le_of_lt hks)]
        rw [hSsum_take]
        exact hgreedy k hk hks (by rw [hlen]; exact hks) x hx'
      have hbd_le : (boundaryCard (Ssum k) x : ℝ) ≤ (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) :=
        Nat.cast_le.mpr hx_greedy
      have hRk_cast : ((R k).card : ℝ) = (S.card : ℝ) - (k : ℝ) := by
        rw [hR_card k (le_of_lt hks), Nat.cast_sub (le_of_lt hks)]
      have hcompl_le : ((R k).card : ℝ) ≤ ((Ssum k)ᶜ.card : ℝ) := Nat.cast_le.mpr hSsum_compl.2
      have hstep_min :
          min ((((Ssum k).card : ℝ) + 1) / 2) (((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) ≤
            min ((min ((Ssum k).card : ℝ) ((Ssum k)ᶜ.card : ℝ) + 1) / 2)
              ((((R k).card : ℝ) + 2) / 4) := by
        rw [show (((R k).card : ℝ) + 2) / 4 = ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4 by rw [hRk_cast]; ring]
        by_cases hle : (Ssum k).card ≤ (Ssum k)ᶜ.card
        · rw [min_eq_left (Nat.cast_le.mpr hle)]
        · rw [min_eq_right (Nat.cast_le.mpr (Nat.le_of_not_ge hle))]
          rw [min_eq_right (by linarith : ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4 ≤ (((Ssum k)ᶜ.card : ℝ) + 1) / 2)]
          exact min_le_right _ _
      have hmin_final :
          min ((((Ssum k).card : ℝ) + 1) / 2) (((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) ≤
            (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) :=
        le_trans hstep_min (le_trans hx_bd hbd_le)
      have hmono := olsonY_step_mono (c := ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) (ih (Nat.le_of_succ_le htq))
      rw [olsonY_succ S.card k hk]
      have hcard_cast : ((Ssum (k + 1)).card : ℝ) =
          ((Ssum k).card : ℝ) + (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) := by exact_mod_cast hSsum_succ
      linarith
  obtain ⟨Δ, hΔ_lt, hΔ_bound⟩ := olsonY_lower_bound hs
  refine ⟨a, q, Δ, haS, hq2, hqs, hΔ_lt,
    fun t ht htq => le_trans (hΔ_bound t ht (le_trans htq hqs)) (hgrowth t ht htq), ?_⟩
  intro hq_lt
  have hQ : Q := by
    by_contra hnQ
    simp only [q, hnQ, ↓reduceDIte] at hq_lt
    exact lt_irrefl S.card hq_lt
  have hq_spec := Nat.find_spec hQ
  have hq_eq : q = Nat.find hQ := by simp only [q, hQ, ↓reduceDIte]
  rw [← hq_eq] at hq_spec
  have hH_lt : Nat.card (H q) < 2 * min (Ssum q).card (Ssum q)ᶜ.card := hq_spec.2.2
  have hcompl : (Ssum q).card + (Ssum q)ᶜ.card = Fintype.card G := Finset.card_add_card_compl _
  have hlt_G : Nat.card (H q) < Fintype.card G := by
    have : 2 * min (Ssum q).card (Ssum q)ᶜ.card ≤ (Ssum q).card + (Ssum q)ᶜ.card := by omega
    omega
  refine ⟨fun htop => ?_, hH_lt⟩
  change H q = ⊤ at htop
  have htop_card : Nat.card (H q) = Fintype.card G := by
    rw [htop, AddSubgroup.card_top, Nat.card_eq_fintype_card]
  omega

/-- **Olson's quadratic subset-sum bound** (Olson 1975, Thm 3.2, zero-sum-free form):
for every nonempty zero-sum-free subset `S` of a finite abelian group `G`,
`|S.subsetSum| > 1 + |S|^2 / 9`.
Use to deduce `|S| < 3√|G|` or lower-bound distinct subset sums of zero-sum-free sets. -/
theorem card_subsetSum_gt_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (hzsf : IsZeroSumFree S) (hS : 1 ≤ S.card) :
    (1 : ℝ) + (S.card : ℝ) ^ 2 / 9 < (S.subsetSum.card : ℝ) := by
  classical
  suffices h : ∀ s : ℕ, ∀ S : Finset G, S.card = s → IsZeroSumFree S → 1 ≤ S.card →
      (1 : ℝ) + (S.card : ℝ) ^ 2 / 9 < (S.subsetSum.card : ℝ) from
    h S.card S rfl hzsf hS
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro S hScard hzsf hS1
    by_cases hs1 : s = 1
    · subst hs1
      rw [Finset.card_eq_one] at hScard
      rcases hScard with ⟨a₀, rfl⟩
      have ha₀ : a₀ ≠ 0 := by
        simpa using hzsf {a₀} (Finset.Subset.refl _) (Finset.singleton_nonempty a₀)
      have hsub : ({0, a₀} : Finset G) ⊆ ({a₀} : Finset G).subsetSum := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.zero_mem_subsetSum
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.subset_subsetSum (Finset.mem_singleton_self a₀)
      have hcard2 : 2 ≤ ({a₀} : Finset G).subsetSum.card :=
        calc 2 = ({0, a₀} : Finset G).card := (Finset.card_pair ha₀.symm).symm
          _ ≤ ({a₀} : Finset G).subsetSum.card := Finset.card_le_card hsub
      have hcardR : (2 : ℝ) ≤ (({a₀} : Finset G).subsetSum.card : ℝ) := by exact_mod_cast hcard2
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    · by_cases hs5 : s ≤ 5
      · obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hpair_sub : ({a₀, a₁} : Finset G) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact ha₀
          · exact (Finset.mem_singleton.mp hx1) ▸ ha₁
        have hcard4 : 4 ≤ S.subsetSum.card := by
          rw [← card_subsetSum_pair_of_zeroSumFree hzsf ha₀ ha₁ hne]
          exact Finset.card_le_card (Finset.subsetSum_mono hpair_sub)
        have hcardR : (4 : ℝ) ≤ (S.subsetSum.card : ℝ) := by exact_mod_cast hcard4
        have hScardR : (S.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : S.card ≤ 5)
        have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · have hs6 : 6 ≤ s := by omega
        let K := AddSubgroup.closure (S : Set G)
        let _ : Fintype K := Fintype.ofFinite K
        let S' : Finset K := S.attach.image (fun x => ⟨x.1, AddSubgroup.subset_closure x.2⟩)
        have hKinj : Function.Injective K.subtype := Subtype.val_injective
        have hS'_img : S'.image K.subtype = S := by
          ext y
          simp only [S', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨fun ⟨_, _, ⟨z, hz, hzx⟩, h⟩ => h ▸ hzx ▸ hz,
            fun hy => ⟨y, AddSubgroup.subset_closure hy, ⟨y, hy, rfl⟩, rfl⟩⟩
        have hS'_card : S'.card = s := by
          rw [← hScard, ← hS'_img, Finset.card_image_of_injective _ hKinj]
        have hS'_sum_card : S.subsetSum.card = S'.subsetSum.card := by
          rw [← hS'_img]; exact (subsetSum_image_hom K.subtype hKinj S').2
        have hzsf' : IsZeroSumFree S' := by
          intro T hT hTne hTsum
          apply hzsf (T.image K.subtype) (hS'_img ▸ Finset.image_subset_image hT) (hTne.image K.subtype)
          simp only [Finset.sum_image (fun _ _ _ _ h => hKinj h)]
          rw [← map_sum, hTsum, map_zero]
        have hgen' : AddSubgroup.closure (S' : Set K) = ⊤ := by
          rw [AddSubgroup.eq_top_iff']
          rintro ⟨g, hg⟩
          refine AddSubgroup.closure_induction
            (p := fun x hx => (⟨x, hx⟩ : K) ∈ AddSubgroup.closure (S' : Set K))
            (fun x hx => AddSubgroup.subset_closure (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)))
            (AddSubgroup.zero_mem _) (fun _ _ _ _ hx hy => AddSubgroup.add_mem _ hx hy)
            (fun _ _ hx => AddSubgroup.neg_mem _ hx) hg
        obtain ⟨a', q, Δ, ha'S, hq2, hqs', hΔ_lt, hgrowth, htail⟩ :=
          olson_greedy_growth S' (by omega) hgen' hzsf'
        have hqs : q ≤ s := hS'_card ▸ hqs'
        have ha'_surj : Finset.univ.image a' = S' := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · rintro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ha'S i
          · rw [Finset.card_image_of_injective _ a'.injective, Finset.card_univ, Fintype.card_fin]
        rw [hS'_card] at hΔ_lt
        have hScast : (S.card : ℝ) = (s : ℝ) := by exact_mod_cast hScard
        by_cases hq_eq : q = s
        · have hP_eq : (Finset.univ.filter (fun i : Fin S'.card => i.1 < s)).image a' = S' := by
            apply Finset.Subset.antisymm
            · rintro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact ha'S i
            · intro y hy; rw [← ha'_surj] at hy
              rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
              exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_card ▸ i.2⟩, rfl⟩
          have hbound := hgrowth s (by omega) (by omega)
          rw [hP_eq, hS'_card] at hbound
          rw [hS'_sum_card, hScast]
          have hsR : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
          nlinarith only [hbound, hΔ_lt, hsR]
        · obtain ⟨hHne, _⟩ := htail (by omega)
          let H' : AddSubgroup K := AddSubgroup.closure
            (((Finset.univ.filter (fun i : Fin S'.card => q ≤ i.1)).image a') : Set K)
          let J : Finset (Fin S'.card) := Finset.univ.filter (fun i => a' i ∉ H')
          have hJne : J.Nonempty := by
            by_contra hJempty
            rw [Finset.not_nonempty_iff_eq_empty] at hJempty
            have hall : ∀ i : Fin S'.card, a' i ∈ H' := fun i => by
              by_contra hi
              have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              rw [hJempty] at this; exact Finset.notMem_empty i this
            have hS'_sub : (S' : Set K) ⊆ H' := by
              intro y hy; rw [Finset.mem_coe, ← ha'_surj] at hy
              rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hall i
            exact hHne (eq_top_iff.mpr (by rw [← hgen', AddSubgroup.closure_le]; exact hS'_sub))
          let i_max := J.max' hJne
          have hx_notH : a' i_max ∉ H' := (Finset.mem_filter.mp (Finset.max'_mem J hJne)).2
          have hi_max_lt : i_max.1 < q := by
            by_contra hge; apply hx_notH; apply AddSubgroup.subset_closure
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_gt hge⟩, rfl⟩)
          let v : ℕ := i_max.1 + 1
          have hv1 : 1 ≤ v := by omega
          have hvq : v ≤ q := by omega
          have hvs : v < s := by omega
          let m : ℕ := s - v
          have hms : m < s := by omega
          have ha_tail_H : ∀ j : Fin S'.card, v ≤ j.1 → a' j ∈ H' := fun j hjv => by
            by_contra hjnot
            have hle := Finset.le_max' J j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjnot⟩)
            change j.1 ≤ i_max.1 at hle; omega
          let A_set : Finset K := (Finset.univ.filter (fun i : Fin S'.card => i.1 < v - 1)).image a'
          let x : K := a' i_max
          let T_tail : Finset K := (Finset.univ.filter (fun i : Fin S'.card => v ≤ i.1)).image a'
          let B_set : Finset K := insert x T_tail
          have hAB_disj : Disjoint A_set B_set := by
            rw [Finset.disjoint_left]; intro y hyA hyB
            rcases Finset.mem_image.mp hyA with ⟨i, hi, rfl⟩
            have hi' : i.1 < i_max.1 := by have := (Finset.mem_filter.mp hi).2; omega
            rcases Finset.mem_insert.mp hyB with hxy | hyT
            · have := a'.injective hxy; subst this; omega
            · rcases Finset.mem_image.mp hyT with ⟨j, hj, hij⟩
              have := a'.injective hij.symm; subst this
              have hj' : v ≤ i.1 := (Finset.mem_filter.mp hj).2; omega
          have hAB_eq : A_set ∪ B_set = S' := by
            rw [← ha'_surj]; ext y
            simp only [A_set, B_set, T_tail, x, Finset.mem_union, Finset.mem_insert,
              Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩) <;> [exact ⟨i, rfl⟩; exact ⟨i_max, rfl⟩; exact ⟨i, rfl⟩]
            · rintro ⟨i, rfl⟩
              rcases lt_trichotomy i.1 i_max.1 with hlt | heq | hgt
              · left; exact ⟨i, by omega, rfl⟩
              · right; left; exact congrArg a' (Fin.ext heq)
              · right; right; exact ⟨i, by omega, rfl⟩
          have hx_not_tail : x ∉ T_tail := by
            intro hxT; rcases Finset.mem_image.mp hxT with ⟨j, hj, hjx⟩
            have := a'.injective hjx; subst this
            have hj' : v ≤ i_max.1 := (Finset.mem_filter.mp hj).2; omega
          have hT_tail_card : T_tail.card = m := by
            rw [card_image_filter_ge a' v (by rw [hS'_card]; omega), hS'_card]
          have hT_sum_H : ∀ z ∈ T_tail.subsetSum, z ∈ H' := by
            intro z hz; rcases Finset.mem_subsetSum_iff.mp hz with ⟨U, hUT, rfl⟩
            refine AddSubgroup.sum_mem H' fun y hy => ?_
            rcases Finset.mem_image.mp (hUT hy) with ⟨j, hj, rfl⟩
            exact ha_tail_H j (Finset.mem_filter.mp hj).2
          have hB_disj : Disjoint T_tail.subsetSum (T_tail.subsetSum.image (· + x)) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases Finset.mem_image.mp hz2 with ⟨w, hw, rfl⟩
            apply hx_notH
            simpa [x] using H'.sub_mem (hT_sum_H _ hz1) (hT_sum_H w hw)
          have hB_card : B_set.subsetSum.card = 2 * T_tail.subsetSum.card := by
            dsimp [B_set]
            rw [(subsetSum_insert_of_notMem hx_not_tail).1,
              Finset.card_union_of_disjoint hB_disj,
              Finset.card_image_of_injective _ (add_left_injective x)]
            omega
          have hT_sub_S' : T_tail ⊆ S' := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact ha'S j
          have hT_img_sub : T_tail.image K.subtype ⊆ S :=
            hS'_img ▸ Finset.image_subset_image hT_sub_S'
          have hT_img_card : (T_tail.image K.subtype).card = m := by
            rw [Finset.card_image_of_injective _ hKinj, hT_tail_card]
          have hT_ih := ih m hms (T_tail.image K.subtype) hT_img_card
            (isZeroSumFree_subset hT_img_sub hzsf) (by omega)
          rw [(subsetSum_image_hom K.subtype hKinj T_tail).2, hT_img_card] at hT_ih
          have hB_bound : (2 : ℝ) + 2 * (m : ℝ) ^ 2 / 9 < (B_set.subsetSum.card : ℝ) := by
            have hBc : (B_set.subsetSum.card : ℝ) = 2 * (T_tail.subsetSum.card : ℝ) := by
              exact_mod_cast hB_card
            linarith
          rw [hS'_sum_card, hScast]
          by_cases hv_eq1 : v = 1
          · have hA_empty : A_set = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
              rcases Finset.mem_image.mp hy with ⟨i, hi, _⟩
              have := (Finset.mem_filter.mp hi).2; omega
            have hBS' : B_set = S' := by rw [← hAB_eq, hA_empty, Finset.empty_union]
            have hm_eq : (m : ℝ) = (s : ℝ) - 1 := by
              rw [show m = s - 1 by omega, Nat.cast_sub (by omega)]; norm_num
            rw [hBS', hm_eq] at hB_bound
            nlinarith only [hB_bound, sq_nonneg ((s : ℝ) - 2)]
          · by_cases hv_eq2 : v = 2
            · have hi0 : (0 : ℕ) < S'.card := by omega
              have hA_eq : A_set = {a' ⟨0, hi0⟩} := by
                ext y
                simp only [A_set, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  rw [hv_eq2] at hi
                  have : i.1 = 0 := by omega
                  exact congrArg a' (Fin.ext this)
                · rintro rfl
                  exact ⟨⟨0, hi0⟩, by simp [hv_eq2], rfl⟩
              have ha0_ne0 : a' ⟨0, hi0⟩ ≠ 0 := by
                simpa using hzsf' {a' ⟨0, hi0⟩} (Finset.singleton_subset_iff.mpr (ha'S _))
                  (Finset.singleton_nonempty _)
              have hA_card2 : 2 ≤ A_set.subsetSum.card := by
                rw [hA_eq]
                have hsub : ({0, a' ⟨0, hi0⟩} : Finset K) ⊆ ({a' ⟨0, hi0⟩} : Finset K).subsetSum := by
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                  · exact Finset.zero_mem_subsetSum
                  · rw [Finset.mem_singleton.mp hz1]
                    exact Finset.subset_subsetSum (Finset.mem_singleton_self _)
                calc 2 = ({0, a' ⟨0, hi0⟩} : Finset K).card := (Finset.card_pair ha0_ne0.symm).symm
                  _ ≤ ({a' ⟨0, hi0⟩} : Finset K).subsetSum.card := Finset.card_le_card hsub
              have hunion_le := card_subsetSum_union_ge_of_zeroSumFree hAB_disj (hAB_eq ▸ hzsf')
              rw [hAB_eq] at hunion_le
              have hBS'_R : (B_set.subsetSum.card : ℝ) + 1 ≤ (S'.subsetSum.card : ℝ) := by
                exact_mod_cast (by omega : B_set.subsetSum.card + 1 ≤ S'.subsetSum.card)
              have hm_eq : (m : ℝ) = (s : ℝ) - 2 := by
                rw [show m = s - 2 by omega, Nat.cast_sub (by omega)]; norm_num
              rw [hm_eq] at hB_bound
              nlinarith only [hB_bound, hBS'_R, sq_nonneg ((s : ℝ) - 4)]
            · have hv3 : 3 ≤ v := by omega
              have hA_growth := hgrowth (v - 1) (by omega) (by omega)
              have hS'cast : (S'.card : ℝ) = (s : ℝ) := by exact_mod_cast hS'_card
              simp only [hS'cast] at hA_growth
              change 4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) -
                  ((s : ℝ) - ((v - 1 : ℕ) : ℝ)) * ((s : ℝ) - ((v - 1 : ℕ) : ℝ) + 5)) / 8 - Δ ≤
                (A_set.subsetSum.card : ℝ) at hA_growth
              have hsv1 : (s : ℝ) - ((v - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
                rw [← Nat.cast_sub (by omega : v - 1 ≤ s), show s - (v - 1) = m + 1 by omega]
                push_cast; ring
              rw [hsv1] at hA_growth
              have hunion_le := card_subsetSum_union_ge_of_zeroSumFree hAB_disj (hAB_eq ▸ hzsf')
              rw [hAB_eq] at hunion_le
              have hunion_R :
                  (A_set.subsetSum.card : ℝ) + (B_set.subsetSum.card : ℝ) ≤
                    (S'.subsetSum.card : ℝ) + 1 := by exact_mod_cast hunion_le
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
              nlinarith only [hA_growth, hB_bound, hunion_R, hΔ_lt, hs0,
                sq_nonneg ((m : ℝ) - 9 / 2)]

/-- **Olson's zero-sum-free cardinality bound** (Olson 1975, Corollary 3.2.1):
every zero-sum-free subset `S` of a finite abelian group `G` satisfies `|S| < 3 * √|G|`.
Use to bound the size of subsets of finite abelian groups with no nonempty zero-sum subset. -/
theorem card_lt_three_mul_sqrt_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {S : Finset G} (hzsf : IsZeroSumFree S) :
    (S.card : ℝ) < 3 * Real.sqrt (Fintype.card G) := by
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
    positivity
  · have hgt := card_subsetSum_gt_of_zeroSumFree S hzsf (Nat.pos_of_ne_zero hS0)
    have hle : (S.subsetSum.card : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Finset.card_le_univ S.subsetSum
    have hsq : (S.card : ℝ) ^ 2 < 9 * (Fintype.card G : ℝ) := by linarith
    have hsqrt_sq : (3 * Real.sqrt (Fintype.card G)) ^ 2 = 9 * (Fintype.card G : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    have hrhs : 0 ≤ 3 * Real.sqrt (Fintype.card G) := by positivity
    have hlhs : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end AquiferMemo
