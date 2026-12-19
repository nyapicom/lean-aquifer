/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/111.lean (Apache-2.0):
`Erdos111.erdos_111.variants.upper_bound_existence` (Erdős–Hajnal–Szemerédi [EHS82]):
There exists a graph `G` with `G.chromaticCardinal = ℵ_ 1` such that
`(fun n : ℕ => (Erdos111.hG G n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))`.

Proof plan (pure ZFC, no CH):
1. Let `Ω₁ := (Cardinal.ord (ℵ_ 1)).ToType` (cardinality `ℵ₁`, every countable subset bounded
   strictly above), `Idx := ℕ → Option (Option Ω₁)` well-ordered by `WellOrderingRel`, and
   `X := Idx → Ω₁` ordered lexicographically by `ltX`.
2. Let `V := { p : X × X // ltX p.1 p.2 }`, `piVal ⟨(f, g), h⟩ := g (firstDiff h) : Ω₁`, and
   define `shiftSubgraph : SimpleGraph V` with edges `(x, y) ~ (y, z)` whenever `piVal ≠ piVal`.
3. Section 1 (`chromaticCardinal = ℵ_ 1`):
   - `piVal : V → Ω₁` is a proper coloring by definition, so `chromaticCardinal ≤ ℵ_ 1`.
   - If `c : shiftSubgraph.Coloring ℕ`, define `Φ : X → Idx` recording for each `(x, n)` whether
     `F x n := { piVal (x, y) | x < y ∧ c (x, y) = n }` is empty, a singleton `{α}`, or has ≥ 2
     elements. On any fiber `Φ x = Φ y` with `ltX x y`, `F y (c (x, y)) = {piVal (x, y)}`, so
     `piVal` takes only countably many values on each fiber `Φ⁻¹(i)`. Diagonalizing along
     `WellOrderingRel` via `WellFounded.fix` yields `f* : X` with `i₀ := Φ f*` whose fiber hits
     all of `Ω₁` at coordinate `i₀` while agreeing with `f*` below `i₀`, contradicting the strict
     upper bound `β i₀` on the countable image at `i₀`.
4. Section 2 (`hG shiftSubgraph n = O(n^(3/2))`):
   - General lemma for any subgraph of a 2-shift graph (injective `proj : V → α × α` with
     `G.Adj u v → (proj u).2 = (proj v).1 ∨ (proj v).2 = (proj u).1`): for any `S : Finset V` of
     size `n` and threshold `t > 0`, let `A` be endpoints of degree `≥ t` (`t * A.card ≤ 2 * n`).
     Keeping only edges between `V₁⁻ = {a ∉ A, b ∈ A}` and `V₁⁺ = {a ∈ A, b ∉ A}` yields a
     bipartite spanning subgraph missing at most `t * n + 2 * A.card * n` edges.
   - Setting `t = Nat.sqrt n + 1` gives `hG shiftSubgraph n ≤ 6 * n^(3/2)` for all `n ≥ 1`.
-/
import FormalConjectures.ErdosProblems.«111»

/-!
# Erdős Problem 111 (`variants.upper_bound_existence`)

Constructs in ZFC a spanning subgraph of a lexicographic 2-shift graph with exact chromatic
cardinal `ℵ₁` and bipartite distance `hG G n = O(n^(3/2))`.
-/

open scoped Cardinal

namespace Erdos111UpperBound

/-- A type of cardinality `ℵ₁`, well-ordered so that every initial segment is countable. -/
abbrev Ω₁ : Type := (Cardinal.ord (ℵ_ 1)).ToType

/-- Fiber signature index type encoding empty / singleton / multi sets of `Ω₁`-colors per `n : ℕ`. -/
abbrev Idx : Type := ℕ → Option (Option Ω₁)

/-- Base vertex labels: functions `Idx → Ω₁`. -/
abbrev X : Type := Idx → Ω₁

/-- Strict lexicographic order on `X = Idx → Ω₁` along `WellOrderingRel` on `Idx`. -/
def ltX (f g : X) : Prop :=
  ∃ i : Idx, (∀ j : Idx, WellOrderingRel j i → f j = g j) ∧ f i < g i

/-- Vertex set of the 2-shift graph on `(X, ltX)`. -/
abbrev V : Type := { p : X × X // ltX p.1 p.2 }

/-- Value of the larger function at the first differing coordinate: serves as an `Ω₁`-coloring. -/
noncomputable def piVal (v : V) : Ω₁ :=
  v.1.2 (Classical.choose v.2)

/-- Spanning subgraph of the 2-shift graph keeping only edges whose endpoints have distinct `piVal`. -/
def shiftSubgraph : SimpleGraph V where
  Adj u v := (u.1.2 = v.1.1 ∨ v.1.2 = u.1.1) ∧ piVal u ≠ piVal v
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

/- ### Section 1: Exact chromatic cardinal `ℵ₁` -/

/-- Every countable subset of `Ω₁` has a strict upper bound in `Ω₁`. -/
lemma omega1_exists_strict_upper_bound (B : Set Ω₁) (hB : B.Countable) :
    ∃ β : Ω₁, ∀ γ ∈ B, γ < β := by
  have hsucc : Order.succ ℵ₀ = ℵ_ 1 := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  have hIic : ∀ γ : Ω₁, (Set.Iic γ).Countable := by
    intro γ
    have hlt : Cardinal.mk ↑(Set.Iio γ) < ℵ_ 1 := by
      simpa only [Cardinal.mk_ord_toType] using
        Cardinal.mk_Iio_lt γ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    have hcntIio : (Set.Iio γ).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable]
      exact Order.lt_succ_iff.mp (hsucc.symm ▸ hlt)
    have heq : Set.Iic γ = insert γ (Set.Iio γ) := by
      ext x
      simp [le_iff_eq_or_lt]
    rw [heq]
    exact hcntIio.insert γ
  have hU : (⋃ γ ∈ B, Set.Iic γ).Countable := hB.biUnion (fun γ _ => hIic γ)
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set Ω₁).Countable := hU.mono (fun β _ => by
    obtain ⟨γ, hγB, hβγ⟩ := h β
    exact Set.mem_biUnion hγB hβγ)
  have hcnt : Countable Ω₁ := Set.countable_univ_iff.mp huniv
  have hle : Cardinal.mk Ω₁ ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_ord_toType] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-- On any pair `f₁, f₂ : X` agreeing below `i` with `f₁ i < f₂ i`, `piVal` evaluates to `f₂ i`. -/
lemma piVal_eq_of_first_diff {f₁ f₂ : X} {i : Idx}
    (hagree : ∀ j : Idx, WellOrderingRel j i → f₁ j = f₂ j) (hlt : f₁ i < f₂ i) :
    piVal ⟨(f₁, f₂), ⟨i, hagree, hlt⟩⟩ = f₂ i := by
  unfold piVal
  set k := Classical.choose (⟨i, hagree, hlt⟩ : ltX f₁ f₂)
  have hk := Classical.choose_spec (⟨i, hagree, hlt⟩ : ltX f₁ f₂)
  have hki : k = i := by
    rcases trichotomous_of WellOrderingRel k i with hlt' | heq | hgt'
    · exact absurd (hagree k hlt') (ne_of_lt hk.2)
    · exact heq
    · exact absurd (hk.1 i hgt') (ne_of_lt hlt)
  rw [hki]

/-- `shiftSubgraph` has chromatic cardinal at most `ℵ₁`, witnessed by `piVal`. -/
lemma shiftSubgraph_chromaticCardinal_le :
    shiftSubgraph.chromaticCardinal ≤ ℵ_ 1 := by
  have hc : shiftSubgraph.Coloring Ω₁ := SimpleGraph.Coloring.mk piVal (fun h => h.2)
  exact csInf_le (OrderBot.bddBelow _) ⟨Ω₁, Cardinal.mk_ord_toType (ℵ_ 1), ⟨hc⟩⟩

/-- `shiftSubgraph` admits no countable (`ℕ`) proper coloring. -/
lemma shiftSubgraph_not_countable_colorable :
    ¬ Nonempty (shiftSubgraph.Coloring ℕ) := by
  classical
  rintro ⟨c⟩
  let F : X → ℕ → Set Ω₁ := fun x n =>
    { α | ∃ (y : X) (h : ltX x y), c ⟨(x, y), h⟩ = n ∧ piVal ⟨(x, y), h⟩ = α }
  let Φ : X → Idx := fun x n =>
    if _ : F x n = ∅ then none
    else if h1 : ∃ α : Ω₁, F x n = {α} then some (some (Classical.choose h1))
    else some none
  have hfiber : ∀ {x y : X} (hlt : ltX x y), Φ x = Φ y →
      ∃ n : ℕ, Φ x n = some (some (piVal ⟨(x, y), hlt⟩)) := by
    intro x y hlt hΦ
    let n := c ⟨(x, y), hlt⟩
    use n
    have hmem : piVal ⟨(x, y), hlt⟩ ∈ F x n := ⟨y, hlt, rfl, rfl⟩
    have hFxne : F x n ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_, hmem⟩
    have hFyne : F y n ≠ ∅ := by
      intro hFy
      have h1 : Φ x n = Φ y n := congrFun hΦ n
      simp only [Φ, hFxne, hFy, ↓reduceDIte] at h1
      split_ifs at h1
    have hFy_eq : F y n = {piVal ⟨(x, y), hlt⟩} := by
      ext γ
      constructor
      · rintro ⟨z, hyz, hcz, hpi⟩
        by_contra hne
        have hadj : shiftSubgraph.Adj ⟨(x, y), hlt⟩ ⟨(y, z), hyz⟩ :=
          ⟨Or.inl rfl, fun heq => hne (hpi ▸ heq.symm)⟩
        exact c.valid hadj (by simpa [n] using hcz.symm)
      · intro hγ
        rcases Set.nonempty_iff_ne_empty.mpr hFyne with ⟨γ₀, hγ₀⟩
        have hγ₀_eq : γ₀ = piVal ⟨(x, y), hlt⟩ := by
          rcases hγ₀ with ⟨z, hyz, hcz, hpi⟩
          by_contra hne
          have hadj : shiftSubgraph.Adj ⟨(x, y), hlt⟩ ⟨(y, z), hyz⟩ :=
            ⟨Or.inl rfl, fun heq => hne (hpi ▸ heq.symm)⟩
          exact c.valid hadj (by simpa [n] using hcz.symm)
        rwa [Set.mem_singleton_iff.mp hγ, ← hγ₀_eq]
    have hΦy : Φ y n = some (some (piVal ⟨(x, y), hlt⟩)) := by
      have hex : ∃ α : Ω₁, F y n = {α} := ⟨piVal ⟨(x, y), hlt⟩, hFy_eq⟩
      simp only [Φ, hFyne, hex, ↓reduceDIte]
      have hspec : F y n = {Classical.choose hex} := Classical.choose_spec hex
      have heq : ({Classical.choose hex} : Set Ω₁) = {piVal ⟨(x, y), hlt⟩} :=
        hspec.symm.trans hFy_eq
      rw [Set.singleton_eq_singleton_iff.mp heq]
    rw [congrFun hΦ n, hΦy]
  let B : Idx → Set Ω₁ := fun i => { α | ∃ n : ℕ, i n = some (some α) }
  have hB_cnt : ∀ i : Idx, (B i).Countable := by
    intro i
    have heq : B i = ⋃ n : ℕ, { α : Ω₁ | i n = some (some α) } := by
      ext α; simp [B]
    rw [heq]
    refine Set.countable_iUnion (fun n => Set.Subsingleton.countable ?_)
    intro α₁ hα₁ α₂ hα₂
    have h12 : (some (some α₁) : Option (Option Ω₁)) = some (some α₂) := hα₁.symm.trans hα₂
    exact Option.some.inj (Option.some.inj h12)
  have hβ_ex : ∀ i : Idx, ∃ β : Ω₁, ∀ γ ∈ B i, γ < β :=
    fun i => omega1_exists_strict_upper_bound (B i) (hB_cnt i)
  let β : Idx → Ω₁ := fun i => Classical.choose (hβ_ex i)
  have hβ_spec : ∀ i γ, γ ∈ B i → γ < β i := fun i => Classical.choose_spec (hβ_ex i)
  obtain ⟨α₀, _⟩ := omega1_exists_strict_upper_bound ∅ Set.countable_empty
  let wf : WellFounded (WellOrderingRel : Idx → Idx → Prop) :=
    (WellOrderingRel.isWellOrder (α := Idx)).wf
  let S : (i : Idx) → (∀ j : Idx, WellOrderingRel j i → Ω₁) → Set Ω₁ :=
    fun i prev =>
      { α | ∃ f : X, Φ f = i ∧ (∀ j (h : WellOrderingRel j i), f j = prev j h) ∧ f i = α }
  let step : (i : Idx) → (∀ j : Idx, WellOrderingRel j i → Ω₁) → Ω₁ :=
    fun i prev => if h : ∃ α : Ω₁, α ∉ S i prev then Classical.choose h else α₀
  let fStar : X := wf.fix step
  let i₀ : Idx := Φ fStar
  have hfStar_mem : fStar i₀ ∈ S i₀ (fun j _ => fStar j) :=
    ⟨fStar, rfl, fun _ _ => rfl, rfl⟩
  have hS_univ : ∀ α : Ω₁, α ∈ S i₀ (fun j _ => fStar j) := by
    by_contra hnot
    push Not at hnot
    have heq : fStar i₀ = step i₀ (fun j _ => fStar j) := wf.fix_eq step i₀
    have hnotmem : fStar i₀ ∉ S i₀ (fun j _ => fStar j) := by
      rw [heq]
      simp only [step, hnot, ↓reduceDIte]
      exact Classical.choose_spec hnot
    exact hnotmem hfStar_mem
  obtain ⟨α₂, hα₂⟩ := omega1_exists_strict_upper_bound {β i₀} (Set.countable_singleton _)
  have hlt_β : β i₀ < α₂ := hα₂ (β i₀) rfl
  obtain ⟨f₁, hΦ₁, hagree₁, hf₁⟩ := hS_univ (β i₀)
  obtain ⟨f₂, hΦ₂, hagree₂, hf₂⟩ := hS_univ α₂
  have hagree : ∀ j : Idx, WellOrderingRel j i₀ → f₁ j = f₂ j :=
    fun j hj => (hagree₁ j hj).trans (hagree₂ j hj).symm
  have hlt_coord : f₁ i₀ < f₂ i₀ := by rw [hf₁, hf₂]; exact hlt_β
  have hlt_f : ltX f₁ f₂ := ⟨i₀, hagree, hlt_coord⟩
  have hpi : piVal ⟨(f₁, f₂), hlt_f⟩ = α₂ := by
    rw [piVal_eq_of_first_diff hagree hlt_coord, hf₂]
  obtain ⟨n, hn⟩ := hfiber hlt_f (hΦ₁.trans hΦ₂.symm)
  have hmemB : α₂ ∈ B i₀ := ⟨n, by rwa [← hΦ₁, ← hpi]⟩
  exact lt_asymm hlt_β (hβ_spec i₀ α₂ hmemB)

/-- `shiftSubgraph` has exact chromatic cardinal `ℵ₁`. -/
lemma shiftSubgraph_chromaticCardinal_eq :
    shiftSubgraph.chromaticCardinal = ℵ_ 1 := by
  refine le_antisymm shiftSubgraph_chromaticCardinal_le ?_
  have hne : {κ | ∃ C, ∃ (_ : Cardinal.mk C = κ), Nonempty (shiftSubgraph.Coloring C)}.Nonempty :=
    ⟨ℵ_ 1, Ω₁, Cardinal.mk_ord_toType (ℵ_ 1),
      ⟨SimpleGraph.Coloring.mk piVal (fun h => h.2)⟩⟩
  refine le_csInf hne ?_
  rintro κ ⟨C, rfl, ⟨c⟩⟩
  have hsucc : Order.succ ℵ₀ = ℵ_ 1 := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]
  rw [← hsucc, Order.succ_le_iff]
  by_contra hle
  have hcnt : Countable C := Cardinal.mk_le_aleph0_iff.mp (not_lt.mp hle)
  obtain ⟨e, he⟩ := exists_injective_nat C
  exact shiftSubgraph_not_countable_colorable
    ⟨SimpleGraph.Coloring.mk (fun v => e (c v)) (fun h => he.ne (c.valid h))⟩

/- ### Section 2: Bipartite distance bound `hG shiftSubgraph n = O(n^(3/2))` -/

/-- Any subgraph of a 2-shift graph on an `n`-element vertex set can be made bipartite by deleting
at most `t * n + 2 * (2 * n / t) * n` edges, for any threshold `t > 0`. -/
lemma bipartiteDistance_le_of_shift_proj {α : Type*} {W : Type*} (G : SimpleGraph W)
    (proj : W → α × α) (hinj : Function.Injective proj)
    (hadj : ∀ u v : W, G.Adj u v → (proj u).2 = (proj v).1 ∨ (proj v).2 = (proj u).1)
    {S : Set W} (hS : S.Finite) {t : ℕ} (ht : 0 < t) :
    Erdos111.bipartiteDistance (G.induce S) ≤
      t * S.ncard + 2 * (2 * S.ncard / t) * S.ncard := by
  classical
  let F : Finset W := hS.toFinset
  have hFcard : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  rw [← hFcard]
  let n := F.card
  let X_S : Finset α := F.image (fun v => (proj v).1) ∪ F.image (fun v => (proj v).2)
  let d_in : α → ℕ := fun x => (F.filter (fun v => (proj v).2 = x)).card
  let d_out : α → ℕ := fun x => (F.filter (fun v => (proj v).1 = x)).card
  let deg : α → ℕ := fun x => d_in x + d_out x
  have hd_in_sum : ∑ x ∈ X_S, d_in x = n := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
  have hd_out_sum : ∑ x ∈ X_S, d_out x = n := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
  have hdeg_sum : ∑ x ∈ X_S, deg x = 2 * n := by
    simp only [deg, Finset.sum_add_distrib, hd_in_sum, hd_out_sum]
    ring
  let A : Finset α := X_S.filter (fun x => t ≤ deg x)
  have hA_card : A.card ≤ 2 * n / t := by
    rw [Nat.le_div_iff_mul_le ht]
    calc
      A.card * t = ∑ _ ∈ A, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ A, deg x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ X_S, deg x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * n := hdeg_sum
  let isV1Minus : W → Prop := fun u => (proj u).1 ∉ A ∧ (proj u).2 ∈ A
  let isV1Plus : W → Prop := fun u => (proj u).1 ∈ A ∧ (proj u).2 ∉ A
  let H : SimpleGraph S := {
    Adj := fun u v => (G.induce S).Adj u v ∧
      (isV1Minus u.1 ∧ isV1Plus v.1 ∨ isV1Plus u.1 ∧ isV1Minus v.1)
    symm := ⟨fun _ _ ⟨h1, h2⟩ =>
      ⟨h1.symm, h2.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => (G.induce S).loopless.irrefl _ h1⟩
  }
  have hH_le : H ≤ G.induce S := fun _ _ h => h.1
  have hH_bip : H.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u : S => if isV1Minus u.1 then (0 : Fin 2) else 1) ?_⟩
    intro u v ⟨_, huv⟩
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hnv : ¬ isV1Minus v.1 := fun h => h.1 hv.1
      simp [hu, hnv]
    · have hnu : ¬ isV1Minus u.1 := fun h => h.1 hu.1
      simp [hnu, hv]
  have hdist_le : Erdos111.bipartiteDistance (G.induce S) ≤ ((G.induce S).edgeSet \ H.edgeSet).ncard :=
    csInf_le (OrderBot.bddBelow _) ⟨H, hH_le, hH_bip, rfl⟩
  let Bad : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ ¬ (isV1Minus p.1 ∧ isV1Plus p.2))
  let edgeMap : W × W → Sym2 W := fun p => s(p.1, p.2)
  have hsubset_img :
      Sym2.map (Subtype.val : S → W) '' ((G.induce S).edgeSet \ H.edgeSet) ⊆
        edgeMap '' (Bad : Set (W × W)) := by
    rintro e' ⟨e, ⟨heG, heH⟩, rfl⟩
    induction e using Sym2.ind with
    | h u v =>
      have hGuv : G.Adj u.1 v.1 := heG
      have hnot : ¬ (isV1Minus u.1 ∧ isV1Plus v.1 ∨ isV1Plus u.1 ∧ isV1Minus v.1) :=
        fun h => heH ⟨hGuv, h⟩
      have huF : u.1 ∈ F := hS.mem_toFinset.mpr u.2
      have hvF : v.1 ∈ F := hS.mem_toFinset.mpr v.2
      rcases hadj u.1 v.1 hGuv with huv | hvu
      · refine ⟨(u.1, v.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huF, hvF⟩, huv, fun h => hnot (Or.inl h)⟩), ?_⟩
        rfl
      · refine ⟨(v.1, u.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvF, huF⟩, hvu, fun h => hnot (Or.inr ⟨h.2, h.1⟩)⟩), ?_⟩
        simp [edgeMap, Sym2.eq_swap]
  have hncard_le_Bad : ((G.induce S).edgeSet \ H.edgeSet).ncard ≤ Bad.card := by
    calc
      ((G.induce S).edgeSet \ H.edgeSet).ncard
        = (Sym2.map (Subtype.val : S → W) '' ((G.induce S).edgeSet \ H.edgeSet)).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ (edgeMap '' (Bad : Set (W × W))).ncard :=
          Set.ncard_le_ncard hsubset_img (Bad.finite_toSet.image edgeMap)
      _ ≤ (Bad : Set (W × W)).ncard := Set.ncard_image_le Bad.finite_toSet
      _ = Bad.card := Set.ncard_coe_finset Bad
  let Bad₁ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.1).2 ∉ A)
  let Bad₂ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.1).1 ∈ A)
  let Bad₃ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.2).2 ∈ A)
  have hBad_sub : Bad ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hmid, hnot⟩
    by_cases h1 : (proj p.1).2 ∉ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h1⟩))
    · by_cases h2 : (proj p.1).1 ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h2⟩))
      · by_cases h3 : (proj p.2).2 ∈ A
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h3⟩)
        · exfalso
          apply hnot
          refine ⟨⟨h2, not_not.mp h1⟩, ⟨?_, h3⟩⟩
          rw [← hmid]
          exact not_not.mp h1
  have hBad₁_le : Bad₁.card ≤ t * n := by
    have hfib : Bad₁.card = ∑ x ∈ X_S, (Bad₁.filter (fun p => (proj p.1).2 = x)).card := by
      refine Finset.card_eq_sum_card_fiberwise (fun p hp => ?_)
      simp only [Finset.mem_coe, Bad₁, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp.1.1)
    rw [hfib]
    calc
      ∑ x ∈ X_S, (Bad₁.filter (fun p => (proj p.1).2 = x)).card
        ≤ ∑ x ∈ X_S, t * d_out x := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          by_cases hxA : x ∈ A
          · have hempty : Bad₁.filter (fun p => (proj p.1).2 = x) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p hp hp2
              simp only [Bad₁, Finset.mem_filter] at hp
              exact hp.2.2 (hp2 ▸ hxA)
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          · have hdeg_lt : deg x < t := by
              by_contra hge
              exact hxA (Finset.mem_filter.mpr ⟨hx, not_lt.mp hge⟩)
            have hdin_le : d_in x ≤ t := le_trans (Nat.le_add_right _ _) hdeg_lt.le
            have hsub : Bad₁.filter (fun p => (proj p.1).2 = x) ⊆
                F.filter (fun u => (proj u).2 = x) ×ˢ F.filter (fun v => (proj v).1 = x) := by
              intro p hp
              simp only [Finset.mem_filter, Bad₁, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.1.1, hp.2⟩, ⟨hp.1.1.2, hp.1.2.1.symm.trans hp.2⟩⟩
            calc
              (Bad₁.filter (fun p => (proj p.1).2 = x)).card
                ≤ (F.filter (fun u => (proj u).2 = x) ×ˢ
                    F.filter (fun v => (proj v).1 = x)).card := Finset.card_le_card hsub
              _ = d_in x * d_out x := Finset.card_product _ _
              _ ≤ t * d_out x := Nat.mul_le_mul_right _ hdin_le
      _ = t * ∑ x ∈ X_S, d_out x := (Finset.mul_sum X_S d_out t).symm
      _ = t * n := by rw [hd_out_sum]
  have hBad₂_le : Bad₂.card ≤ A.card * n := by
    let f₂ : W × W → α × W := fun p => ((proj p.1).1, p.2)
    have hmap : Set.MapsTo f₂ ↑Bad₂ ↑(A ×ˢ F) := by
      intro p hp
      simp only [Finset.mem_coe, Bad₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.2.2, hp.1.2⟩
    have hinj₂ : Set.InjOn f₂ ↑Bad₂ := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Bad₂, Finset.mem_filter] at hp hq
      dsimp only [f₂] at hpq
      have h1 : (proj p.1).1 = (proj q.1).1 := (Prod.ext_iff.mp hpq).1
      have h2 : p.2 = q.2 := (Prod.ext_iff.mp hpq).2
      have hmid : (proj p.1).2 = (proj q.1).2 := by
        rw [hp.2.1, h2, ← hq.2.1]
      have hp1 : p.1 = q.1 := hinj (Prod.ext h1 hmid)
      exact Prod.ext hp1 h2
    calc
      Bad₂.card ≤ (A ×ˢ F).card := Finset.card_le_card_of_injOn f₂ hmap hinj₂
      _ = A.card * n := Finset.card_product A F
  have hBad₃_le : Bad₃.card ≤ n * A.card := by
    let f₃ : W × W → W × α := fun p => (p.1, (proj p.2).2)
    have hmap : Set.MapsTo f₃ ↑Bad₃ ↑(F ×ˢ A) := by
      intro p hp
      simp only [Finset.mem_coe, Bad₃, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.2.2⟩
    have hinj₃ : Set.InjOn f₃ ↑Bad₃ := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Bad₃, Finset.mem_filter] at hp hq
      dsimp only [f₃] at hpq
      have h1 : p.1 = q.1 := (Prod.ext_iff.mp hpq).1
      have h2 : (proj p.2).2 = (proj q.2).2 := (Prod.ext_iff.mp hpq).2
      have hmid : (proj p.2).1 = (proj q.2).1 := by
        rw [← hp.2.1, h1, hq.2.1]
      have hp2 : p.2 = q.2 := hinj (Prod.ext hmid h2)
      exact Prod.ext h1 hp2
    calc
      Bad₃.card ≤ (F ×ˢ A).card := Finset.card_le_card_of_injOn f₃ hmap hinj₃
      _ = n * A.card := Finset.card_product F A
  calc
    Erdos111.bipartiteDistance (G.induce S)
      ≤ ((G.induce S).edgeSet \ H.edgeSet).ncard := hdist_le
    _ ≤ Bad.card := hncard_le_Bad
    _ ≤ (Bad₁ ∪ Bad₂ ∪ Bad₃).card := Finset.card_le_card hBad_sub
    _ ≤ Bad₁.card + Bad₂.card + Bad₃.card := by
        have h123 := Finset.card_union_le (Bad₁ ∪ Bad₂) Bad₃
        have h12 := Finset.card_union_le Bad₁ Bad₂
        omega
    _ ≤ t * n + A.card * n + n * A.card := by omega
    _ = t * n + 2 * A.card * n := by ring
    _ ≤ t * n + 2 * (2 * n / t) * n := by
        gcongr

/-- Explicit natural-number upper bound on `Erdos111.hG shiftSubgraph n` for `n ≥ 1`. -/
lemma hG_shiftSubgraph_le_nat {n : ℕ} (hn : 1 ≤ n) :
    Erdos111.hG shiftSubgraph n ≤
      (Nat.sqrt n + 1) * n + 2 * (2 * n / (Nat.sqrt n + 1)) * n := by
  unfold Erdos111.hG
  refine csSup_le' ?_
  rintro k ⟨S, hS_card, rfl⟩
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hle := bipartiteDistance_le_of_shift_proj shiftSubgraph
    (fun v : V => v.1) Subtype.val_injective (fun _ _ h => h.1) hSfin (Nat.succ_pos (Nat.sqrt n))
  simpa [hS_card] using hle

/-- Asymptotic `O(n^(3/2))` upper bound on `Erdos111.hG shiftSubgraph`. -/
lemma hG_shiftSubgraph_isBigO :
    (fun n : ℕ => (Erdos111.hG shiftSubgraph n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have ht_gt : Real.sqrt n < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) :=
      Nat.lt_of_succ_le (Nat.succ_le_succ_sqrt n)
    rw [Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast hlt
  have ht_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
    push_cast
    have hle : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have hnat : (Erdos111.hG shiftSubgraph n : ℝ) ≤
      ((Nat.sqrt n + 1 : ℕ) : ℝ) * n + 2 * ((2 * n / (Nat.sqrt n + 1) : ℕ) : ℝ) * n := by
    exact_mod_cast hG_shiftSubgraph_le_nat hn
  have hdiv : ((2 * n / (Nat.sqrt n + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : ((2 * n / (Nat.sqrt n + 1) : ℕ) : ℝ) ≤
        (2 * n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 * n) (Nat.sqrt n + 1)
    have h2 : (2 * n : ℝ) / ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ (2 * n : ℝ) / Real.sqrt n := by
      gcongr
    have h3 : (2 * n : ℝ) / Real.sqrt n = 2 * Real.sqrt n := by
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      field_simp
      linarith
    linarith
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_one_add' hn_pos.le (by norm_num), Real.sqrt_eq_rpow]
  have hnorm1 : ‖(Erdos111.hG shiftSubgraph n : ℝ)‖ = (Erdos111.hG shiftSubgraph n : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  have hnorm2 : ‖(n : ℝ) ^ (3 / 2 : ℝ)‖ = (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)
  rw [hnorm1, hnorm2, hrpow]
  have hmul1 : ((Nat.sqrt n + 1 : ℕ) : ℝ) * n ≤ 2 * Real.sqrt n * n := by gcongr
  have hmul2 : 2 * ((2 * n / (Nat.sqrt n + 1) : ℕ) : ℝ) * n ≤ 2 * (2 * Real.sqrt n) * n := by gcongr
  linarith

/-- Statement from formal-conjectures (`Erdos111.erdos_111.variants.upper_bound_existence`):
there exists a graph `G` with `G.chromaticCardinal = ℵ₁` and `hG G n = O(n^(3/2))`. -/
theorem erdos_111_upper_bound_existence :
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      (fun n : ℕ => (Erdos111.hG G n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ⟨V, shiftSubgraph, shiftSubgraph_chromaticCardinal_eq, hG_shiftSubgraph_isBigO⟩

end Erdos111UpperBound
