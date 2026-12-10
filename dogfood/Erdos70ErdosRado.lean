/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/70.lean (Apache-2.0):
`Erdos70.erdos_70.variants.erdos_rado`, the relation 𝔠 → (ω + n, 4)³₂ on the reals.
Proof plan following Erdős–Rado, "A partition calculus in set theory", Bull. AMS 62 (1956),
Theorem 31 (30), pp. 447–457 (PDF pages 21–31 of https://users.renyi.hu/~p_erdos/1956-02.pdf).

Colours: `red x y z` for `x < y < z` is the paper's `K₁` (the side of type ω + m), its negation
(blue) the paper's `K₀` (the side of size 4). Uncountable subsets of ℝ play the paper's sets of
size ℵ₁ (ℝ has no subset of type ω₁ or ω₁*). The proof:
1. Fix m ≥ max n 4. Finite Ramsey for triples gives n₀ with n₀ → (m red, 4 blue)³; choose
   p > (n₀ − 1)(1 + m + m(m − 1)/2).
2. Split ℝ at z₀ into two uncountable halves. Take p increasing blocks of type ω above z₀
   (a countable set C). If for every p-subset D of C only countably many x₀ < z₀ make every
   triple {x₀, x₁, x₂} (x₁, x₂ ∈ D) red, some z₁ < z₀ avoids all of them; colouring pairs of C
   by the colour of {z₁, x₁, x₂}, Theorem 23 (ω·p → (p, ω + m)²) gives a contradiction either
   way. So there are an uncountable A < z₀ and a p-set H ⊆ C with all {x₀, x₁, x₂} red
   (x₀ ∈ A; x₁, x₂ ∈ H).
3. Colour pairs x₀ < x₁ of A by `n₀ ≤ |V(x₀, x₁)|`, V(x₀, x₁) = {x₂ ∈ H : red x₀ x₁ x₂}.
   The relation (29)/(28) for uncountable sets gives an ω-sequence with |V| ≥ n₀ (Case 1: Ramsey
   for pairs and triples plus finite Ramsey inside V give a red set of type ω + m) or a set of
   type ω + m with |V| < n₀ (Case 2: counting in H gives a point x₂ ∈ H with all triples with
   x₂ blue, and a blue triple of the ω + m set completes a blue 4-set).

次: Work, section 4 (`exists_A_H`, `case_one`, `case_two`, `real_arrow`: Theorem 31 (30) for ℝ;
sections 1–3 are proved, section 2 lemmas are in `AquiferMemo.Uncountable`).
-/
import FormalConjectures.ErdosProblems.«70»
import AquiferMemo.Ramsey
import AquiferMemo.Uncountable

/-! The Erdős–Rado partition relation 𝔠 → (ω + n, 4)³₂ on the reals. -/

open Ordinal Cardinal
open scoped Classical

namespace Erdos70ErdosRado

/-! ## Homogeneous sets for ordered pair and triple colourings -/

/-- Every pair `x < y` of `T` satisfies `P x y`. -/
def PairHom {α : Type*} [LinearOrder α] (P : α → α → Prop) (T : Set α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → P x y

/-- Every triple `x < y < z` of `T` satisfies `c x y z`. -/
def TripleHom {α : Type*} [LinearOrder α] (c : α → α → α → Prop) (T : Set α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → c x y z

/-- `T` has order type `ω + m`: a strictly increasing sequence followed by `m` larger points. -/
def OmegaPlus (m : ℕ) (T : Set ℝ) : Prop :=
  ∃ f : ℕ → ℝ, ∃ g : Fin m → ℝ, StrictMono f ∧ StrictMono g ∧ (∀ i j, f i < g j) ∧
    T = Set.range f ∪ Set.range g

/-! ## Section 1: Ramsey's theorem (Erdős–Rado Theorems 1 and 2) -/

/-- Infinite Ramsey for pairs with finitely many colours: a colouring of the pairs `i < j` of `ℕ`
has an infinite (strictly increasing) subsequence on which it is constant. -/
lemma ramsey_pairs {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ i j, i < j → c (φ i) (φ j) = k :=
  AquiferMemo.ramsey_pairs_nat c

/-- Infinite Ramsey for triples with two colours: a colouring of the triples `i < j < k` of `ℕ`
has an infinite subsequence on which it is constant. -/
lemma ramsey_triples (c : ℕ → ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ i j k, i < j → j < k → c (φ i) (φ j) (φ k)) ∨
        (∀ i j k, i < j → j < k → ¬ c (φ i) (φ j) (φ k))) :=
  AquiferMemo.ramsey_triples_nat c

/-- `d` has no `a`-subset of `range N` all of whose triples are `true` and no `b`-subset all of
whose triples are not `true` (a bad colouring for finite Ramsey on `range N`). -/
def BadUpTo (a b N : ℕ) (d : ℕ → ℕ → ℕ → Bool) : Prop :=
  (¬ ∃ t ⊆ Finset.range N, t.card = a ∧ TripleHom (fun x y z => d x y z = true) (t : Set ℕ)) ∧
    ¬ ∃ t ⊆ Finset.range N, t.card = b ∧ TripleHom (fun x y z => ¬ d x y z = true) (t : Set ℕ)

/-- A bad colouring on `range M` is bad on `range N` for `N ≤ M`. -/
lemma badUpTo_mono {a b N M : ℕ} (h : N ≤ M) {d : ℕ → ℕ → ℕ → Bool} (hd : BadUpTo a b M d) :
    BadUpTo a b N d :=
  have hr : Finset.range N ⊆ Finset.range M := Finset.range_subset_range.mpr h
  ⟨fun ⟨t, ht, h1, h2⟩ => hd.1 ⟨t, ht.trans hr, h1, h2⟩,
    fun ⟨t, ht, h1, h2⟩ => hd.2 ⟨t, ht.trans hr, h1, h2⟩⟩

/-- Badness on `range N` depends only on the values on triples below `N`. -/
lemma badUpTo_congr {a b N : ℕ} {d d' : ℕ → ℕ → ℕ → Bool}
    (h : ∀ x < N, ∀ y < N, ∀ z < N, d x y z = d' x y z) (hd : BadUpTo a b N d) :
    BadUpTo a b N d' := by
  have key : ∀ t ⊆ Finset.range N, ∀ P : Bool → Prop,
      TripleHom (fun x y z => P (d' x y z)) (t : Set ℕ) →
        TripleHom (fun x y z => P (d x y z)) (t : Set ℕ) := by
    intro t ht P hP x hx y hy z hz hxy hyz
    rw [h x (Finset.mem_range.mp (ht hx)) y (Finset.mem_range.mp (ht hy))
      z (Finset.mem_range.mp (ht hz))]
    exact hP x hx y hy z hz hxy hyz
  exact ⟨fun ⟨t, ht, h1, h2⟩ => hd.1 ⟨t, ht, h1, key t ht (· = true) h2⟩,
    fun ⟨t, ht, h1, h2⟩ => hd.2 ⟨t, ht, h1, key t ht (¬ · = true) h2⟩⟩

/-- The bad colourings on `range N` form a closed set of `ℕ → ℕ → ℕ → Bool` (they depend on
finitely many coordinates); used for the compactness argument. -/
lemma isClosed_badUpTo (a b N : ℕ) : IsClosed {d : ℕ → ℕ → ℕ → Bool | BadUpTo a b N d} := by
  let r : (ℕ → ℕ → ℕ → Bool) → (Fin N → Fin N → Fin N → Bool) := fun d i j k => d i j k
  have hr : Continuous r := by fun_prop
  have : {d : ℕ → ℕ → ℕ → Bool | BadUpTo a b N d} = r ⁻¹' (r '' {d | BadUpTo a b N d}) := by
    refine (Set.subset_preimage_image _ _).antisymm ?_
    rintro d' ⟨d, hd, hdd⟩
    refine badUpTo_congr (fun x hx y hy z hz => ?_) hd
    exact congrFun (congrFun (congrFun hdd ⟨x, hx⟩) ⟨y, hy⟩) ⟨z, hz⟩
  rw [this]
  exact (isClosed_discrete _).preimage hr

/-- Transfer a bad colouring of an `(N+1)`-subset of a linear order to `range N`. -/
lemma exists_badUpTo {a b N : ℕ} {α : Type} [LinearOrder α] (s : Finset α)
    (hs : N + 1 ≤ s.card) (c : α → α → α → Prop)
    (h1 : ¬ ∃ t ⊆ s, t.card = a ∧ TripleHom c (t : Set α))
    (h2 : ¬ ∃ t ⊆ s, t.card = b ∧ TripleHom (fun x y z => ¬ c x y z) (t : Set α)) :
    ∃ d, BadUpTo a b N d := by
  let f : ℕ → α := fun i => s.orderEmbOfFin rfl ⟨min i (s.card - 1), by omega⟩
  have hf : StrictMonoOn f (Set.Iio s.card) := by
    intro i hi j hj hij
    apply (s.orderEmbOfFin rfl).strictMono
    simp only [Set.mem_Iio] at hi hj
    rw [Fin.mk_lt_mk]
    omega
  have hfs : ∀ i, f i ∈ s := fun i => s.orderEmbOfFin_mem rfl _
  have transfer : ∀ (P : α → α → α → Prop) (Q : ℕ → ℕ → ℕ → Prop),
      (∀ i j k, Q i j k → P (f i) (f j) (f k)) → ∀ t ⊆ Finset.range N,
        TripleHom Q (t : Set ℕ) → t.image f ⊆ s ∧ (t.image f).card = t.card ∧
          TripleHom P ((t.image f : Finset α) : Set α) := by
    intro P Q hPQ t ht hQ
    have htn : (t : Set ℕ) ⊆ Set.Iio s.card := fun i hi => by
      have := Finset.mem_range.mp (ht hi)
      simp only [Set.mem_Iio]; omega
    refine ⟨Finset.image_subset_iff.mpr fun i _ => hfs i,
      Finset.card_image_of_injOn (hf.injOn.mono htn), ?_⟩
    intro x hx y hy z hz hxy hyz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨k, hk, rfl⟩ := hz
    exact hPQ i j k (hQ i hi j hj k hk ((hf.lt_iff_lt (htn hi) (htn hj)).mp hxy)
      ((hf.lt_iff_lt (htn hj) (htn hk)).mp hyz))
  refine ⟨fun i j k => decide (c (f i) (f j) (f k)), ?_, ?_⟩
  · rintro ⟨t, ht, hcard, hhom⟩
    obtain ⟨hsub, hc, hP⟩ := transfer c _ (fun i j k h => by simpa using h) t ht hhom
    exact h1 ⟨_, hsub, hc.trans hcard, hP⟩
  · rintro ⟨t, ht, hcard, hhom⟩
    obtain ⟨hsub, hc, hP⟩ := transfer (fun x y z => ¬ c x y z) _
      (fun i j k h => by simpa using h) t ht hhom
    exact h2 ⟨_, hsub, hc.trans hcard, hP⟩

/-- The first `n` terms of an increasing sequence on which `P` holds for all triples form an
`n`-set inside `range (φ n)` homogeneous for `P`. -/
lemma tripleHom_image_range {P : ℕ → ℕ → ℕ → Prop} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ∀ i j k, i < j → j < k → P (φ i) (φ j) (φ k)) (n : ℕ) :
    (Finset.range n).image φ ⊆ Finset.range (φ n) ∧ ((Finset.range n).image φ).card = n ∧
      TripleHom P (((Finset.range n).image φ : Finset ℕ) : Set ℕ) := by
  refine ⟨Finset.image_subset_iff.mpr fun i hi =>
      Finset.mem_range.mpr (hφ (Finset.mem_range.mp hi)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ.injective, Finset.card_range]
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    obtain ⟨k, -, rfl⟩ := hz
    exact h i j k (hφ.lt_iff_lt.mp hxy) (hφ.lt_iff_lt.mp hyz)

/-- Finite Ramsey for triples with two colours: for all `a b` there is `N` such that every
two-colouring of the triples of an `N`-element subset of a linear order has an `a`-subset of
the first colour or a `b`-subset of the second. -/
lemma finite_ramsey_triples (a b : ℕ) :
    ∃ N : ℕ, ∀ {α : Type} [LinearOrder α] (s : Finset α), N ≤ s.card →
      ∀ c : α → α → α → Prop,
        (∃ t ⊆ s, t.card = a ∧ TripleHom c (t : Set α)) ∨
          (∃ t ⊆ s, t.card = b ∧ TripleHom (fun x y z => ¬ c x y z) (t : Set α)) := by
  by_contra hcon
  have hbad : ∀ N, ∃ d, BadUpTo a b N d := by
    intro N
    by_contra hN
    apply hcon
    refine ⟨N + 1, fun {α} _ s hs c => ?_⟩
    by_contra h
    rw [not_or] at h
    exact hN (exists_badUpTo s hs c h.1 h.2)
  obtain ⟨d, hd⟩ : (⋂ N, {d : ℕ → ℕ → ℕ → Bool | BadUpTo a b N d}).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun N d hd => badUpTo_mono (Nat.le_succ N) hd) hbad (isClosed_badUpTo a b 0).isCompact
      (isClosed_badUpTo a b)
  rw [Set.mem_iInter] at hd
  obtain ⟨φ, hφ, h | h⟩ := ramsey_triples (fun i j k => d i j k = true)
  · obtain ⟨h1, h2, h3⟩ := tripleHom_image_range (P := fun i j k => d i j k = true) hφ h a
    exact (hd (φ a)).1 ⟨_, h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := tripleHom_image_range (P := fun i j k => ¬ d i j k = true) hφ h b
    exact (hd (φ b)).2 ⟨_, h1, h2, h3⟩

/-! ## Section 2: uncountable sets of reals (Erdős–Rado Lemma 1 and (29)) -/

/-- Lemma 1 for ℝ: an uncountable set of reals is split by some `z` into two uncountable parts. -/
lemma exists_split {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ z : ℝ, ¬ (A ∩ Set.Iio z).Countable ∧ ¬ (A ∩ Set.Ioi z).Countable :=
  AquiferMemo.exists_split_uncountable_real hA

/-- An uncountable set of reals contains `ω` increasing uncountable blocks. -/
lemma exists_blocks {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ B : ℕ → Set ℝ, (∀ i, B i ⊆ A ∧ ¬ (B i).Countable) ∧
      ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y :=
  AquiferMemo.exists_blocks_uncountable_real hA

/-- An uncountable set of reals contains a strictly increasing sequence. -/
lemma exists_strictMono {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ i, f i ∈ A :=
  AquiferMemo.exists_strictMono_uncountable_real hA

/-- Choosing one point from each of increasing uncountable blocks while avoiding a countable set
`E` and, for each earlier point `x`, a countable set `U x`: there is an increasing sequence in the
blocks outside `E` whose later terms avoid `U` of the earlier ones. -/
lemma exists_seq_avoid (Bl : ℕ → Set ℝ) (hBl : ∀ i, ¬ (Bl i).Countable)
    (hord : ∀ i j, i < j → ∀ x ∈ Bl i, ∀ y ∈ Bl j, x < y) (E : Set ℝ) (hE : E.Countable)
    (U : ℝ → Set ℝ) (hU : ∀ i, ∀ x ∈ Bl i, (U x).Countable) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ n, ∃ i, f n ∈ Bl i) ∧ (∀ n, f n ∉ E) ∧
      ∀ i j, i < j → f j ∉ U (f i) :=
  AquiferMemo.exists_seq_avoid_blocks_real Bl hBl hord E hE U hU

/-- The relation (29) (with γ = ω + m), equivalently (28) with β = ω, for uncountable sets of
reals: for a pair relation `P`, an uncountable `A` contains an increasing sequence all of whose
pairs satisfy `P`, or a set of type `ω + m` none of whose pairs does. -/
lemma uncountable_arrow (m : ℕ) {A : Set ℝ} (hA : ¬ A.Countable) (P : ℝ → ℝ → Prop) :
    (∃ f : ℕ → ℝ, StrictMono f ∧ (∀ i, f i ∈ A) ∧ ∀ i j, i < j → P (f i) (f j)) ∨
      (∃ T ⊆ A, OmegaPlus m T ∧ PairHom (fun x y => ¬ P x y) T) := by
  by_cases h : ∃ B ⊆ A, ¬ B.Countable ∧ ∀ x ∈ B, {y ∈ B | x < y ∧ P x y}.Countable
  · -- (33): blocks below and above a split point, then choose avoiding the `P`-partners
    right
    obtain ⟨B, hBA, hB, hcnt⟩ := h
    obtain ⟨z, hz1, hz2⟩ := exists_split hB
    obtain ⟨L, hL, hLord⟩ := exists_blocks hz1
    obtain ⟨H, hH, hHord⟩ := exists_blocks hz2
    let U : ℝ → Set ℝ := fun x => {y ∈ B | x < y ∧ P x y}
    obtain ⟨f, hf, hfL, -, hfU⟩ := exists_seq_avoid L (fun i => (hL i).2) hLord ∅
      Set.countable_empty U (fun i x hx => hcnt x ((hL i).1 hx).1)
    have hE : (⋃ n, U (f n)).Countable := Set.countable_iUnion fun n => by
      obtain ⟨i, hi⟩ := hfL n
      exact hcnt _ ((hL i).1 hi).1
    obtain ⟨g, hg, hgH, hgE, hgU⟩ := exists_seq_avoid H (fun i => (hH i).2) hHord _ hE U
      (fun i x hx => hcnt x ((hH i).1 hx).1)
    have hfB : ∀ n, f n ∈ B ∧ f n < z := fun n => by
      obtain ⟨i, hi⟩ := hfL n
      exact (hL i).1 hi
    have hgB : ∀ n, g n ∈ B ∧ z < g n := fun n => by
      obtain ⟨i, hi⟩ := hgH n
      exact (hH i).1 hi
    have hfg : ∀ i j, f i < g j := fun i j => (hfB i).2.trans (hgB j).2
    refine ⟨Set.range f ∪ Set.range (fun j : Fin m => g j), ?_,
      ⟨f, fun j => g j, hf, fun a b hab => hg hab, fun i j => hfg i j, rfl⟩, ?_⟩
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hBA (hfB i).1
      · exact hBA (hgB j).1
    · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y (⟨j, rfl⟩ | ⟨j, rfl⟩) hxy hP
      · exact hfU i j (hf.lt_iff_lt.mp hxy) ⟨(hfB j).1, hxy, hP⟩
      · exact hgE j (Set.mem_iUnion.mpr ⟨i, (hgB j).1, hxy, hP⟩)
      · exact absurd hxy (hfg j i).not_gt
      · exact hgU i j (hg.lt_iff_lt.mp hxy) ⟨(hgB j).1, hxy, hP⟩
  · -- otherwise a greedy increasing `P`-sequence
    left
    push_neg at h
    choose! x hxB hxU using h
    let nxt : Set ℝ → Set ℝ := fun C => {y ∈ C | x C < y ∧ P (x C) y}
    let R : ℕ → Set ℝ := fun n => nxt^[n] A
    have hRs : ∀ n, R (n + 1) = nxt (R n) := fun n => Function.iterate_succ_apply' nxt n A
    have hR : ∀ n, R n ⊆ A ∧ ¬ (R n).Countable := by
      intro n
      induction n with
      | zero => exact ⟨subset_rfl, hA⟩
      | succ n ih =>
        rw [hRs]
        exact ⟨(Set.sep_subset _ _).trans ih.1, hxU _ ih.1 ih.2⟩
    have hanti : Antitone R := antitone_nat_of_succ_le fun n => by
      rw [hRs]; exact Set.sep_subset _ _
    have hmem : ∀ n, x (R n) ∈ R n := fun n => hxB _ (hR n).1 (hR n).2
    have key : ∀ i j, i < j → x (R i) < x (R j) ∧ P (x (R i)) (x (R j)) := by
      intro i j hij
      have := hanti hij (hmem j)
      rw [hRs] at this
      exact this.2
    exact ⟨fun n => x (R n), strictMono_nat_of_lt_succ fun n => (key n (n + 1) n.lt_succ_self).1,
      fun n => (hR n).1 (hmem n), fun i j hij => (key i j hij).2⟩

/-! ## Section 3: Theorem 23 (11), ω·p → (p, ω + m)² -/

/-- Theorem 23 (11) on `p` increasing blocks of type `ω`: a pair relation `P` on their union has
a `p`-set all of whose pairs satisfy `P`, or a set of type `ω + m` none of whose pairs does. -/
lemma blocks_arrow (p m : ℕ) (f : Fin p → ℕ → ℝ) (hmono : ∀ v, StrictMono (f v))
    (hord : ∀ v w, v < w → ∀ i j, f v i < f w j) (P : ℝ → ℝ → Prop) :
    (∃ s : Finset ℝ, s.card = p ∧ (↑s ⊆ ⋃ v, Set.range (f v)) ∧ PairHom P (s : Set ℝ)) ∨
      (∃ T ⊆ ⋃ v, Set.range (f v), OmegaPlus m T ∧ PairHom (fun x y => ¬ P x y) T) := by
  -- Ramsey on the columns: for `i < j` record `P` inside each block and `P (f v j) (f w i)`
  let c : ℕ → ℕ → (Fin p → Bool) × (Fin p → Fin p → Bool) := fun i j =>
    (fun v => decide (P (f v i) (f v j)), fun v w => decide (P (f v j) (f w i)))
  obtain ⟨φ, hφ, k, hk⟩ := ramsey_pairs c
  have hS : ∀ v i j, i < j → (k.1 v = true ↔ P (f v (φ i)) (f v (φ j))) := fun v i j hij => by
    rw [← hk i j hij]; simp [c]
  have hR : ∀ v w i j, i < j → (k.2 v w = true ↔ P (f v (φ j)) (f w (φ i))) :=
    fun v w i j hij => by rw [← hk i j hij]; simp [c]
  have hmemU : ∀ v n, f v n ∈ ⋃ v, Set.range (f v) := fun v n => Set.mem_iUnion.mpr ⟨v, n, rfl⟩
  by_cases h1 : ∃ v, k.1 v = true
  · -- a block is a clique: its first `p` points
    obtain ⟨v, hv⟩ := h1
    left
    have hinj : Function.Injective (fun i => f v (φ i)) := ((hmono v).comp hφ).injective
    refine ⟨(Finset.range p).image (fun i => f v (φ i)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hmemU v _
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (hS v i j (((hmono v).comp hφ).lt_iff_lt.mp hxy)).mp hv
  push_neg at h1
  have hS' : ∀ v i j, i < j → ¬ P (f v (φ i)) (f v (φ j)) := fun v i j hij hP =>
    absurd ((hS v i j hij).mpr hP) (by simp [h1 v])
  by_cases h2 : ∃ v w, v < w ∧ k.2 v w = false
  · -- the tail of block `v` and the first `m` points of block `w`
    obtain ⟨v, w, hvw, hk2⟩ := h2
    right
    have hR' : ∀ i j, i < j → ¬ P (f v (φ j)) (f w (φ i)) := fun i j hij hP =>
      absurd ((hR v w i j hij).mpr hP) (by simp [hk2])
    let F : ℕ → ℝ := fun n => f v (φ (n + m))
    let G : Fin m → ℝ := fun j => f w (φ j)
    have hF : StrictMono F := fun a b hab => (hmono v) (hφ (by omega))
    have hG : StrictMono G := fun a b hab => (hmono w) (hφ hab)
    have hFG : ∀ i j, F i < G j := fun i j => hord v w hvw _ _
    refine ⟨Set.range F ∪ Set.range G, ?_, ⟨F, G, hF, hG, hFG, rfl⟩, ?_⟩
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hmemU v _
      · exact hmemU w _
    · rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩) y (⟨b, rfl⟩ | ⟨b, rfl⟩) hxy
      · exact hS' v _ _ (by have := hF.lt_iff_lt.mp hxy; omega)
      · exact hR' b (a + m) (by have := b.2; omega)
      · exact absurd hxy (hFG b a).not_gt
      · exact hS' w _ _ (hG.lt_iff_lt.mp hxy)
  · -- all cross pairs with the larger index below are in `P`: the anti-diagonal is a clique
    push_neg at h2
    left
    let g : Fin p → ℝ := fun v => f v (φ v.rev)
    have hg : StrictMono g := fun v w hvw => hord v w hvw _ _
    refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
    · intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
      exact hmemU v _
    · intro x hx y hy hxy
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hvw : v < w := hg.lt_iff_lt.mp hxy
      have hrev : (w.rev : ℕ) < v.rev := Fin.rev_lt_rev.mpr hvw
      have := h2 v w hvw
      exact (hR v w _ _ hrev).mp (by simpa using this)

/-! ## Section 4: Theorem 31 (30) for ℝ -/

/-- No four reals have all their triples blue. -/
def NoBlueFour (red : ℝ → ℝ → ℝ → Prop) : Prop :=
  ¬ ∃ s : Finset ℝ, s.card = 4 ∧ TripleHom (fun x y z => ¬ red x y z) (s : Set ℝ)

/-- Step 2 (p. 455): without a red set of type `ω + m` and a blue 4-set, there are an uncountable
`A` and a `p`-set `H` above it with every triple `x₀ ∈ A`, `x₁ < x₂ ∈ H` red. -/
lemma exists_A_H (m p : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red)
    (hred : ¬ ∃ T, OmegaPlus m T ∧ TripleHom red T) :
    ∃ A : Set ℝ, ¬ A.Countable ∧ ∃ H : Finset ℝ, H.card = p ∧
      (∀ a ∈ A, ∀ h ∈ H, a < h) ∧
      ∀ x₀ ∈ A, ∀ x₁ ∈ H, ∀ x₂ ∈ H, x₁ < x₂ → red x₀ x₁ x₂ := by
  sorry

/-- Case 1 (p. 455): an increasing sequence in `A` whose pairs each have at least `N` red
completions in `H`, where `N → (m red, 4 blue)³`, yields a red set of type `ω + m`. -/
lemma case_one (m N : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red)
    (hN : ∀ s : Finset ℝ, N ≤ s.card →
      (∃ t ⊆ s, t.card = m ∧ TripleHom red (t : Set ℝ)) ∨
        (∃ t ⊆ s, t.card = 4 ∧ TripleHom (fun x y z => ¬ red x y z) (t : Set ℝ)))
    (H : Finset ℝ) (f : ℕ → ℝ) (hf : StrictMono f) (hfH : ∀ i, ∀ h ∈ H, f i < h)
    (hAH : ∀ i, ∀ x₁ ∈ H, ∀ x₂ ∈ H, x₁ < x₂ → red (f i) x₁ x₂)
    (hV : ∀ i j, i < j → N ≤ (H.filter (fun x₂ => red (f i) (f j) x₂)).card) :
    ∃ T, OmegaPlus m T ∧ TripleHom red T := by
  sorry

/-- Case 2 (pp. 456–457): a set of type `ω + m` below `H` whose pairs each have fewer than `N`
red completions in `H`, with `|H| > (N − 1)(1 + m + m(m − 1)/2)`, yields a blue 4-set unless it
is red. -/
lemma case_two (m N : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red)
    (hred : ¬ ∃ T, OmegaPlus m T ∧ TripleHom red T)
    (H : Finset ℝ) (hH : (N - 1) * (1 + m + m * (m - 1) / 2) < H.card)
    (T : Set ℝ) (hT : OmegaPlus m T) (hTH : ∀ x ∈ T, ∀ h ∈ H, x < h)
    (hV : ∀ x₀ ∈ T, ∀ x₁ ∈ T, x₀ < x₁ → (H.filter (fun x₂ => red x₀ x₁ x₂)).card < N) :
    False := by
  sorry

/-- Theorem 31 (30) for ℝ: for `m ≥ 4`, a red/blue colouring of the triples of reals without a
blue 4-set has a red set of type `ω + m`. -/
lemma real_arrow (m : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red) :
    ∃ T, OmegaPlus m T ∧ TripleHom red T := by
  sorry

/-! ## Section 5: the formal-conjectures statement -/

/-- A set of type `ω + m` contains the range of an order embedding of `ω + n` for `n ≤ m`. -/
lemma omegaPlus_embedding {n m : ℕ} (hnm : n ≤ m) {T : Set ℝ} (hT : OmegaPlus m T) :
    ∃ e : (ω + n : Ordinal.{0}).ToType ↪o ℝ, Set.range e ⊆ T := by
  sorry

theorem erdos_rado (n : ℕ) (hn : 2 ≤ n) : Erdos70.RealCardinalRamsey3 (ω + n) 4 := by
  sorry

end Erdos70ErdosRado
