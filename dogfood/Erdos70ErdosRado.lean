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

Done: verify L1 (2026-12-10). Next: Palomar submission.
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

/-- Four increasing reals all of whose four triples are blue contradict `NoBlueFour`. -/
lemma blue_four {red : ℝ → ℝ → ℝ → Prop} (hblue : NoBlueFour red) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (h1 : ¬ red a b c) (h2 : ¬ red a b d)
    (h3 : ¬ red a c d) (h4 : ¬ red b c d) : False := by
  apply hblue
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · have hac := hab.trans hbc
    have had := hac.trans hcd
    have hbd := hbc.trans hcd
    simp [Finset.card_insert_of_notMem, hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne]
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      first | assumption | (exfalso; linarith)

/-- Step 2 (p. 455): without a red set of type `ω + m` and a blue 4-set, there are an uncountable
`A` and a `p`-set `H` above it with every triple `x₀ ∈ A`, `x₁ < x₂ ∈ H` red. -/
lemma exists_A_H (m p : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red)
    (hred : ¬ ∃ T, OmegaPlus m T ∧ TripleHom red T) :
    ∃ A : Set ℝ, ¬ A.Countable ∧ ∃ H : Finset ℝ, H.card = p ∧
      (∀ a ∈ A, ∀ h ∈ H, a < h) ∧
      ∀ x₀ ∈ A, ∀ x₁ ∈ H, ∀ x₂ ∈ H, x₁ < x₂ → red x₀ x₁ x₂ := by
  obtain ⟨z₀, hlo, hhi⟩ := exists_split (A := Set.univ) Set.not_countable_univ
  obtain ⟨B, hB, hBord⟩ := exists_blocks hhi
  choose s hs hsB using fun i => exists_strictMono (hB i).2
  let f : Fin p → ℕ → ℝ := fun v => s v
  have hfz : ∀ v n, z₀ < f v n := fun v n => ((hB v).1 (hsB v n)).2
  have hord : ∀ v w, v < w → ∀ i j, f v i < f w j := fun v w hvw i j =>
    hBord v w hvw _ (hsB v i) _ (hsB w j)
  let C := ⋃ v, Set.range (f v)
  have hC : C.Countable := Set.countable_iUnion fun v => Set.countable_range _
  have hCz : ∀ x ∈ C, z₀ < x := by
    intro x hx
    obtain ⟨v, n, rfl⟩ := Set.mem_iUnion.mp hx
    exact hfz v n
  let X : Finset ℝ → Set ℝ := fun D =>
    {x₀ | x₀ < z₀ ∧ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ < x₂ → red x₀ x₁ x₂}
  by_cases hX : ∃ D : Finset ℝ, ↑D ⊆ C ∧ D.card = p ∧ ¬ (X D).Countable
  · obtain ⟨D, hDC, hDp, hXD⟩ := hX
    exact ⟨X D, hXD, D, hDp, fun a ha h hh => ha.1.trans (hCz h (hDC hh)), fun x₀ hx₀ => hx₀.2⟩
  push_neg at hX
  let 𝒟 : Set (Finset ℝ) := {D | ↑D ⊆ C ∧ D.card = p}
  have h𝒟 : 𝒟.Countable := by
    refine ((Set.countable_ofPred_finite_subset hC).preimage Finset.coe_injective).mono ?_
    intro D hD
    exact ⟨D.finite_toSet, hD.1⟩
  have hE : (⋃ D ∈ 𝒟, X D).Countable := h𝒟.biUnion fun D hD => hX D hD.1 hD.2
  obtain ⟨z₁, hz₁, hz₁E⟩ := Set.not_subset.mp fun h => hlo (hE.mono h)
  have hz₁z : z₁ < z₀ := hz₁.2
  rcases blocks_arrow p m f (fun v => hs v) hord (fun x y => red z₁ x y) with
    ⟨D, hDp, hDC, hD⟩ | ⟨T, hTC, hT, hTb⟩
  · exact absurd (Set.mem_iUnion₂.mpr ⟨D, ⟨hDC, hDp⟩,
      (⟨hz₁z, fun x₁ h₁ x₂ h₂ h => hD x₁ h₁ x₂ h₂ h⟩ : z₁ ∈ X D)⟩) hz₁E
  · exfalso
    have hnot : ¬ TripleHom red T := fun h => hred ⟨T, hT, h⟩
    unfold TripleHom at hnot
    push_neg at hnot
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, habc⟩ := hnot
    exact blue_four hblue (hz₁z.trans (hCz a (hTC ha))) hab hbc (hTb _ ha _ hb hab)
      (hTb _ ha _ hc (hab.trans hbc)) (hTb _ hb _ hc hbc) habc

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
  have ht : ∀ i j, i < j → ∃ t ⊆ H.filter (fun x₂ => red (f i) (f j) x₂),
      t.card = m ∧ TripleHom red (t : Set ℝ) := by
    intro i j hij
    rcases hN _ (hV i j hij) with h | ⟨t, -, ht4, htb⟩
    · exact h
    · exact absurd ⟨t, ht4, htb⟩ hblue
  choose! t htV htm htr using ht
  let c : ℕ → ℕ → {s // s ∈ H.powerset} := fun i j =>
    ⟨t i j ∩ H, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  obtain ⟨φ, hφ, t₀, ht₀⟩ := ramsey_pairs c
  have htH : ∀ i j, i < j → t i j ⊆ H := fun i j hij =>
    (htV i j hij).trans (Finset.filter_subset _ _)
  have ht₀eq : ∀ i j, i < j → t (φ i) (φ j) = t₀.1 := fun i j hij => by
    rw [← ht₀ i j hij]
    exact (Finset.inter_eq_left.mpr (htH _ _ (hφ hij))).symm
  have h01 : (0 : ℕ) < 1 := one_pos
  have hsm : t₀.1.card = m := by rw [← ht₀eq 0 1 h01]; exact htm _ _ (hφ h01)
  have hsr : TripleHom red (t₀.1 : Set ℝ) := by rw [← ht₀eq 0 1 h01]; exact htr _ _ (hφ h01)
  have hsH : t₀.1 ⊆ H := by rw [← ht₀eq 0 1 h01]; exact htH _ _ (hφ h01)
  have hsV : ∀ i j, i < j → ∀ x ∈ t₀.1, red (f (φ i)) (f (φ j)) x := fun i j hij x hx => by
    rw [← ht₀eq i j hij] at hx
    exact (Finset.mem_filter.mp (htV _ _ (hφ hij) hx)).2
  obtain ⟨ψ, hψ, hr | hb⟩ := ramsey_triples (fun i j k => red (f (φ i)) (f (φ j)) (f (φ k)))
  · let F : ℕ → ℝ := fun n => f (φ (ψ n))
    have hF : StrictMono F := hf.comp (hφ.comp hψ)
    let g := t₀.1.orderEmbOfFin hsm
    have hgs : ∀ k, g k ∈ t₀.1 := fun k => t₀.1.orderEmbOfFin_mem hsm k
    have hFg : ∀ i k, F i < g k := fun i k => hfH _ _ (hsH (hgs k))
    refine ⟨Set.range F ∪ Set.range g, ⟨F, g, hF, g.strictMono, hFg, rfl⟩, ?_⟩
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y (⟨j, rfl⟩ | ⟨j, rfl⟩) z (⟨k, rfl⟩ | ⟨k, rfl⟩) hxy hyz
    · exact hr _ _ _ (hF.lt_iff_lt.mp hxy) (hF.lt_iff_lt.mp hyz)
    · exact hsV _ _ (hψ (hF.lt_iff_lt.mp hxy)) _ (hgs k)
    · exact absurd hyz (hFg k j).not_gt
    · exact hAH _ _ (hsH (hgs j)) _ (hsH (hgs k)) hyz
    · exact absurd hxy (hFg j i).not_gt
    · exact absurd hxy (hFg j i).not_gt
    · exact absurd hyz (hFg k j).not_gt
    · exact hsr _ (hgs i) _ (hgs j) _ (hgs k) hxy hyz
  · have hF : StrictMono (fun n => f (φ (ψ n))) := hf.comp (hφ.comp hψ)
    exact (blue_four hblue (hF (by norm_num : (0 : ℕ) < 1)) (hF (by norm_num : (1 : ℕ) < 2))
      (hF (by norm_num : (2 : ℕ) < 3)) (hb 0 1 2 (by norm_num) (by norm_num))
      (hb 0 1 3 (by norm_num) (by norm_num)) (hb 0 2 3 (by norm_num) (by norm_num))
      (hb 1 2 3 (by norm_num) (by norm_num))).elim

/-- Case 2 (pp. 456–457): a set of type `ω + m` below `H` whose pairs each have fewer than `N`
red completions in `H`, with `|H| > (N − 1)(1 + m + m(m − 1)/2)`, yields a blue 4-set unless it
is red. -/
lemma case_two (m N : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red)
    (hred : ¬ ∃ T, OmegaPlus m T ∧ TripleHom red T)
    (H : Finset ℝ) (hH : (N - 1) * (1 + m + m * (m - 1) / 2) < H.card)
    (T : Set ℝ) (hT : OmegaPlus m T) (hTH : ∀ x ∈ T, ∀ h ∈ H, x < h)
    (hV : ∀ x₀ ∈ T, ∀ x₁ ∈ T, x₀ < x₁ → (H.filter (fun x₂ => red x₀ x₁ x₂)).card < N) :
    False := by
  obtain ⟨f, g, hf, hg, hfg, rfl⟩ := hT
  let V : ℝ → ℝ → Finset ℝ := fun x₀ x₁ => H.filter (fun x₂ => red x₀ x₁ x₂)
  have hVH : ∀ x₀ x₁, V x₀ x₁ ∈ H.powerset := fun x₀ x₁ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  -- Ramsey: `V` constant on pairs of the sequence, and on (sequence point, `g k`) for each `k`
  let c : ℕ → ℕ → {s // s ∈ H.powerset} × (Fin m → {s // s ∈ H.powerset}) := fun i j =>
    (⟨V (f i) (f j), hVH _ _⟩, fun k => ⟨V (f i) (g k), hVH _ _⟩)
  obtain ⟨φ, hφ, col, hcol⟩ := ramsey_pairs c
  have hfT : ∀ i, f i ∈ Set.range f ∪ Set.range g := fun i => Or.inl ⟨i, rfl⟩
  have hgT : ∀ k, g k ∈ Set.range f ∪ Set.range g := fun k => Or.inr ⟨k, rfl⟩
  have hV0 : ∀ i j, i < j → V (f (φ i)) (f (φ j)) = col.1.1 := fun i j hij => by
    rw [← hcol i j hij]
  have hVk : ∀ i k, V (f (φ i)) (g k) = (col.2 k).1 := fun i k => by
    rw [← hcol i (i + 1) (Nat.lt_succ_self i)]
  -- the red completions of pairs of `g`
  let U : Finset (Fin m) → Finset ℝ := fun s =>
    H.filter (fun x₂ => ∀ a ∈ s, ∀ b ∈ s, a < b → red (g a) (g b) x₂)
  let W : Finset ℝ := col.1.1 ∪ (Finset.univ.biUnion fun k => (col.2 k).1) ∪
    (Finset.univ.powersetCard 2).biUnion U
  have h01 : (0 : ℕ) < 1 := one_pos
  have hcard1 : col.1.1.card ≤ N - 1 := by
    have := hV _ (hfT (φ 0)) _ (hfT (φ 1)) (hf (hφ h01))
    rw [← hV0 0 1 h01]
    exact Nat.le_sub_one_of_lt this
  have hcard2 : (Finset.univ.biUnion fun k => (col.2 k).1).card ≤ m * (N - 1) := by
    have := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m))
      (fun k => (col.2 k).1) (N - 1) (fun k _ => by
        have := hV _ (hfT (φ 0)) _ (hgT k) (hfg _ _)
        rw [← hVk 0 k]
        exact Nat.le_sub_one_of_lt this)
    simpa using this
  have hcard3 : ((Finset.univ.powersetCard 2).biUnion U).card ≤ m * (m - 1) / 2 * (N - 1) := by
    have := Finset.card_biUnion_le_card_mul ((Finset.univ : Finset (Fin m)).powersetCard 2) U
      (N - 1) (fun s hs => by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases hxy.lt_or_gt with h | h
        · have hsub : U {x, y} ⊆ V (g x) (g y) := fun z hz => by
            simp only [U, Finset.mem_filter] at hz
            exact Finset.mem_filter.mpr ⟨hz.1, hz.2 x (by simp) y (by simp) h⟩
          exact (Finset.card_le_card hsub).trans
            (Nat.le_sub_one_of_lt (hV _ (hgT x) _ (hgT y) (hg h)))
        · have hsub : U {x, y} ⊆ V (g y) (g x) := fun z hz => by
            simp only [U, Finset.mem_filter] at hz
            exact Finset.mem_filter.mpr ⟨hz.1, hz.2 y (by simp) x (by simp) h⟩
          exact (Finset.card_le_card hsub).trans
            (Nat.le_sub_one_of_lt (hV _ (hgT y) _ (hgT x) (hg h))))
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_two_right] at this
  have hW : W.card < H.card := by
    have e1 : W.card ≤ (col.1.1 ∪ Finset.univ.biUnion fun k => (col.2 k).1).card +
        ((Finset.univ.powersetCard 2).biUnion U).card := Finset.card_union_le _ _
    have e2 := Finset.card_union_le col.1.1 (Finset.univ.biUnion fun k => (col.2 k).1)
    have e3 : (N - 1) + m * (N - 1) + m * (m - 1) / 2 * (N - 1) =
        (N - 1) * (1 + m + m * (m - 1) / 2) := by ring
    omega
  obtain ⟨x₂, hx₂H, hx₂W⟩ : ∃ x₂ ∈ H, x₂ ∉ W := by
    by_contra h
    push_neg at h
    exact absurd (Finset.card_le_card h) (not_le.mpr hW)
  -- `x₂` is blue with every pair of the thinned set
  have hx₂ : ∀ a ∈ Set.range (f ∘ φ) ∪ Set.range g, ∀ b ∈ Set.range (f ∘ φ) ∪ Set.range g,
      a < b → ¬ red a b x₂ := by
    rintro a (⟨i, rfl⟩ | ⟨k, rfl⟩) b (⟨j, rfl⟩ | ⟨l, rfl⟩) hab hr <;> apply hx₂W
    · have hij : i < j := (hf.comp hφ).lt_iff_lt.mp hab
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [← hV0 i j hij]
      exact Finset.mem_filter.mpr ⟨hx₂H, hr⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, ?_⟩))
      rw [← hVk i l]
      exact Finset.mem_filter.mpr ⟨hx₂H, hr⟩
    · exact absurd hab (hfg _ _).not_gt
    · have hkl : k < l := hg.lt_iff_lt.mp hab
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨{k, l}, ?_, ?_⟩)
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hkl.ne⟩
      · refine Finset.mem_filter.mpr ⟨hx₂H, ?_⟩
        intro a ha b hb hab'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hab' (lt_irrefl _)
        · exact hr
        · exact absurd hab' hkl.not_gt
        · exact absurd hab' (lt_irrefl _)
  have hsub : ∀ x ∈ Set.range (f ∘ φ) ∪ Set.range g, x ∈ Set.range f ∪ Set.range g := by
    rintro x (⟨i, rfl⟩ | ⟨k, rfl⟩)
    exacts [hfT _, hgT _]
  have hnot : ¬ TripleHom red (Set.range (f ∘ φ) ∪ Set.range g) := fun h =>
    hred ⟨_, ⟨f ∘ φ, g, hf.comp hφ, hg, fun i j => hfg _ _, rfl⟩, h⟩
  unfold TripleHom at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, c', hc, hab, hbc, habc⟩ := hnot
  exact blue_four hblue hab hbc (hTH c' (hsub _ hc) x₂ hx₂H) habc (hx₂ a ha b hb hab)
    (hx₂ a ha c' hc (hab.trans hbc)) (hx₂ b hb c' hc hbc)

/-- Theorem 31 (30) for ℝ: for `m ≥ 4`, a red/blue colouring of the triples of reals without a
blue 4-set has a red set of type `ω + m`. -/
lemma real_arrow (m : ℕ) (red : ℝ → ℝ → ℝ → Prop) (hblue : NoBlueFour red) :
    ∃ T, OmegaPlus m T ∧ TripleHom red T := by
  by_contra hred
  obtain ⟨N, hN⟩ := finite_ramsey_triples m 4
  obtain ⟨A, hA, H, hHc, hAH1, hAH⟩ :=
    exists_A_H m ((N - 1) * (1 + m + m * (m - 1) / 2) + 1) red hblue hred
  rcases uncountable_arrow m hA (fun x₀ x₁ => N ≤ (H.filter (fun x₂ => red x₀ x₁ x₂)).card) with
    ⟨f, hf, hfA, hfP⟩ | ⟨T, hTA, hT, hTP⟩
  · exact hred (case_one m N red hblue (fun s hs => hN s hs red) H f hf
      (fun i h hh => hAH1 _ (hfA i) h hh) (fun i => hAH _ (hfA i)) hfP)
  · exact case_two m N red hblue hred H (by rw [hHc]; exact Nat.lt_succ_self _) T hT
      (fun x hx h hh => hAH1 x (hTA hx) h hh) (fun x₀ h₀ x₁ h₁ hlt => not_le.mp (hTP x₀ h₀ x₁ h₁ hlt))

/-! ## Section 5: the formal-conjectures statement -/

/-- `ω + n` is the order type of `ℕ` followed by `Fin n` (lexicographic sum). -/
lemma omegaPlus_relIso (n : ℕ) :
    Nonempty (((· < ·) : (ω + n : Ordinal.{0}).ToType → _ → Prop) ≃r
      Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : Fin n → Fin n → Prop)) := by
  rw [← Ordinal.type_eq, Ordinal.type_sum_lex, Ordinal.type_nat_lt, Ordinal.type_fin,
    Ordinal.type_toType]

/-- A set of type `ω + m` contains the range of an order embedding of `ω + n` for `n ≤ m`. -/
lemma omegaPlus_embedding {n m : ℕ} (hnm : n ≤ m) {T : Set ℝ} (hT : OmegaPlus m T) :
    ∃ e : (ω + n : Ordinal.{0}).ToType ↪o ℝ, Set.range e ⊆ T := by
  obtain ⟨f, g, hf, hg, hfg, rfl⟩ := hT
  obtain ⟨φ⟩ := omegaPlus_relIso n
  let F : ℕ ⊕ Fin n → ℝ := Sum.elim f (fun j => g (Fin.castLE hnm j))
  have hF : ∀ a b, Sum.Lex (· < ·) (· < ·) a b → F a < F b := by
    intro a b h
    cases h with
    | inl h => exact hf h
    | inr h => exact hg h
    | sep => exact hfg _ _
  refine ⟨OrderEmbedding.ofStrictMono (fun x => F (φ x))
    (fun x y hxy => hF _ _ (φ.map_rel_iff.mpr hxy)), ?_⟩
  rintro _ ⟨x, rfl⟩
  change F (φ x) ∈ _
  generalize φ x = s
  rcases s with k | j
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- A triple colouring symmetric on distinct points that holds on the increasing triples of `T`
holds on all triples of distinct points of `T`. -/
lemma triplewise_of_tripleHom {c : ℝ → ℝ → ℝ → Prop}
    (hc : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (c x y z ↔ c y x z) ∧ (c x y z ↔ c x z y))
    {T : Set ℝ} (hT : TripleHom c T) : T.Triplewise c := by
  have s12 : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → c b a d → c a b d :=
    fun a b d h1 h2 h3 h => (hc a b d h1 h2 h3).1.mpr h
  have s23 : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → c a d b → c a b d :=
    fun a b d h1 h2 h3 h => (hc a b d h1 h2 h3).2.mpr h
  intro x hx y hy z hz hxy hyz hxz
  rcases hxy.lt_or_gt with h1 | h1 <;> rcases hyz.lt_or_gt with h2 | h2 <;>
    rcases hxz.lt_or_gt with h3 | h3
  · exact hT x hx y hy z hz h1 h2
  · exact absurd (h1.trans h2) h3.not_gt
  · exact s23 _ _ _ hxy hyz hxz (hT x hx z hz y hy h3 h2)
  · exact s23 x y z hxy hyz hxz (s12 x z y hxz hyz.symm hxy (hT z hz x hx y hy h3 h1))
  · exact s12 x y z hxy hyz hxz (hT y hy x hx z hz h1 h3)
  · exact s12 x y z hxy hyz hxz (s23 y x z hxy.symm hxz hyz (hT y hy z hz x hx h2 h3))
  · exact absurd (h2.trans h1) h3.not_gt
  · exact s23 x y z hxy hyz hxz (s12 x z y hxz hyz.symm hxy
      (s23 z x y hxz.symm hxy hyz.symm (hT z hz y hy x hx h2 h1)))

/-- Erdős–Rado: `𝔠 → (ω + n, 4)³₂`. The red side of `RealCardinalRamsey3` is `real_arrow`'s red
side (type `ω + n`), the blue side the 4-set. -/
theorem erdos_rado (n : ℕ) (hn : 2 ≤ n) : Erdos70.RealCardinalRamsey3 (ω + n) 4 := by
  intro isRed hsym
  by_cases hblue : NoBlueFour isRed
  · obtain ⟨T, hT, hTH⟩ := real_arrow n isRed hblue
    obtain ⟨e, he⟩ := omegaPlus_embedding le_rfl hT
    exact Or.inl ⟨e, (triplewise_of_tripleHom hsym hTH).mono he⟩
  · obtain ⟨s, hs, hsH⟩ := not_not.mp hblue
    refine Or.inr ⟨s, by simp [hs], triplewise_of_tripleHom ?_ hsH⟩
    intro x y z h1 h2 h3
    have := hsym x y z h1 h2 h3
    exact ⟨not_congr this.1, not_congr this.2⟩

end Erdos70ErdosRado
