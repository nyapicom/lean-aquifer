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

次: Work, section 1 (Ramsey lemmas `ramsey_pairs`, `ramsey_triples`, `finite_ramsey_triples`).
-/
import FormalConjectures.ErdosProblems.«70»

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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ i j, i < j → c (φ i) (φ j) = k := by
  sorry

/-- Infinite Ramsey for triples with two colours: a colouring of the triples `i < j < k` of `ℕ`
has an infinite subsequence on which it is constant. -/
lemma ramsey_triples (c : ℕ → ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ i j k, i < j → j < k → c (φ i) (φ j) (φ k)) ∨
        (∀ i j k, i < j → j < k → ¬ c (φ i) (φ j) (φ k))) := by
  sorry

/-- Finite Ramsey for triples with two colours: for all `a b` there is `N` such that every
two-colouring of the triples of an `N`-element subset of a linear order has an `a`-subset of
the first colour or a `b`-subset of the second. -/
lemma finite_ramsey_triples (a b : ℕ) :
    ∃ N : ℕ, ∀ {α : Type} [LinearOrder α] (s : Finset α), N ≤ s.card →
      ∀ c : α → α → α → Prop,
        (∃ t ⊆ s, t.card = a ∧ TripleHom c (t : Set α)) ∨
          (∃ t ⊆ s, t.card = b ∧ TripleHom (fun x y z => ¬ c x y z) (t : Set α)) := by
  sorry

/-! ## Section 2: uncountable sets of reals (Erdős–Rado Lemma 1 and (29)) -/

/-- Lemma 1 for ℝ: an uncountable set of reals is split by some `z` into two uncountable parts. -/
lemma exists_split {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ z : ℝ, ¬ (A ∩ Set.Iio z).Countable ∧ ¬ (A ∩ Set.Ioi z).Countable := by
  sorry

/-- An uncountable set of reals contains `ω` increasing uncountable blocks. -/
lemma exists_blocks {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ B : ℕ → Set ℝ, (∀ i, B i ⊆ A ∧ ¬ (B i).Countable) ∧
      ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y := by
  sorry

/-- An uncountable set of reals contains a strictly increasing sequence. -/
lemma exists_strictMono {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ i, f i ∈ A := by
  sorry

/-- The relation (29) (with γ = ω + m), equivalently (28) with β = ω, for uncountable sets of
reals: for a pair relation `P`, an uncountable `A` contains an increasing sequence all of whose
pairs satisfy `P`, or a set of type `ω + m` none of whose pairs does. -/
lemma uncountable_arrow (m : ℕ) {A : Set ℝ} (hA : ¬ A.Countable) (P : ℝ → ℝ → Prop) :
    (∃ f : ℕ → ℝ, StrictMono f ∧ (∀ i, f i ∈ A) ∧ ∀ i j, i < j → P (f i) (f j)) ∨
      (∃ T ⊆ A, OmegaPlus m T ∧ PairHom (fun x y => ¬ P x y) T) := by
  sorry

/-! ## Section 3: Theorem 23 (11), ω·p → (p, ω + m)² -/

/-- Theorem 23 (11) on `p` increasing blocks of type `ω`: a pair relation `P` on their union has
a `p`-set all of whose pairs satisfy `P`, or a set of type `ω + m` none of whose pairs does. -/
lemma blocks_arrow (p m : ℕ) (f : Fin p → ℕ → ℝ) (hmono : ∀ v, StrictMono (f v))
    (hord : ∀ v w, v < w → ∀ i j, f v i < f w j) (P : ℝ → ℝ → Prop) :
    (∃ s : Finset ℝ, s.card = p ∧ (↑s ⊆ ⋃ v, Set.range (f v)) ∧ PairHom P (s : Set ℝ)) ∨
      (∃ T ⊆ ⋃ v, Set.range (f v), OmegaPlus m T ∧ PairHom (fun x y => ¬ P x y) T) := by
  sorry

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
