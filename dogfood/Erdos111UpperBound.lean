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
  sorry

/-- On any pair `f₁, f₂ : X` agreeing below `i` with `f₁ i < f₂ i`, `piVal` evaluates to `f₂ i`. -/
lemma piVal_eq_of_first_diff {f₁ f₂ : X} {i : Idx}
    (hagree : ∀ j : Idx, WellOrderingRel j i → f₁ j = f₂ j) (hlt : f₁ i < f₂ i) :
    piVal ⟨(f₁, f₂), ⟨i, hagree, hlt⟩⟩ = f₂ i := by
  sorry

/-- `shiftSubgraph` has chromatic cardinal at most `ℵ₁`, witnessed by `piVal`. -/
lemma shiftSubgraph_chromaticCardinal_le :
    shiftSubgraph.chromaticCardinal ≤ ℵ_ 1 := by
  sorry

/-- `shiftSubgraph` admits no countable (`ℕ`) proper coloring. -/
lemma shiftSubgraph_not_countable_colorable :
    ¬ Nonempty (shiftSubgraph.Coloring ℕ) := by
  sorry

/-- `shiftSubgraph` has exact chromatic cardinal `ℵ₁`. -/
lemma shiftSubgraph_chromaticCardinal_eq :
    shiftSubgraph.chromaticCardinal = ℵ_ 1 := by
  sorry

/- ### Section 2: Bipartite distance bound `hG shiftSubgraph n = O(n^(3/2))` -/

/-- Any subgraph of a 2-shift graph on an `n`-element vertex set can be made bipartite by deleting
at most `t * n + 2 * (2 * n / t) * n` edges, for any threshold `t > 0`. -/
lemma bipartiteDistance_le_of_shift_proj {α : Type*} {W : Type*} (G : SimpleGraph W)
    (proj : W → α × α) (hinj : Function.Injective proj)
    (hadj : ∀ u v : W, G.Adj u v → (proj u).2 = (proj v).1 ∨ (proj v).2 = (proj u).1)
    {S : Set W} (hS : S.Finite) {t : ℕ} (ht : 0 < t) :
    Erdos111.bipartiteDistance (G.induce S) ≤
      t * S.ncard + 2 * (2 * S.ncard / t) * S.ncard := by
  sorry

/-- Explicit natural-number upper bound on `Erdos111.hG shiftSubgraph n` for `n ≥ 1`. -/
lemma hG_shiftSubgraph_le_nat {n : ℕ} (hn : 1 ≤ n) :
    Erdos111.hG shiftSubgraph n ≤
      (Nat.sqrt n + 1) * n + 2 * (2 * n / (Nat.sqrt n + 1)) * n := by
  sorry

/-- Asymptotic `O(n^(3/2))` upper bound on `Erdos111.hG shiftSubgraph`. -/
lemma hG_shiftSubgraph_isBigO :
    (fun n : ℕ => (Erdos111.hG shiftSubgraph n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

/-- Statement from formal-conjectures (`Erdos111.erdos_111.variants.upper_bound_existence`):
there exists a graph `G` with `G.chromaticCardinal = ℵ₁` and `hG G n = O(n^(3/2))`. -/
theorem erdos_111_upper_bound_existence :
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      (fun n : ℕ => (Erdos111.hG G n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ⟨V, shiftSubgraph, shiftSubgraph_chromaticCardinal_eq, hG_shiftSubgraph_isBigO⟩

end Erdos111UpperBound
