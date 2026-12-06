/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/65.lean (Apache-2.0).
Proof plan following Gyárfás–Komlós–Szemerédi (1984), §§2–5, Theorem 4′.

Pass to a nonempty induced subgraph of minimum degree at least the edge density,
by deleting low-degree vertices while preserving the density lower bound.
For a graph of large minimum degree d, use the longest-path parameter p(G, ε)
and the BFS-tree constructions of Theorems 1 and 2 to control cycle lengths.
Theorem 3 either gives logarithmic reciprocal mass or supplies a smaller
subgraph with minimum degree at least a fixed fraction of d.
Corollary 1 gives constant reciprocal mass above the smaller graph's order.
Iterate on the order, adding the contributions on disjoint length bands.
The accumulated mass or the terminal graph's bound yields Ω(log d).

次: assemble reciprocal_cycleLengths_induce_le using finiteness of the ambient length set.
Then split the GKS minimum-degree bound into the longest-path and BFS lemmas.
-/
import FormalConjectures.ErdosProblems.«65»
import AquiferMemo.CycleLengths

/-! A logarithmic lower bound for the reciprocal sum of distinct cycle lengths. -/

open Filter SimpleGraph
open scoped Classical

namespace Erdos65CycleLengths

/-- Pruning vertices of degree below the edge density leaves a nonempty induced core. -/
lemma density_to_minDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℝ) (hk : 0 < k) (hV : 0 < Fintype.card V)
    (hE : k * Fintype.card V ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ S : Set V, S.Nonempty ∧ k ≤ ((G.induce S).minDegree : ℝ) := by
  exact AquiferMemo.density_to_minDegree G k hV hE

/-- An induced subgraph realizes only cycle lengths already realized in the original graph. -/
lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  exact AquiferMemo.cycleLengths_induce_subset G S

/-- GKS Theorem 4, in a form uniform in real lower bounds on the minimum degree. -/
lemma reciprocal_cycleLengths_lower_bound :
    ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ k ≥ b,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → k ≤ (G.minDegree : ℝ) →
          c * Real.log k ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  sorry

/-- The reciprocal sum is monotone under passing from an induced subgraph to the graph. -/
lemma reciprocal_cycleLengths_induce_le {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Set V) :
    (∑ᶠ a ∈ (G.induce S).cycleLengths, (1 : ℝ) / a) ≤
      ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  have h := cycleLengths_induce_subset G S
  sorry

theorem erdos_65_parts_i : ∃ c > (0 : ℝ), ∀ᶠ k : ℝ in atTop,
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ c * Real.log k := by
  classical
  obtain ⟨c, hc, b, hb⟩ := reciprocal_cycleLengths_lower_bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (0 : ℝ)] with k hkb hk
  intro n V _ G hn hV hE
  obtain ⟨S, hS, hdegree⟩ := density_to_minDegree G k hk (hV ▸ hn) (by rw [hV, hE])
  exact (hb k hkb S (G.induce S) hS.to_subtype hdegree).trans
    (reciprocal_cycleLengths_induce_le G S)

end Erdos65CycleLengths
