/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/78.lean (Apache-2.0):
`Erdos78.erdos_78.variants.nonconstructive`, R(k) > Cᵏ for some C > 1 (Erdős 1947,
"Some remarks on the theory of graphs", Bull. AMS 53, the counting argument).

Proof plan (C = 5/4, n = 2 ^ (k / 2)):
1. `exists_ramsey`: finite Ramsey (every graph on `4 ^ k` vertices has a `k`-clique or an
   independent `k`-set), so the set in `graphRamsey` is nonempty.
2. `lt_diagonalRamsey`: a graph on `Fin n` with no `k`-clique and no independent `k`-set gives
   `n < diagonalRamsey k` (restrict it to `Fin m` for `m ≤ n`).
3. `exists_good_graph`: counting. Of the `2 ^ (n.choose 2)` graphs on `Fin n`, those with a
   given `k`-set as a clique (or independent set) number `2 ^ (n.choose 2 - k.choose 2)`; if
   `2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) < 2 ^ (n.choose 2)`, some graph has neither.
4. `count_lt`: that inequality for `n = 2 ^ (k / 2)` and `k ≥ 3`
   (`n.choose k ≤ n ^ k / k!`, `n ^ k ≤ 2 ^ (k * k / 2)`, `2 * 2 ^ (k / 2) < k!`).
5. `nonconstructive`: `(5/4) ^ k < 2 ^ (k / 2) < diagonalRamsey k` for large `k`.

Next: section 3 (`exists_good_graph`): count graphs on `Fin n` with a given `k`-set as a clique or
independent set (union bound over `Finset.powersetCard k`).
-/
import FormalConjectures.ErdosProblems.«78»

/-! Erdős's lower bound R(k) > Cᵏ for the diagonal Ramsey numbers. -/

open Filter SimpleGraph

namespace Erdos78Nonconstructive

/-! ### Section 1: finite Ramsey -/

/-- Off-diagonal finite Ramsey for graphs (Erdős–Szekeres, with the bound `2 ^ (a + b)`): inside
any finite set `s` of at least `2 ^ (a + b)` vertices, a graph has an `a`-clique or an independent
set of size `b` (a `b`-clique of the complement). Use it to find a clique or an independent set
of given sizes in a large set of vertices. -/
theorem exists_isNClique_or_compl {V : Type*} (G : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : 2 ^ (a + b) ≤ s.card) : ∃ t ⊆ s, G.IsNClique a t ∨ Gᶜ.IsNClique b t := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, a + b = n := ⟨_, rfl⟩
  induction n generalizing a b s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨∅, Finset.empty_subset _, Or.inl (isNClique_zero.2 rfl)⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨∅, Finset.empty_subset _, Or.inl (isNClique_zero.2 rfl)⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨∅, Finset.empty_subset _, Or.inr (isNClique_zero.2 rfl)⟩
    rw [hn, pow_succ] at hs
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    obtain ⟨v, hv⟩ : s.Nonempty := by rw [← Finset.card_pos]; omega
    set N := (s.erase v).filter (G.Adj v) with hN
    set M := (s.erase v).filter (fun w => ¬ G.Adj v w) with hM
    have hcard : N.card + M.card = s.card - 1 := by
      rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hNs : N ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
    have hMs : M ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
    by_cases hNc : 2 ^ n ≤ N.card
    · obtain ⟨t, hts, ht | ht⟩ :=
        ih (a - 1) b N (by rwa [show a - 1 + b = n by omega]) (by omega)
      · refine ⟨insert v t, Finset.insert_subset hv (hts.trans hNs), Or.inl ?_⟩
        rw [show a = a - 1 + 1 by omega]
        exact ht.insert fun w hw => (Finset.mem_filter.1 (hts hw)).2
      · exact ⟨t, hts.trans hNs, Or.inr ht⟩
    · obtain ⟨t, hts, ht | ht⟩ :=
        ih a (b - 1) M (by rw [show a + (b - 1) = n by omega]; omega) (by omega)
      · exact ⟨t, hts.trans hMs, Or.inl ht⟩
      · refine ⟨insert v t, Finset.insert_subset hv (hts.trans hMs), Or.inr ?_⟩
        rw [show b = b - 1 + 1 by omega]
        refine ht.insert fun w hw => ?_
        have hw' := Finset.mem_filter.1 (hts hw)
        exact (compl_adj G v w).2 ⟨(Finset.ne_of_mem_erase hw'.1).symm, hw'.2⟩

/-- Finite Ramsey for graphs: every graph on at least `4 ^ k` vertices has a `k`-clique or an
independent set of size `k` (a `k`-clique of the complement). -/
theorem exists_ramsey (k : ℕ) {V : Type*} [Fintype V] (hV : 4 ^ k ≤ Fintype.card V)
    (G : SimpleGraph V) : ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k := by
  obtain ⟨t, -, ht | ht⟩ := exists_isNClique_or_compl G k k Finset.univ
    (by rw [Finset.card_univ, ← two_mul, pow_mul]; norm_num; exact hV)
  · exact Or.inl fun h => h t ht
  · exact Or.inr fun h => h t ht

/-! ### Section 2: from a witness graph to the Ramsey number -/

/-- A graph on `Fin n` with no `k`-clique and no independent `k`-set shows
`n < diagonalRamsey k`. -/
theorem lt_diagonalRamsey {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k)
    (hGc : Gᶜ.CliqueFree k) : n < diagonalRamsey k := by
  unfold diagonalRamsey classicalRamsey graphRamsey
  set S := {m : ℕ | ∀ C : SimpleGraph (Fin m),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} with hS
  have hne : S.Nonempty := ⟨4 ^ k, fun C => by
    rcases exists_ramsey k (by simp) C with h | h
    · exact Or.inl ((not_cliqueFree_iff_top_isContained k).1 h)
    · exact Or.inr ((not_cliqueFree_iff_top_isContained k).1 h)⟩
  by_contra hle
  push Not at hle
  have hm := Nat.sInf_mem hne
  set m := sInf S
  let f : Fin m ↪ Fin n := (Fin.castLEEmb hle)
  have hcompl : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [f.injective.ne_iff]
  rcases hm (G.comap f) with h | h
  · exact (not_cliqueFree_iff_top_isContained k).2
      (h.trans (Embedding.comap f G).isContained) hG
  · rw [hcompl] at h
    exact (not_cliqueFree_iff_top_isContained k).2
      (h.trans (Embedding.comap f Gᶜ).isContained) hGc

/-! ### Section 3: counting -/

/-- The counting argument: if `2 * C(n, k) * 2 ^ (C(n, 2) - C(k, 2)) < 2 ^ C(n, 2)`, some graph
on `Fin n` has no `k`-clique and no independent `k`-set. -/
theorem exists_good_graph {n k : ℕ}
    (h : 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) < 2 ^ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  sorry

/-! ### Section 4: arithmetic -/

/-- The counting inequality holds for `n = 2 ^ (k / 2)` once `k ≥ 3`. -/
theorem count_lt {k : ℕ} (hk : 3 ≤ k) :
    2 * (2 ^ (k / 2)).choose k * 2 ^ ((2 ^ (k / 2)).choose 2 - k.choose 2)
      < 2 ^ (2 ^ (k / 2)).choose 2 := by
  sorry

/-! ### Section 5: the statement -/

theorem nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  sorry

end Erdos78Nonconstructive
