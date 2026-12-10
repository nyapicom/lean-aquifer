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

Next: section 1 (`exists_ramsey`).
-/
import FormalConjectures.ErdosProblems.«78»

/-! Erdős's lower bound R(k) > Cᵏ for the diagonal Ramsey numbers. -/

open Filter SimpleGraph

namespace Erdos78Nonconstructive

/-! ### Section 1: finite Ramsey -/

/-- Finite Ramsey for graphs: every graph on at least `4 ^ k` vertices has a `k`-clique or an
independent set of size `k` (a `k`-clique of the complement). -/
theorem exists_ramsey (k : ℕ) {V : Type*} [Fintype V] (hV : 4 ^ k ≤ Fintype.card V)
    (G : SimpleGraph V) : ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k := by
  sorry

/-! ### Section 2: from a witness graph to the Ramsey number -/

/-- A graph on `Fin n` with no `k`-clique and no independent `k`-set shows
`n < diagonalRamsey k`. -/
theorem lt_diagonalRamsey {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k)
    (hGc : Gᶜ.CliqueFree k) : n < diagonalRamsey k := by
  sorry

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
