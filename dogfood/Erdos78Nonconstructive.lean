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

Done: verify L1 (2026-12-11). Sections 1, 3, 4 were moved to the memo `AquiferMemo.Ramsey`.
-/
import FormalConjectures.ErdosProblems.«78»
import AquiferMemo.Ramsey

/-! Erdős's lower bound R(k) > Cᵏ for the diagonal Ramsey numbers. -/

open Filter SimpleGraph

namespace Erdos78Nonconstructive

/-! Sections 1 (finite Ramsey), 3 (counting) and 4 (arithmetic) are in `AquiferMemo.Ramsey`:
`exists_ramsey`, `exists_cliqueFree_and_compl_of_count`, `ramsey_count_lt`,
`exists_ramsey_lower_graph`. -/

/-! ### Section 2: from a witness graph to the Ramsey number -/

/-- A graph on `Fin n` with no `k`-clique and no independent `k`-set shows
`n < diagonalRamsey k`. -/
theorem lt_diagonalRamsey {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k)
    (hGc : Gᶜ.CliqueFree k) : n < diagonalRamsey k := by
  unfold diagonalRamsey classicalRamsey graphRamsey
  set S := {m : ℕ | ∀ C : SimpleGraph (Fin m),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} with hS
  have hne : S.Nonempty := ⟨4 ^ k, fun C => by
    rcases AquiferMemo.exists_ramsey k (by simp) C with h | h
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

/-! ### Section 5: the statement -/

/-- `(5/4) ^ k < 2 ^ (k / 2)` for `k ≥ 3`: with `m = k / 2 ≥ 1`, `(5/4) ^ k ≤ (5/4) ^ (2m + 1)`
and `5 ^ (2m + 1) = 5 * 25 ^ m < 4 * 32 ^ m = 2 ^ m * 4 ^ (2m + 1)`. -/
theorem five_fourths_pow_lt {k : ℕ} (hk : 3 ≤ k) : (5 / 4 : ℝ) ^ k < 2 ^ (k / 2) := by
  set m := k / 2 with hmdef
  have hm : 1 ≤ m := by omega
  have h1 : (5 / 4 : ℝ) ^ k ≤ (5 / 4) ^ (2 * m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h25 : (25 : ℝ) ^ j ≤ 32 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : (5 / 4 : ℝ) ^ (2 * m + 1) < 2 ^ m := by
    rw [div_pow, div_lt_iff₀ (by positivity), hj]
    have e1 : (5 : ℝ) ^ (2 * (j + 1) + 1) = 125 * 25 ^ j := by
      rw [show 2 * (j + 1) + 1 = 3 + 2 * j by ring, pow_add, pow_mul]; norm_num
    have e2 : (2 : ℝ) ^ (j + 1) * 4 ^ (2 * (j + 1) + 1) = 128 * 32 ^ j := by
      rw [show 2 * (j + 1) + 1 = 3 + 2 * j by ring, pow_add (4 : ℝ), pow_mul (4 : ℝ), pow_succ,
        show (4 : ℝ) ^ 2 = 16 by norm_num, show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
      ring
    rw [e1, e2]
    nlinarith [pow_pos (show (0 : ℝ) < 25 by norm_num) j]
  linarith

/-- Erdős's lower bound: `R(k) > (5/4) ^ k` for all `k ≥ 3`. -/
theorem nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨5 / 4, by norm_num, eventually_atTop.2 ⟨3, fun k hk => ?_⟩⟩
  obtain ⟨G, hG, hGc⟩ := AquiferMemo.exists_ramsey_lower_graph hk
  have h := lt_diagonalRamsey G hG hGc
  have h' : ((2 ^ (k / 2) : ℕ) : ℝ) < (diagonalRamsey k : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact (five_fourths_pow_lt hk).trans h'

end Erdos78Nonconstructive
