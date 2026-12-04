/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.p5`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-p5.md).

証明済み（2026-12-04、verify L1）。一般の部分（定義〜1.5）はメモ `Memo/InducedPath5.lean`
（名前空間 `AquiferMemo.Path5`）に移した。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity
import AquiferMemo.InducedPath5

/-
Proof sketch (Nguyen–Scott–Seymour, "Induced subgraph density. VII. The five-vertex path",
arXiv:2312.15333v3; numbers below are the paper's). The paper works with `P̄5`-free graphs
(`house := (pathGraph 5)ᶜ`); the last step complements. Everything happens inside a fixed
ambient graph `G` on `V` and finite sets `S ⊆ V` (as in `Erdos61EH.lean`, `Erdos61BNSS.lean`).

Notation. `MaxSparse G ε S`: every `v ∈ S` has `≤ ε|S|` neighbours in `S` (paper: `G[S]` is
`ε`-sparse; max degree, not density — the memo's `Sparse` is density). `Restricted`: `G` or `Gᶜ`.
`SparseTo G x A B` (memo): every vertex of `A` has `≤ x|B|` neighbours in `B`.
A `(k, w)`-blockade `B 0, …, B (k-1)`: disjoint (possibly empty) subsets of `S` of size `≥ w`.
Pure: each pair complete or anticomplete. `SparseBlk x`: later blocks `x`-sparse to earlier ones.
`CoWBlk x`: each pair complete or weakly `x`-sparse (`cross ≤ x|A||B|`).

(Rödl) `rodl`: memo `exists_sparse_of_freeOn_loglog` (BNSS 5.2, density version, on `univ` of a
    type — apply it to `G.induce S`) plus Markov on degrees (memo `exists_half_sparseTo` style:
    a density-`ε` set has half its vertices with degree `≤ 2ε|T|`, then `MaxSparse (4ε)`).
    For `ε ≥ ε₀` use a smaller `ε`.
(4.1) `lemma41`: `k ≥ 2`, no anticonnected component (`Gᶜ[T]` connected) of size `≥ |S|/k` ⇒
    complete `(k, |S|/k²)`-blockade. Anticonnected components partition `S` and are pairwise
    complete; take a complete partition with fewest parts, each `< |S|/k`; sorted by size, merging
    two small neighbours contradicts minimality, so all but the smallest have `≥ |S|/(2k)`.
(4.2) `lemma42`: random sampling of `⌊1/x⌋` apexes; as averaging: the average over all
    `k`-tuples of `#{b : no neighbour among them} ≤ (1-x)^k |B| ≤ |B|/2`.
    (`A` nonempty is needed; if `|A| < k` take `A' = A`.)
(4.3) `comb` (CSSS "Erdős–Hajnal for graphs with no 5-hole", Lemma 2.1 with `d = 1/2`,
    `Γ = |B|`; apply to the vertices of `B` with a neighbour in `A`): layers `C_s` with
    `D_s = B ∖ ⋃_{r<s} C_r`, invariant: each `a` has `≤ (2/3)^(s-1) Δ` neighbours in `D_s`;
    maximal sequence `a_1..a_k` with private neighbourhoods `P_i` of size `≥ (2/3)^s Δ`;
    good indices (processed from `k` down) give a `(|I|, (2/3)^s Δ / 2)`-comb with `|I| ≥ k/2`;
    if no comb, `|C_s| ≤ 2^(3/2) (2/3)^(s/2 - 1) √(|B|Δ)`; sum the geometric series (`< 19`).
(4.4) `lemma44`: `η = 1/32`, `MaxSparse G η S`, `P5`-free, `|S| ≥ 2` ⇒ anticomplete pair of
    size `η|S|`. `|S| < 32` ⇒ edgeless. Else 4.1 on `Gᶜ` (`k = 2`) gives a component `F`,
    `|F| ≥ |S|/2`; `v ∈ F`, `A = N(v)`, `F' = F ∖ (A ∪ {v})`; component `J` of `F'`,
    `|J| ≥ |S|/6`; `u ∈ A` with `B = N(u) ∩ J ≠ ∅`; component `J'` of `J ∖ B`, `|J'| ≥ 2η|S|`;
    `w ∈ B` with a neighbour and a non-neighbour in `J'`, so adjacent `z, z' ∈ J'` with
    `wz ∈ E`, `wz' ∉ E`: `v u w z z'` is an induced `P5`.
(5.2) `lemma52` (Claims 5.2.1 averaging, 5.2.2 via 4.1 and a house; uses 4.1–4.3).
(5.3) `lemma53`: maximal chain, then 5.2. (5.4) `lemma54`: minimal `y`, using 5.3.
(5.5 = 5.1) `lemma55`: Rödl with `ξ = c^16` (`c = 2^-8`), 4.4 on the complement, 5.4.
(6.1) `thm61` (layout argument, Claims 6.1.1–6.1.2; a modification of Induced subgraph density
    IV, arXiv:2307.06455). (6.2) `lemma62`: 5.5 with `x = ε^(5d)` and 6.1.
(7.1) `lemma71`: 6.2 with `ε = y^(3d)`. Claim 7.1.1: random `m`-subsets `X_i ⊆ A_i` — as
    averaging over all choices: `E[e(X_i,X_j)] = e(A_i,A_j) m²/(|A_i||A_j|)`, Markov and a union
    bound over `≤ 0.64 ε^-2` pairs (needs `ε ≤ 1/8`); blocks are anticonnected (4.1 otherwise
    gives (ii)); keep only `|B_i| ≥ ε²m` (trimming breaks anticonnectedness); use `ε^(d-6)` in
    both directions. Claim 7.1.2: no vertex mixed on `≥ yℓ` blocks (a house otherwise).
(7.2) `lemma72`: maximal anticomplete chain, then 7.1 with `y^(1/2)`.
(7.3) `lemma73`: Rödl with `t ≥ 36d²`, 4.4 on the complement, Claim 7.3.1 (`lemma73_descent`:
    the minimal `y` replaced by steps `y ↦ y^d` while `y > x`). The paper only treats
    `x < 4^-6`; the descent covers `x ∈ [4^-6, 1/2)` too (no step is needed: `y = 4^-6 ≤ x`).
(7.4) `thm74`: maximal pure blockade indexed by a cograph — here a cotree: build the tree of
    complete/anticomplete splits directly (an inductive family of leaves), keep
    `Σ |leaf|^(1/a) ≥ |S|^(1/a)` and leaves `≥ ε^(3a)|S|`; Claim 7.4.1: `≥ ε^-2` leaves.
    Cotree fact: `α·ω ≥ #leaves` (union: `α` adds, `ω` max; join: dual), so a clique or stable
    set of `≥ √q ≥ 1/ε` leaves; take `⌈ε^(3a)|S|⌉` vertices from each: `ε`-restricted.
(1.5) `thm15`: 7.3 with `x = ε` for every `F`, then 7.4; complement for `P5`.
(1.2) `p5`: `ε = n^(-1/(3a+1))`: `|T| ≥ n^(1/(3a+1))`, max degree `≤ ε|T|`, memo
    `exists_indep_greedy` gives a clique or independent set of size `≥ min(|T|/2, 1/(2ε))`.
-/

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61P5Dogfood

open AquiferMemo AquiferMemo.Path5

variable {V : Type} [Fintype V] [DecidableEq V]

/-- (1.2) Erdős 61 for `P5`. -/
theorem p5 : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (pathGraph 5)
    (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨a, ha, h15⟩ := thm15
  set c : ℝ := 1 / (6 * a + 2) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨c, hc0, ?_⟩
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop 2] with n hn G hG
  set y := (n : ℝ) ^ c with hy
  have hy2 : (2:ℝ) ≤ y := hn
  have hy0 : 0 < y := by linarith
  have hn' : y ^ (6 * a + 2) = (n : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : c * ((6 * a + 2 : ℕ) : ℝ) = 1 := by
      rw [hc]; push_cast; field_simp
    rw [this, Real.rpow_one]
  have hF : FreeOn (pathGraph 5) G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  have hε0 : 0 < 1 / y ^ 2 := by positivity
  have hε2 : 1 / y ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨T, -, hTc, hT⟩ := h15 hε0 hε2 G univ hF
  have hTc' : y ^ 2 ≤ T.card := by
    have : (1 / y ^ 2) ^ (3 * a) * ((univ : Finset (Fin n)).card : ℝ) = y ^ 2 := by
      rw [card_univ, Fintype.card_fin, ← hn', div_pow, one_pow, ← pow_mul]
      field_simp
      ring
    linarith
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_of_maxSparse G hy2 hT hTc'
    exact hIc.trans (by exact_mod_cast hI.card_le_indepNum)
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_of_maxSparse Gᶜ hy2 hT hTc'
    rw [← indepNum_compl]
    exact hIc.trans (by exact_mod_cast hI.card_le_indepNum)

end Erdos61P5Dogfood
