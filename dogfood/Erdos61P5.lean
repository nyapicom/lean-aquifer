/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.p5`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-p5.md).

次: Work 節 1（基本・`rodl`・4.1・4.2・4.4）。方針は下の骨組みのコメント。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity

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
(7.3) `lemma73`: Rödl with `t ≥ 36d²`, 4.4 on the complement, Claim 7.3.1. The paper only treats
    `x < 4^-6`; for `x ∈ [4^-6, 1/2)` use the case `x' = 4^-6` (a `x'`-restricted set is
    `x`-restricted, and `k ≤ 1/x'` must be handled: take a larger `a`).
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

open AquiferMemo

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Section 1: definitions, Rödl, 4.1, 4.2, 4.4 -/

/-- The house: the complement of the path on five vertices. -/
abbrev house : SimpleGraph (Fin 5) := (pathGraph 5)ᶜ

/-- Every vertex of `S` has at most `ε |S|` neighbours in `S` (paper: `G[S]` is `ε`-sparse). -/
def MaxSparse (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  ∀ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) ≤ ε * S.card

/-- `G[S]` or its complement is `ε`-sparse. -/
def Restricted (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  MaxSparse G ε S ∨ MaxSparse Gᶜ ε S

/-- Every vertex of `A` is adjacent to every vertex of `B`. -/
def Complete (G : SimpleGraph V) (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- No edges between `A` and `B`. -/
def Anticomplete (G : SimpleGraph V) (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- A `(k, w)`-blockade in `S`: disjoint blocks `B 0, …, B (k-1)` inside `S` of size `≥ w`. -/
structure IsBlk (B : ℕ → Finset V) (k : ℕ) (w : ℝ) (S : Finset V) : Prop where
  sub : ∀ i < k, B i ⊆ S
  disj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (B i) (B j)
  card : ∀ i < k, w ≤ ((B i).card : ℝ)

/-- Each pair of blocks is complete or anticomplete. -/
def PureBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Complete G (B i) (B j) ∨ Anticomplete G (B i) (B j)

/-- All pairs of blocks complete. -/
def CompleteBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Complete G (B i) (B j)

/-- All pairs of blocks anticomplete. -/
def AntiBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Anticomplete G (B i) (B j)

/-- Later blocks are `x`-sparse to earlier ones (paper: an `x`-sparse blockade). -/
def SparseBlk (G : SimpleGraph V) (x : ℝ) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i < j → SparseTo G x (B j) (B i)

/-- Each pair of blocks is complete or weakly `x`-sparse (edge density `≤ x`). -/
def CoWBlk (G : SimpleGraph V) (x : ℝ) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j →
    Complete G (B i) (B j) ∨ (cross G (B i) (B j) : ℝ) ≤ x * (B i).card * (B j).card

/-- Rödl's theorem (max-degree form), from the memo's BNSS density theorem. -/
theorem rodl {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) : ∃ δ > (0 : ℝ), ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (S : Finset V), FreeOn H G S →
      ∃ T ⊆ S, δ * S.card ≤ T.card ∧ Restricted G ε T := by
  sorry

/-- (4.1) No large anticonnected set (`Gᶜ[T]` connected) ⇒ a complete `(k, |S|/k²)`-blockade. -/
theorem lemma41 (G : SimpleGraph V) (S : Finset V) (k : ℕ) (hk : 2 ≤ k) :
    (∃ T ⊆ S, T.Nonempty ∧ (S.card : ℝ) ≤ k * T.card ∧ (Gᶜ.induce (T : Set V)).Connected) ∨
    ∃ B : ℕ → Finset V, IsBlk B k (S.card / (k : ℝ) ^ 2) S ∧ CompleteBlk G B k := by
  sorry

/-- (4.2) Few apexes dominate half of `B`. -/
theorem lemma42 (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (A B : Finset V)
    (hA : A.Nonempty) (hB : ∀ b ∈ B, x * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) :
    ∃ A' ⊆ A, (A'.card : ℝ) ≤ 1 / x ∧
      (B.card : ℝ) ≤ 2 * (B.filter (fun b => ∃ a ∈ A', G.Adj a b)).card := by
  sorry

/-- (4.4) A sparse `P5`-free set has an anticomplete pair of linear size. -/
theorem lemma44 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn (pathGraph 5) G S)
    (h2 : 2 ≤ S.card) (hsp : MaxSparse G (1 / 32) S) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (S.card : ℝ) / 32 ≤ A.card ∧ (S.card : ℝ) / 32 ≤ B.card ∧
      Anticomplete G A B := by
  sorry

/-! ### Section 2: the comb lemma (4.3) -/

/-- A `(k, w)`-comb in `(A, B)`: distinct apexes `a i ∈ A`, disjoint blocks `C i ⊆ B` of size
`≥ w`, `a i` complete to `C i` and anticomplete to `C j` (`j ≠ i`). -/
structure IsComb (G : SimpleGraph V) (A B : Finset V) (a : ℕ → V) (C : ℕ → Finset V) (k : ℕ)
    (w : ℝ) : Prop where
  apex : ∀ i < k, a i ∈ A
  inj : ∀ i < k, ∀ j < k, a i = a j → i = j
  sub : ∀ i < k, C i ⊆ B
  disj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (C i) (C j)
  card : ∀ i < k, w ≤ ((C i).card : ℝ)
  adj : ∀ i < k, ∀ c ∈ C i, G.Adj (a i) c
  nonadj : ∀ i < k, ∀ j < k, i ≠ j → ∀ c ∈ C j, ¬ G.Adj (a i) c

/-- (4.3) The comb lemma (CSSS, Lemma 2.1 with `d = 1/2`). -/
theorem comb (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdeg : ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ Δ) :
    ((B.filter (fun b => ∃ a ∈ A, G.Adj a b)).card : ℝ) ≤ 20 * √(B.card * Δ) ∨
    ∃ k ≥ 1, ∃ a C, IsComb G A B a C k (B.card / (k : ℝ) ^ 2) := by
  sorry

/-! ### Section 3: 5.2 -/

/-- (5.2) -/
theorem lemma52 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2⁻¹ ^ 8) (hsp : MaxSparse G (y ^ 3) S)
    (hcard : (1 / y) ^ 4 ≤ (S.card : ℝ)) :
    MaxSparse G (2 * y ^ 4) S ∨
    (∃ k : ℕ, (1 / y) ^ (1 / 4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 26) S ∧ PureBlk G B k) ∨
    ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ 4 * S.card ≤ X.card ∧
      (1 - 4 * y) * S.card ≤ Y.card ∧ SparseTo G x Y X := by
  sorry

/-! ### Section 4: 5.3, 5.4, 5.5 -/

/-- (5.3) -/
theorem lemma53 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2⁻¹ ^ 8) (hsp : MaxSparse G ((2:ℝ)⁻¹ ^ 8 * y ^ 3) S)
    (hcard : (1 / y) ^ 6 ≤ (S.card : ℝ)) :
    (∃ T ⊆ S, (2:ℝ)⁻¹ ^ 8 * S.card ≤ T.card ∧ MaxSparse G (2 * y ^ 4) T) ∨
    (∃ k : ℕ, (1 / y) ^ (1 / 4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 30) S ∧ PureBlk G B k) ∨
    ∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ 6 * S.card) S ∧ SparseBlk G x B k := by
  sorry

/-- (5.4) -/
theorem lemma54 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x : ℝ}
    (hx : 0 < x) (hx5 : x < (2⁻¹ ^ 8) ^ 5) (hsp : MaxSparse G (((2:ℝ)⁻¹ ^ 8) ^ 16) S)
    (hcard : (1 / x) ^ 7 ≤ (S.card : ℝ)) :
    (∃ k : ℕ, 2 ^ 8 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 34) S ∧ PureBlk G B k) ∨
    ∃ y, x ≤ y ∧ y ≤ (2⁻¹ ^ 8) ^ 5 ∧
      ∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ 7 * S.card) S ∧ SparseBlk G x B k := by
  sorry

/-- (5.5 = 5.1) A pure or `x`-sparse blockade in every large house-free set. -/
theorem lemma55 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {x : ℝ}, 0 < x → x < 2⁻¹ ^ d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → (1 / x) ^ d ≤ (S.card : ℝ) →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧ ∃ B, IsBlk B k (S.card / (k : ℝ) ^ d) S ∧
        (PureBlk G B k ∨ SparseBlk G x B k) := by
  sorry

/-! ### Section 5: 6.1, 6.2 -/

/-- (6.1) -/
theorem thm61 (G : SimpleGraph V) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (d : ℕ) (hd : 1 ≤ d) (hcard : (1 / ε) ^ (10 * d ^ 2) ≤ (S.card : ℝ))
    (hyp : ∀ F ⊆ S, ε ^ d * S.card ≤ F.card →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧ ∃ B, IsBlk B k (F.card / (k : ℝ) ^ d) F ∧
        (PureBlk G B k ∨ SparseBlk G (ε ^ (5 * d)) B k)) :
    ∃ k : ℕ, 1 / ε ≤ k ∧ ∃ B, IsBlk B k ((ε ^ (5 * d)) ^ (2 * d) * S.card) S ∧
      CoWBlk G (ε ^ d) B k := by
  sorry

/-- (6.2 = 3.4) -/
theorem lemma62 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → (1 / ε) ^ (10 * d ^ 2) ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 / ε ≤ k ∧ ∃ B, IsBlk B k (ε ^ (10 * d ^ 2) * S.card) S ∧
        CoWBlk G (ε ^ d) B k := by
  sorry

/-! ### Section 6: 7.1, 7.2 -/

/-- (7.1) -/
theorem lemma71 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {y : ℝ}, 0 < y → y < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → MaxSparse G y S →
      (∃ T ⊆ S, y ^ (30 * d ^ 3) * S.card ≤ T.card ∧ MaxSparse G (y ^ (2 * d)) T) ∨
      (∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ (33 * d ^ 3) * S.card) S ∧
        CompleteBlk G B k) ∨
      ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ (33 * d ^ 3) * S.card ≤ X.card ∧
        (1 - 3 * y) * S.card ≤ Y.card ∧ Anticomplete G Y X := by
  sorry

/-- (7.2) -/
theorem lemma72 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {y : ℝ}, 0 < y → y ≤ 4⁻¹ ^ 6 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → MaxSparse G y S →
      (∃ T ⊆ S, y ^ (16 * d ^ 3) * S.card ≤ T.card ∧ MaxSparse G (y ^ d) T) ∨
      ∃ k : ℕ, √(1 / y) ≤ k ∧ ∃ B, IsBlk B k (y ^ (18 * d ^ 3) * S.card) S ∧
        (CompleteBlk G B k ∨ AntiBlk G B k) := by
  sorry

/-! ### Section 7: 7.3, 7.4, 1.5, the theorem -/

/-- (7.3 = 3.5) -/
theorem lemma73 : ∃ a : ℕ, 1 ≤ a ∧ ∀ {x : ℝ}, 0 < x → x < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S →
      (∃ T ⊆ S, x ^ a * S.card ≤ T.card ∧ Restricted G x T) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧ ∃ B, IsBlk B k (S.card / (k : ℝ) ^ a) S ∧
        (CompleteBlk G B k ∨ AntiBlk G B k) := by
  sorry

/-- (7.4) Splits into complete or anticomplete blockades everywhere give a restricted set. -/
theorem thm74 (G : SimpleGraph V) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (a : ℕ) (ha : 1 ≤ a)
    (hyp : ∀ F ⊆ S, ε ^ (2 * a) * S.card ≤ F.card →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ∧ ∃ B, IsBlk B k (F.card / (k : ℝ) ^ a) F ∧
        (CompleteBlk G B k ∨ AntiBlk G B k)) :
    ∃ T ⊆ S, ε ^ (3 * a) * S.card ≤ T.card ∧ Restricted G ε T := by
  sorry

/-- (1.5) `P5` has the polynomial Rödl property. -/
theorem thm15 : ∃ a : ℕ, 1 ≤ a ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn (pathGraph 5) G S → ∃ T ⊆ S, ε ^ (3 * a) * S.card ≤ T.card ∧ Restricted G ε T := by
  sorry

/-- (1.2) Erdős 61 for `P5`. -/
theorem p5 : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (pathGraph 5)
    (fun n : ℕ => (n : ℝ) ^ c) := by
  sorry

end Erdos61P5Dogfood
