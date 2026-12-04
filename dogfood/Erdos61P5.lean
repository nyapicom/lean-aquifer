/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.p5`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-p5.md).

次: Work 節 2（`comb`、4.3）。節 1（`rodl`・4.1・4.2・4.4）は証明済み。方針は下の骨組みのコメント。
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

/-- Markov on degrees inside one set: a set `T` of edge density `≤ c` has a subset of at least
half its size in which every vertex has at most `4c` times its size neighbours. To pass from
density-sparse (`Sparse`) to max-degree-sparse (`MaxSparse`). -/
theorem exists_maxSparse_of_sparse (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (T : Finset V)
    (h : Sparse G c T) : ∃ T' ⊆ T, (T.card : ℝ) ≤ 2 * T'.card ∧ MaxSparse G (4 * c) T' := by
  have hx : (cross G T T : ℝ) ≤ c * T.card * T.card := by
    have he : cross G T T = pairs G T := rfl
    rw [he]
    unfold Sparse at h
    have h0 : (0:ℝ) ≤ T.card := by positivity
    nlinarith [mul_nonneg hc h0]
  obtain ⟨T', hT', hcard, hsp⟩ := exists_half_sparseTo G hc T T hx
  refine ⟨T', hT', hcard, fun v hv => ?_⟩
  have h1 := hsp v hv
  have h2 : ((T'.filter (G.Adj v)).card : ℝ) ≤ (T.filter (G.Adj v)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hT')
  nlinarith [mul_le_mul_of_nonneg_left hcard hc]

/-- Rödl's theorem (max-degree form), from the memo's BNSS density theorem. -/
theorem rodl {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) : ∃ δ > (0 : ℝ), ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (S : Finset V), FreeOn H G S →
      ∃ T ⊆ S, δ * S.card ≤ T.card ∧ Restricted G ε T := by
  by_cases hα : 2 ≤ Fintype.card α
  · have hε' : 0 < ε / 4 := by positivity
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (ε / 4) < (3 / 2 : ℝ) ^ N :=
      pow_unbounded_of_one_lt _ (by norm_num)
    have hN' : 1 ≤ (3 / 2 : ℝ) ^ N * (ε / 4) := by
      rw [div_lt_iff₀ hε'] at hN; linarith
    refine ⟨((ε / 4 / 4) ^ Fintype.card α / (Fintype.card α : ℝ)) ^ (2 * N) / 2,
      by positivity, ?_⟩
    intro V _ _ G S hS
    have h4 : 4 * (ε / 4) = ε := by ring
    obtain ⟨T, hTS, hTc, hsp⟩ := densityProp_eps (V := V) hα hε' (by linarith) N hN' H G S hS
    rcases hsp with hsp | hsp
    · obtain ⟨T', hT', h1, h2⟩ := exists_maxSparse_of_sparse G hε'.le T hsp
      refine ⟨T', hT'.trans hTS, by linarith, Or.inl ?_⟩
      rwa [h4] at h2
    · obtain ⟨T', hT', h1, h2⟩ := exists_maxSparse_of_sparse Gᶜ hε'.le T hsp
      refine ⟨T', hT'.trans hTS, by linarith, Or.inr ?_⟩
      rwa [h4] at h2
  · refine ⟨1, one_pos, ?_⟩
    intro V _ _ G S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_refl _, by simp, Or.inl (by simp [MaxSparse])⟩
    · exfalso
      apply hS
      haveI : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩, fun _ => hv, ?_⟩
      ext a b
      obtain rfl := Subsingleton.elim a b
      simp

/-- A walk in `G[F]` from inside `X` to outside `X` crosses an edge of `G` from `X ∩ F` to
`F ∖ X`. To find an edge leaving a set along a path inside `F`. -/
theorem exists_adj_cross_of_reachable (G : SimpleGraph V) (F X : Finset V) {a b : V}
    (ha : a ∈ F) (hb : b ∈ F) (h : (G.induce (F : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (haX : a ∈ X) (hbX : b ∉ X) : ∃ c ∈ F, c ∈ X ∧ ∃ d ∈ F, d ∉ X ∧ G.Adj c d := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1 ∈ X} haX hbX
  refine ⟨d.toProd.1.1, d.toProd.1.2, hd1, d.toProd.2.1, d.toProd.2.2, hd2, ?_⟩
  have := d.adj
  simpa using this

/-- Cut criterion for connectivity of an induced subgraph: `G[T]` is connected iff `T` is
nonempty and every nonempty proper part `X` of `T` has an edge of `G` to `T ∖ X`. To use or
prove connectivity of `G.induce T` without walks. -/
theorem connected_induce_iff_cut (G : SimpleGraph V) (T : Finset V) :
    (G.induce (T : Set V)).Connected ↔ T.Nonempty ∧
      ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ a ∈ X, ∃ b ∈ T, b ∉ X ∧ G.Adj a b := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨v, hv⟩⟩ := hc.nonempty
      exact ⟨v, hv⟩
    · rintro X hXT ⟨a, ha⟩ ⟨b, hb⟩
      rw [Finset.mem_sdiff] at hb
      obtain ⟨c, -, hcX, d, hdT, hdX, hcd⟩ :=
        exists_adj_cross_of_reachable G T X (hXT ha) hb.1 (hc.preconnected _ _) ha hb.2
      exact ⟨c, hcX, d, hdT, hdX, hcd⟩
  · rintro ⟨⟨t, ht⟩, hcut⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨t, ht⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨w, hw⟩, hwr⟩ := hcon
    obtain ⟨a, haX, b, hbT, hbX, hab⟩ := hcut
      (T.filter (fun b => ∃ hb : b ∈ T,
        (G.induce (T : Set V)).Reachable ⟨t, ht⟩ ⟨b, hb⟩)) (filter_subset _ _)
      ⟨t, mem_filter.mpr ⟨ht, ht, Reachable.refl _⟩⟩
      ⟨w, Finset.mem_sdiff.mpr ⟨hw, fun h => hwr (mem_filter.mp h).2.2⟩⟩
    apply hbX
    obtain ⟨haT, ha', hreach⟩ := mem_filter.mp haX
    refine mem_filter.mpr ⟨hbT, hbT, hreach.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    simpa using hab

/-- The component of a connected `T ⊆ F` in `G[F]`: a connected `J` with `T ⊆ J ⊆ F` and no
edge of `G` from `J` to `F ∖ J`. To pass from a connected set to the whole component. -/
theorem exists_component (G : SimpleGraph V) (F T : Finset V) (hTF : T ⊆ F)
    (hT : (G.induce (T : Set V)).Connected) :
    ∃ J, T ⊆ J ∧ J ⊆ F ∧ (G.induce (J : Set V)).Connected ∧
      ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J := by
  rw [connected_induce_iff_cut] at hT
  obtain ⟨⟨t, ht⟩, hcutT⟩ := hT
  have htF := hTF ht
  set J := F.filter (fun b => ∃ hb : b ∈ F,
    (G.induce (F : Set V)).Reachable ⟨t, htF⟩ ⟨b, hb⟩) with hJ
  have hclosed : ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J := by
    intro a ha b hb hab
    obtain ⟨haF, ha', hreach⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hb, hb, hreach.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    simpa using hab
  have htJ : t ∈ J := mem_filter.mpr ⟨htF, htF, Reachable.refl _⟩
  refine ⟨J, ?_, filter_subset _ _, ?_, hclosed⟩
  · intro x hx
    by_contra hxJ
    obtain ⟨a, haX, b, hbT, hbX, hab⟩ := hcutT (T.filter (· ∈ J)) (filter_subset _ _)
      ⟨t, mem_filter.mpr ⟨ht, htJ⟩⟩ ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => hxJ (mem_filter.mp h).2⟩⟩
    exact hbX (mem_filter.mpr ⟨hbT, hclosed a (mem_filter.mp haX).2 b (hTF hbT) hab⟩)
  · rw [connected_induce_iff_cut]
    refine ⟨⟨t, htJ⟩, ?_⟩
    rintro X hXJ ⟨a, ha⟩ ⟨b, hb⟩
    rw [Finset.mem_sdiff] at hb
    obtain ⟨_, haF, hra⟩ := mem_filter.mp (hXJ ha)
    obtain ⟨_, hbF, hrb⟩ := mem_filter.mp hb.1
    obtain ⟨c, hcF, hcX, d, hdF, hdX, hcd⟩ :=
      exists_adj_cross_of_reachable G F X haF hbF (hra.symm.trans hrb) ha hb.2
    exact ⟨c, hcX, d, hclosed c (hXJ hcX) d hdF hcd, hdX, hcd⟩

/-- A single vertex induces a connected graph. -/
theorem connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  rw [connected_induce_iff_cut]
  refine ⟨singleton_nonempty v, ?_⟩
  rintro X hX ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := mem_singleton.mp (hX ha)
  have hb' := Finset.mem_sdiff.mp hb
  rw [mem_singleton.mp hb'.1, ← ha'] at hb'
  exact absurd ha hb'.2

/-- Bin extraction for closed sets: inside `S' ⊆ S` closed under `K`-edges (in `S`), if every
connected set has fewer than `m` vertices and `w ≤ |S'|`, some union `b ⊆ S'` of components
has `w ≤ |b| < w + m`. To group small components into blocks of a given size. -/
theorem exists_closed_bin (K : SimpleGraph V) (S S' : Finset V) (hS' : S' ⊆ S)
    (hcl : ∀ a ∈ S', ∀ c ∈ S, K.Adj a c → c ∈ S') {m w : ℝ}
    (hsmall : ∀ J ⊆ S, J.Nonempty → (K.induce (J : Set V)).Connected → (J.card : ℝ) < m)
    (hw : 0 < w) (hwS : w ≤ S'.card) :
    ∃ b ⊆ S', (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧ w ≤ b.card ∧ (b.card : ℝ) < w + m := by
  set cands := S'.powerset.filter
    (fun b => (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧ (b.card : ℝ) < w) with hcands
  have hempty : (∅ : Finset V) ∈ cands := by simp [hcands, hw]
  obtain ⟨b, hb, hmax⟩ := exists_max_image cands card ⟨∅, hempty⟩
  obtain ⟨hbS', hbcl, hbw⟩ : b ⊆ S' ∧ (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧
      (b.card : ℝ) < w := by
    simp only [hcands, mem_filter, mem_powerset] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2⟩
  obtain ⟨v, hv⟩ : (S' \ b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : S' ⊆ b := by rwa [sdiff_eq_empty_iff_subset] at h
    have := card_le_card this
    have : (S'.card : ℝ) ≤ b.card := by exact_mod_cast this
    linarith
  obtain ⟨hvS', hvb⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨J, hvJ, hJS', hJc, hJcl⟩ :=
    exists_component K S' {v} (singleton_subset_iff.mpr hvS') (connected_induce_singleton K v)
  have hvJ' : v ∈ J := hvJ (mem_singleton_self v)
  have hJclS : ∀ a ∈ J, ∀ c ∈ S, K.Adj a c → c ∈ J := fun a ha c hc hac =>
    hJcl a ha c (hcl a (hJS' ha) c hc hac) hac
  have hJm := hsmall J (hJS'.trans hS') ⟨v, hvJ'⟩ hJc
  have hdisj : Disjoint J b := by
    rw [Finset.disjoint_left]
    intro a haJ hab
    have hc := (connected_induce_iff_cut K J).mp hJc
    obtain ⟨x, hxX, y, hyJ, hyX, hxy⟩ := hc.2 (J.filter (· ∈ b)) (filter_subset _ _)
      ⟨a, mem_filter.mpr ⟨haJ, hab⟩⟩
      ⟨v, Finset.mem_sdiff.mpr ⟨hvJ', fun h => hvb (mem_filter.mp h).2⟩⟩
    exact hyX (mem_filter.mpr ⟨hyJ, hbcl x (mem_filter.mp hxX).2 y (hS' (hJS' hyJ)) hxy⟩)
  have hcard : (b ∪ J).card = b.card + J.card := card_union_of_disjoint hdisj.symm
  have hJpos : 0 < J.card := card_pos.mpr ⟨v, hvJ'⟩
  have hbJcl : ∀ a ∈ b ∪ J, ∀ c ∈ S, K.Adj a c → c ∈ b ∪ J := by
    intro a ha c hc hac
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ (hbcl a ha c hc hac)
    · exact mem_union_right _ (hJclS a ha c hc hac)
  refine ⟨b ∪ J, union_subset hbS' hJS', hbJcl, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hmem : b ∪ J ∈ cands := by
      simp only [hcands, mem_filter, mem_powerset]
      exact ⟨union_subset hbS' hJS', hbJcl, hlt⟩
    have := hmax _ hmem
    omega
  · rw [hcard]; push_cast; linarith

/-- Iterated bin extraction: `j + 1` disjoint closed blocks of size `≥ w` inside a closed `S'`
with `w + j (w + m) ≤ |S'|`, when every connected set has fewer than `m` vertices. -/
theorem exists_closed_blocks (K : SimpleGraph V) (S : Finset V) {m w : ℝ}
    (hsmall : ∀ J ⊆ S, J.Nonempty → (K.induce (J : Set V)).Connected → (J.card : ℝ) < m)
    (hw : 0 < w) (hm : 0 < m) (j : ℕ) :
    ∀ S' ⊆ S, (∀ a ∈ S', ∀ c ∈ S, K.Adj a c → c ∈ S') → w + j * (w + m) ≤ S'.card →
    ∃ B : ℕ → Finset V, (∀ i ≤ j, B i ⊆ S' ∧ (∀ a ∈ B i, ∀ c ∈ S, K.Adj a c → c ∈ B i) ∧
      w ≤ (B i).card) ∧ ∀ i ≤ j, ∀ i' ≤ j, i ≠ i' → Disjoint (B i) (B i') := by
  induction j with
  | zero =>
    intro S' _ hcl hcard
    refine ⟨fun _ => S', fun i _ => ⟨subset_refl _, hcl, by simpa using hcard⟩, ?_⟩
    intro i hi i' hi' hne
    omega
  | succ j ih =>
    intro S' hS' hcl hcard
    have hwS : w ≤ S'.card := by
      have : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (w + m) := by positivity
      linarith
    obtain ⟨b, hbS', hbcl, hbw, hbm⟩ := exists_closed_bin K S S' hS' hcl hsmall hw hwS
    have hcl'' : ∀ a ∈ S' \ b, ∀ c ∈ S, K.Adj a c → c ∈ S' \ b := by
      intro a ha c hc hac
      obtain ⟨haS', hab⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨hcl a haS' c hc hac, fun hcb => hab ?_⟩
      exact hbcl c hcb a (hS' haS') hac.symm
    have hcard'' : w + j * (w + m) ≤ (S' \ b).card := by
      rw [card_sdiff_of_subset hbS']
      have : (b.card : ℝ) ≤ S'.card := by exact_mod_cast card_le_card hbS'
      rw [Nat.cast_sub (card_le_card hbS')]
      push_cast at hcard
      linarith
    obtain ⟨B', hB', hB'd⟩ := ih (S' \ b) (sdiff_subset.trans hS') hcl'' hcard''
    refine ⟨fun i => if i = 0 then b else B' (i - 1), ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · simp only [h0, if_true]; exact ⟨hbS', hbcl, hbw⟩
      · simp only [h0, if_false]
        obtain ⟨h1, h2, h3⟩ := hB' (i - 1) (by omega)
        exact ⟨h1.trans sdiff_subset, h2, h3⟩
    · have hdb : ∀ i ≤ j, Disjoint b (B' i) := fun i hi =>
        Finset.disjoint_of_subset_right (hB' i hi).1 disjoint_sdiff
      intro i hi i' hi' hne
      by_cases h0 : i = 0 <;> by_cases h0' : i' = 0
      · omega
      · simp only [h0, h0', if_true, if_false]; exact hdb _ (by omega)
      · simp only [h0, h0', if_true, if_false]; exact (hdb _ (by omega)).symm
      · simp only [h0, h0', if_false]; exact hB'd _ (by omega) _ (by omega) (by omega)

/-- (4.1) No large anticonnected set (`Gᶜ[T]` connected) ⇒ a complete `(k, |S|/k²)`-blockade. -/
theorem lemma41 (G : SimpleGraph V) (S : Finset V) (k : ℕ) (hk : 2 ≤ k) :
    (∃ T ⊆ S, T.Nonempty ∧ (S.card : ℝ) ≤ k * T.card ∧ (Gᶜ.induce (T : Set V)).Connected) ∨
    ∃ B : ℕ → Finset V, IsBlk B k (S.card / (k : ℝ) ^ 2) S ∧ CompleteBlk G B k := by
  by_cases h : ∃ T ⊆ S, T.Nonempty ∧ (S.card : ℝ) ≤ k * T.card ∧
      (Gᶜ.induce (T : Set V)).Connected
  · exact Or.inl h
  right
  push_neg at h
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · refine ⟨fun _ => ∅, ⟨fun _ _ => empty_subset _, fun _ _ _ _ _ => disjoint_empty_left _,
      fun _ _ => by simp [hS0]⟩, fun _ _ _ _ _ a ha => absurd ha (notMem_empty a)⟩
  have hn : (0:ℝ) < S.card := by exact_mod_cast hSpos
  have hsmall : ∀ J ⊆ S, J.Nonempty → (Gᶜ.induce (J : Set V)).Connected →
      (J.card : ℝ) < S.card / k := by
    intro J hJS hJne hJc
    have := h J hJS hJne
    rw [lt_div_iff₀ hk0]
    by_contra hle
    push_neg at hle
    exact this (by linarith) hJc
  have hw : (0:ℝ) < S.card / (k : ℝ) ^ 2 := by positivity
  have hm : (0:ℝ) < S.card / k := by positivity
  have hsum : S.card / (k : ℝ) ^ 2 + ((k - 1 : ℕ) : ℝ) * (S.card / (k : ℝ) ^ 2 + S.card / k) ≤
      S.card := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    apply le_of_eq
    field_simp
    ring
  obtain ⟨B, hB, hBd⟩ := exists_closed_blocks Gᶜ S hsmall hw hm (k - 1) S (subset_refl _)
    (fun a _ c hc _ => hc) hsum
  refine ⟨B, ⟨fun i hi => (hB i (by omega)).1, fun i hi j hj hij => hBd i (by omega) j (by omega)
    hij, fun i hi => (hB i (by omega)).2.2⟩, ?_⟩
  intro i hi j hj hij a ha c hc
  have hdisj := hBd i (by omega) j (by omega) hij
  have hac : a ≠ c := fun hac => Finset.disjoint_left.mp hdisj ha (hac ▸ hc)
  by_contra hnadj
  have hcB : c ∈ B i := (hB i (by omega)).2.1 a ha c ((hB j (by omega)).1 hc)
    ((compl_adj G a c).mpr ⟨hac, hnadj⟩)
  exact Finset.disjoint_left.mp hdisj hcB hc

/-- `(1 - x) ^ ⌊1/x⌋ ≤ 1/2` for `0 < x < 1`: `⌊1/x⌋` steps that each remove an `x`-fraction
remove at least half. For greedy covering and random-sampling bounds. -/
theorem one_sub_pow_floor_inv_le {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ ⌊1 / x⌋₊ ≤ 1 / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hk : 1 / x < (⌊1 / x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkx : 1 ≤ ((⌊1 / x⌋₊ : ℝ) + 1) * x := by rw [div_lt_iff₀ hx] at hk; linarith
  have hy : 0 ≤ x / (1 - x) := by positivity
  have hky : 1 ≤ (⌊1 / x⌋₊ : ℝ) * (x / (1 - x)) := by
    rw [show (⌊1 / x⌋₊ : ℝ) * (x / (1 - x)) = ⌊1 / x⌋₊ * x / (1 - x) by ring, le_div_iff₀ h1x]
    linarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ x / (1 - x) by linarith) ⌊1 / x⌋₊
  have hprod : (1 - x) * (1 + x / (1 - x)) = 1 := by field_simp; ring
  have hpq : (1 - x) ^ ⌊1 / x⌋₊ * (1 + x / (1 - x)) ^ ⌊1 / x⌋₊ = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hpos : 0 ≤ (1 - x) ^ ⌊1 / x⌋₊ := by positivity
  nlinarith [mul_nonneg hpos (show (0:ℝ) ≤ (1 + x / (1 - x)) ^ ⌊1 / x⌋₊ - 2 by linarith)]

/-- Greedy covering: if every vertex of `B` has at least `x|A|` neighbours in a nonempty `A`,
then for every `k` some `A' ⊆ A` with at most `k` vertices leaves at most `(1-x)^k |B|` vertices
of `B` without a neighbour in `A'`. To dominate most of `B` with few vertices of `A`. -/
theorem exists_greedy_cover (G : SimpleGraph V) {x : ℝ} (hx1 : x ≤ 1) (A B : Finset V)
    (hA : A.Nonempty) (hB : ∀ b ∈ B, x * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) (k : ℕ) :
    ∃ A' ⊆ A, A'.card ≤ k ∧
      ((B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b)).card : ℝ) ≤ (1 - x) ^ k * B.card := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨A', hA', hcard, hR⟩ := ih
    set R := B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b) with hRdef
    have hsum : x * A.card * R.card ≤ ∑ a ∈ A, ((R.filter (G.Adj a)).card : ℝ) := by
      have hc := sum_card_filter_adj_comm G A R
      have hc' : ∑ a ∈ A, ((R.filter (G.Adj a)).card : ℝ) =
          ∑ b ∈ R, ((A.filter (G.Adj b)).card : ℝ) := by exact_mod_cast hc.symm
      rw [hc']
      have : ∑ b ∈ R, x * (A.card : ℝ) ≤ ∑ b ∈ R, ((A.filter (G.Adj b)).card : ℝ) :=
        sum_le_sum fun b hb => hB b (mem_filter.mp hb).1
      simpa [mul_comm] using this
    obtain ⟨a, ha, hbig⟩ : ∃ a ∈ A, x * R.card ≤ ((R.filter (G.Adj a)).card : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have := sum_lt_sum_of_nonempty hA hcon
      simp only [sum_const, nsmul_eq_mul] at this
      nlinarith
    refine ⟨insert a A', insert_subset ha hA', (card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : B.filter (fun b => ∀ a' ∈ insert a A', ¬ G.Adj a' b) =
        R.filter (fun b => ¬ G.Adj a b) := by
      ext b
      simp only [hRdef, mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    rw [hsub]
    have hsplit := card_filter_add_card_filter_not (s := R) (G.Adj a)
    have hsplit' : ((R.filter (G.Adj a)).card : ℝ) + (R.filter (fun b => ¬ G.Adj a b)).card =
        R.card := by exact_mod_cast hsplit
    have hx1' : 0 ≤ 1 - x := by linarith
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hR hx1']

/-- (4.2) Few apexes dominate half of `B`. -/
theorem lemma42 (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (A B : Finset V)
    (hA : A.Nonempty) (hB : ∀ b ∈ B, x * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) :
    ∃ A' ⊆ A, (A'.card : ℝ) ≤ 1 / x ∧
      (B.card : ℝ) ≤ 2 * (B.filter (fun b => ∃ a ∈ A', G.Adj a b)).card := by
  obtain ⟨A', hA', hcard, hR⟩ := exists_greedy_cover G (by linarith) A B hA hB ⌊1 / x⌋₊
  refine ⟨A', hA', ?_, ?_⟩
  · calc (A'.card : ℝ) ≤ ⌊1 / x⌋₊ := by exact_mod_cast hcard
      _ ≤ 1 / x := Nat.floor_le (by positivity)
  · have hsplit := card_filter_add_card_filter_not (s := B)
      (fun b => ∃ a ∈ A', G.Adj a b)
    have hsplit' : ((B.filter (fun b => ∃ a ∈ A', G.Adj a b)).card : ℝ) +
        (B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b)).card = B.card := by
      push_neg at hsplit
      exact_mod_cast hsplit
    have hp := one_sub_pow_floor_inv_le hx (by linarith)
    have hB0 : (0:ℝ) ≤ B.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp hB0]

/-- An induced path `v₀ v₁ v₂ v₃ v₄` inside `S` (the four path edges present, the six other
pairs non-adjacent) contradicts `P5`-freeness on `S`. To finish a proof that builds an induced
`P5`; distinctness follows from the adjacencies. -/
theorem not_freeOn_path5 (G : SimpleGraph V) (S : Finset V) {v₀ v₁ v₂ v₃ v₄ : V}
    (h0 : v₀ ∈ S) (h1 : v₁ ∈ S) (h2 : v₂ ∈ S) (h3 : v₃ ∈ S) (h4 : v₄ ∈ S)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃) (n04 : ¬ G.Adj v₀ v₄) (n13 : ¬ G.Adj v₁ v₃)
    (n14 : ¬ G.Adj v₁ v₄) (n24 : ¬ G.Adj v₂ v₄) : ¬ FreeOn (pathGraph 5) G S := by
  have d01 : v₀ ≠ v₁ := e01.ne
  have d12 : v₁ ≠ v₂ := e12.ne
  have d23 : v₂ ≠ v₃ := e23.ne
  have d34 : v₃ ≠ v₄ := e34.ne
  have d02 : v₀ ≠ v₂ := fun h => n03 (h ▸ e23)
  have d03 : v₀ ≠ v₃ := fun h => n13 (h ▸ e01.symm)
  have d04 : v₀ ≠ v₄ := fun h => n14 (h ▸ e01.symm)
  have d13 : v₁ ≠ v₃ := fun h => n03 (h ▸ e01)
  have d14 : v₁ ≠ v₄ := fun h => n04 (h ▸ e01)
  have d24 : v₂ ≠ v₄ := fun h => n14 (h ▸ e12)
  intro hF
  apply hF
  refine ⟨⟨![v₀, v₁, v₂, v₃, v₄], ?_⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj] <;>
      first
        | exact e01 | exact e12 | exact e23 | exact e34
        | exact e01.symm | exact e12.symm | exact e23.symm | exact e34.symm
        | exact n02 | exact n03 | exact n04 | exact n13 | exact n14 | exact n24
        | exact fun h => n02 h.symm | exact fun h => n03 h.symm | exact fun h => n04 h.symm
        | exact fun h => n13 h.symm | exact fun h => n14 h.symm | exact fun h => n24 h.symm

/-- Big component or anticomplete pair: a set `F` contains a connected `J` with `|F| ≤ 2|J|` and
no edge from `J` to `F ∖ J`, or two disjoint anticomplete subsets of size `≥ |F|/4`. (4.1 with
`k = 2` in the complement, then the whole component.) -/
theorem big_component_or_anti (G : SimpleGraph V) (F : Finset V) :
    (∃ J ⊆ F, (F.card : ℝ) ≤ 2 * J.card ∧ (G.induce (J : Set V)).Connected ∧
      ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J) ∨
    ∃ A ⊆ F, ∃ B ⊆ F, Disjoint A B ∧ (F.card : ℝ) / 4 ≤ A.card ∧ (F.card : ℝ) / 4 ≤ B.card ∧
      Anticomplete G A B := by
  rcases lemma41 Gᶜ F 2 le_rfl with ⟨T, hTF, -, hcard, hTc⟩ | ⟨B, hB, hC⟩
  · rw [compl_compl] at hTc
    obtain ⟨J, hTJ, hJF, hJc, hJcl⟩ := exists_component G F T hTF hTc
    refine Or.inl ⟨J, hJF, ?_, hJc, hJcl⟩
    have : (T.card : ℝ) ≤ J.card := by exact_mod_cast card_le_card hTJ
    push_cast at hcard
    linarith
  · right
    have h4 : (F.card : ℝ) / ((2:ℕ) : ℝ) ^ 2 = F.card / 4 := by norm_num
    refine ⟨B 0, hB.sub 0 (by norm_num), B 1, hB.sub 1 (by norm_num),
      hB.disj 0 (by norm_num) 1 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
    · rw [← h4]; exact hB.card 0 (by norm_num)
    · rw [← h4]; exact hB.card 1 (by norm_num)
    · intro a ha b hb hab
      exact ((compl_adj G a b).mp
        (hC 0 (by norm_num) 1 (by norm_num) (by norm_num) a ha b hb)).2 hab

/-- (4.4) A sparse `P5`-free set has an anticomplete pair of linear size. -/
theorem lemma44 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn (pathGraph 5) G S)
    (h2 : 2 ≤ S.card) (hsp : MaxSparse G (1 / 32) S) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (S.card : ℝ) / 32 ≤ A.card ∧ (S.card : ℝ) / 32 ≤ B.card ∧
      Anticomplete G A B := by
  have hdeg : ∀ x ∈ S, ∀ X ⊆ S, ((X.filter (G.Adj x)).card : ℝ) ≤ S.card / 32 := by
    intro x hx X hX
    have := hsp x hx
    have h' : ((X.filter (G.Adj x)).card : ℝ) ≤ (S.filter (G.Adj x)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hX)
    linarith
  have hfin : ∀ F ⊆ S, (S.card : ℝ) / 8 ≤ F.card → (∃ A ⊆ F, ∃ B ⊆ F, Disjoint A B ∧
      (F.card : ℝ) / 4 ≤ A.card ∧ (F.card : ℝ) / 4 ≤ B.card ∧ Anticomplete G A B) →
      ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (S.card : ℝ) / 32 ≤ A.card ∧
        (S.card : ℝ) / 32 ≤ B.card ∧ Anticomplete G A B := by
    rintro F hFS hF ⟨A, hA, B, hB, hAB, hAc, hBc, hanti⟩
    exact ⟨A, hA.trans hFS, B, hB.trans hFS, hAB, by linarith, by linarith, hanti⟩
  by_cases hS32 : (S.card : ℝ) < 32
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hna : ¬ G.Adj a b := by
      intro hadj
      have h1 := hdeg a ha S (subset_refl _)
      have : 0 < (S.filter (G.Adj a)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩⟩
      have : (1:ℝ) ≤ (S.filter (G.Adj a)).card := by exact_mod_cast this
      linarith
    refine ⟨{a}, singleton_subset_iff.mpr ha, {b}, singleton_subset_iff.mpr hb,
      disjoint_singleton.mpr hab, ?_, ?_, ?_⟩
    · rw [card_singleton]; push_cast; linarith
    · rw [card_singleton]; push_cast; linarith
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx hy
      exact hna
  push_neg at hS32
  rcases big_component_or_anti G S with ⟨F, hFS, hFc, hFconn, -⟩ | hanti
  swap
  · exact hfin S (subset_refl _) (by linarith) hanti
  have hFcut := (connected_induce_iff_cut G F).mp hFconn
  obtain ⟨v, hvF⟩ := hFcut.1
  obtain ⟨A, hA⟩ : ∃ A, A = F.filter (G.Adj v) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = F \ insert v A := ⟨_, rfl⟩
  have hAc : (A.card : ℝ) ≤ S.card / 32 := hA ▸ hdeg v (hFS hvF) F hFS
  have hF'v : ∀ x ∈ F', x ∈ F ∧ x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx
    rw [hF', Finset.mem_sdiff, mem_insert, hA, mem_filter] at hx
    tauto
  have hF'c : (S.card : ℝ) * 14 / 32 ≤ F'.card := by
    have h1 : F.card ≤ F'.card + (insert v A).card := hF' ▸ card_le_card_sdiff_add_card
    have h2 : (insert v A).card ≤ A.card + 1 := card_insert_le _ _
    have : (F.card : ℝ) ≤ F'.card + A.card + 1 := by
      exact_mod_cast (by omega : F.card ≤ F'.card + A.card + 1)
    linarith
  have hF'S : F' ⊆ S := fun x hx => hFS (hF'v x hx).1
  rcases big_component_or_anti G F' with ⟨J, hJF', hJc, hJconn, hJcl⟩ | hanti
  swap
  · exact hfin F' hF'S (by linarith) hanti
  have hJcut := (connected_induce_iff_cut G J).mp hJconn
  have hJF : J ⊆ F := fun x hx => (hF'v x (hJF' hx)).1
  have hvJ : v ∉ J := fun h => (hF'v v (hJF' h)).2.1 rfl
  obtain ⟨z0, hz0J, u, huF, huJ, hz0u⟩ :=
    hFcut.2 J hJF hJcut.1 ⟨v, Finset.mem_sdiff.mpr ⟨hvF, hvJ⟩⟩
  have huF' : u ∉ F' := fun h => huJ (hJcl z0 hz0J u h hz0u)
  have hvu : G.Adj v u := by
    rw [hF', Finset.mem_sdiff, mem_insert, hA, mem_filter] at huF'
    push_neg at huF'
    rcases huF' huF with h | h
    · rw [h] at hz0u
      exact absurd hz0u.symm (hF'v z0 (hJF' hz0J)).2.2
    · exact h.2
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = J.filter (G.Adj u) := ⟨_, rfl⟩
  have hz0B : z0 ∈ Bs := hBs ▸ mem_filter.mpr ⟨hz0J, hz0u.symm⟩
  have hBc : (Bs.card : ℝ) ≤ S.card / 32 := hBs ▸ hdeg u (hFS huF) J (hJF.trans hFS)
  obtain ⟨J2, hJ2⟩ : ∃ J2, J2 = J \ Bs := ⟨_, rfl⟩
  have hJ2J : J2 ⊆ J := hJ2 ▸ sdiff_subset
  have hJ2c : (S.card : ℝ) * 6 / 32 ≤ J2.card := by
    have h1 : J.card ≤ J2.card + Bs.card := hJ2 ▸ card_le_card_sdiff_add_card
    have : (J.card : ℝ) ≤ J2.card + Bs.card := by exact_mod_cast h1
    linarith
  rcases big_component_or_anti G J2 with ⟨J', hJ'J2, hJ'c, hJ'conn, hJ'cl⟩ | hanti
  swap
  · exact hfin J2 (hJ2J.trans (hJF.trans hFS)) (by linarith) hanti
  have hJ'cut := (connected_induce_iff_cut G J').mp hJ'conn
  have hJ'J : J' ⊆ J := hJ'J2.trans hJ2J
  have hJ'B : ∀ x ∈ J', x ∉ Bs := fun x hx => by
    have := hJ'J2 hx
    rw [hJ2, Finset.mem_sdiff] at this
    exact this.2
  have hz0J' : z0 ∉ J' := fun h => hJ'B z0 h hz0B
  obtain ⟨z1, hz1J', w, hwJ, hwJ', hz1w⟩ :=
    hJcut.2 J' hJ'J hJ'cut.1 ⟨z0, Finset.mem_sdiff.mpr ⟨hz0J, hz0J'⟩⟩
  have hwB : w ∈ Bs := by
    by_contra hwB
    exact hwJ' (hJ'cl z1 hz1J' w (hJ2 ▸ Finset.mem_sdiff.mpr ⟨hwJ, hwB⟩) hz1w)
  have huw : G.Adj u w := by rw [hBs, mem_filter] at hwB; exact hwB.2
  obtain ⟨z2, hz2J', hz2⟩ : ∃ z2 ∈ J', ¬ G.Adj w z2 := by
    by_contra hcon
    push_neg at hcon
    have hfil : J'.filter (G.Adj w) = J' := filter_true_of_mem hcon
    have := hdeg w (hFS (hJF hwJ)) J' (hJ'J.trans (hJF.trans hFS))
    rw [hfil] at this
    linarith
  obtain ⟨z, hzX, z', hz'J', hz'X, hzz'⟩ := hJ'cut.2 (J'.filter (G.Adj w)) (filter_subset _ _)
    ⟨z1, mem_filter.mpr ⟨hz1J', hz1w.symm⟩⟩
    ⟨z2, Finset.mem_sdiff.mpr ⟨hz2J', fun h => hz2 (mem_filter.mp h).2⟩⟩
  obtain ⟨hzJ', hwz⟩ := mem_filter.mp hzX
  have hwz' : ¬ G.Adj w z' := fun h => hz'X (mem_filter.mpr ⟨hz'J', h⟩)
  have hnu : ∀ x ∈ J', ¬ G.Adj u x := fun x hx h =>
    hJ'B x hx (hBs ▸ mem_filter.mpr ⟨hJ'J hx, h⟩)
  have hnv : ∀ x ∈ J, ¬ G.Adj v x := fun x hx => (hF'v x (hJF' hx)).2.2
  exact absurd hS (not_freeOn_path5 G S (hFS hvF) (hFS huF) (hFS (hJF hwJ))
    (hFS (hJF (hJ'J hzJ'))) (hFS (hJF (hJ'J hz'J'))) hvu huw hwz hzz' (hnv w hwJ)
    (hnv z (hJ'J hzJ')) (hnv z' (hJ'J hz'J')) (hnu z hzJ') (hnu z' hz'J') hwz')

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
