/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.erha89`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-erha89.md).

Status: in progress (Section 1 done). 次: Work 節 2（`bipartite_lemma`、スケッチ (A)）。
-/
import FormalConjectures.ErdosProblems.«61»

/-
Proof sketch (Erdős–Hajnal 1989, following Fox–Sudakov, "Induced Ramsey-type theorems",
arXiv:0706.4112, §2, but ending with a Turán-type bound instead of Erdős–Szemerédi).
Densities use ordered pairs: `pairs G S` = #{(x, y) ∈ S × S | G.Adj x y}, and
`Sparse G ε S` means `pairs G S ≤ ε · |S| (|S| - 1)`. Note pairs G S + pairs Gᶜ S = |S|(|S|-1).
(A) Bipartite lemma (FS Lemma 2.1 via Lemma 4.1): H on k ≥ 2 vertices, G with no induced H in
    S, |S| ≥ 2, 0 < ε ≤ 1/2: disjoint A, B ⊆ S with |A|, |B| ≥ ε^(k-1)|S|/k, and every a ∈ A has
    ≤ ε|B| neighbours in B in G, or every a ∈ A has ≤ ε|B| neighbours in B in Gᶜ.
    Proof: split S into k parts V_1..V_k; greedily pick v_1 ∈ V_1, …, shrinking V_j to the
    H-pattern neighbourhood of v_i (neighbours if ij ∈ H, non-neighbours otherwise); a step
    fails on ≥ half of V_i ⇒ pigeonhole gives A (≥ |V_i|/(2k)) and B = some V_j; if no step
    fails, v_1..v_k is an induced H. (For |S| < k², singletons A = {a}, B = {b} work.)
(B) Averaging: a sparse set has a sparse subset of every smaller size (delete a vertex of
    maximum degree inside S: density does not increase).
(C) Recursion (FS Lemma 2.2): DensityProp (3ε₁/2) ε₂ δ₁ ∧ DensityProp ε₁ (3ε₂/2) δ₂ ⇒
    DensityProp ε₁ ε₂ ((min ε₁ ε₂ / 4)^k / k · min δ₁ δ₂). In S take A, B by (A) with ε/4;
    in the G-case find A' ⊆ A (dense in Gᶜ: done, or sparse 3ε₁/2) and trim it by (B) to the
    fixed size a = ⌈δ₁ L / 2⌉ (L = the lower bound of (A) on |A|, |B|) BEFORE choosing B₁ =
    {b ∈ B | ≤ (ε/2) a neighbours in A'} (|B₁| ≥ |B|/2), then B' ⊆ B₁ likewise (|B'| ≥ a),
    trimmed to size a; pairs(A' ∪ B') ≤ 3ε₁ a(a-1) + ε₁ a² ≤ ε₁ · 2a(2a - 1). The Gᶜ-case is
    the same for Gᶜ, Hᶜ (`freeOn_compl`).
(D) DensityProp ε₁ ε₂ 1 when ε₁ + ε₂ ≥ 1; iterating (C) N = 2⌈log(1/ε)/log(3/2)⌉ times gives
    DensityProp ε ε (((ε/4)^k/k)^N).
(E) Turán-type: a set T with pairs G T ≤ ε|T|(|T|-1) has an independent set of size
    ≥ |T| / (2(2ε|T| + 1)) (at most half of T has degree > 2ε|T| inside T; greedy on the rest).
(F) ε = exp(-a √(log n)) with a small in terms of k: |T| ≥ ((ε/4)^k/k)^N n ≥ √n, so a clique or an
    independent set of size ≥ min(√n, 1/ε)/2 ≥ exp(c √(log n)) for large n.
-/

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61EHDogfood

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered pairs of adjacent vertices inside `S`. -/
noncomputable def pairs (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- `S` has (ordered-pair) edge density at most `ε` in `G`. -/
def Sparse (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  (pairs G S : ℝ) ≤ ε * ((S.card : ℝ) * ((S.card : ℝ) - 1))

/-- `G` has no induced copy of `H` inside `S`. -/
def FreeOn (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ ∃ g : α ↪ V, (∀ a, g a ∈ S) ∧ H = G.comap g

/-- Every `H`-free (inside `S`) graph has a subset of `S` of relative size `δ` that is sparse in
`G` (density `ε₁`) or in `Gᶜ` (density `ε₂`). -/
def DensityProp (V α : Type*) [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (ε₁ ε₂ δ : ℝ) : Prop :=
  ∀ (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V), FreeOn H G S →
    ∃ T ⊆ S, δ * S.card ≤ T.card ∧ (Sparse G ε₁ T ∨ Sparse Gᶜ ε₂ T)

/-! ### Section 1: basics -/

theorem FreeOn.mono {H : SimpleGraph α} {G : SimpleGraph V} {S T : Finset V} (h : FreeOn H G S)
    (hT : T ⊆ S) : FreeOn H G T := by
  rintro ⟨g, hg, hH⟩
  exact h ⟨g, fun a => hT (hg a), hH⟩

/-- Pulling back the complement along an embedding is the complement of the pullback. -/
theorem comap_compl_embedding (G : SimpleGraph V) (g : α ↪ V) :
    Gᶜ.comap g = (G.comap g)ᶜ := by
  ext a b
  simp [g.injective.ne_iff]

theorem freeOn_compl {H : SimpleGraph α} {G : SimpleGraph V} {S : Finset V} :
    FreeOn Hᶜ Gᶜ S ↔ FreeOn H G S := by
  unfold FreeOn
  simp only [comap_compl_embedding, compl_inj_iff]

theorem pairs_add_pairs_compl (G : SimpleGraph V) (S : Finset V) :
    pairs G S + pairs Gᶜ S = S.card * (S.card - 1) := by
  unfold pairs
  have hd : Disjoint ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2))
      ((S ×ˢ S).filter (fun p => Gᶜ.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_filter] at h1 h2
    exact ((compl_adj G _ _).1 h2.2).2 h1.2
  have : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∪
      (S ×ˢ S).filter (fun p => Gᶜ.Adj p.1 p.2) = S.offDiag := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_filter, mem_product, mem_offDiag, compl_adj]
    constructor
    · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, hne, -⟩)
      · exact ⟨hx, hy, h.ne⟩
      · exact ⟨hx, hy, hne⟩
    · rintro ⟨hx, hy, hne⟩
      tauto
  have h := card_union_of_disjoint hd
  rw [this, offDiag_card] at h
  rw [Nat.mul_sub_one]
  convert h.symm

/-- A set with at most one element is sparse for every `ε`. -/
theorem sparse_of_card_le_one {G : SimpleGraph V} {ε : ℝ} {T : Finset V} (hT : T.card ≤ 1) :
    Sparse G ε T := by
  unfold Sparse pairs
  have h0 : ((T ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp
    rw [mem_product] at hp
    rw [card_le_one.1 hT x hp.1 y hp.2]
    exact G.irrefl
  rw [h0]
  interval_cases h : T.card <;> simp

/-- Deleting `v` from `S` leaves the pairs of `S` avoiding `v`. -/
theorem pairs_erase (G : SimpleGraph V) (S : Finset V) (v : V) :
    pairs G (S.erase v) =
      (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
  unfold pairs
  congr 1
  ext p
  simp only [mem_filter, mem_product, mem_erase]
  tauto

/-- Double counting: `∑ v ∈ S, pairs G (S.erase v) = (|S| - 2) · pairs G S`. -/
theorem sum_pairs_erase (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, pairs G (S.erase v) = (S.card - 2) * pairs G S := by
  simp_rw [pairs_erase, card_filter]
  rw [sum_comm, mul_comm, pairs]
  refine sum_const_nat fun p hp => ?_
  rw [mem_filter] at hp
  obtain ⟨hp, hadj⟩ := hp
  · rw [← card_filter]
    have : S.filter (fun v => p.1 ≠ v ∧ p.2 ≠ v) = (S.erase p.1).erase p.2 := by
      ext v
      simp only [mem_filter, mem_erase]
      tauto
    rw [mem_product] at hp
    rw [this, card_erase_of_mem (mem_erase.2 ⟨hadj.ne.symm, hp.2⟩), card_erase_of_mem hp.1]
    omega

/-- A sparse set with at least two elements has a vertex whose deletion keeps it sparse. -/
theorem exists_erase_sparse {G : SimpleGraph V} {ε : ℝ} {S : Finset V} (hS : Sparse G ε S)
    (h2 : 2 ≤ S.card) : ∃ v ∈ S, Sparse G ε (S.erase v) := by
  by_contra hcon
  push_neg at hcon
  have hne : S.Nonempty := card_pos.1 (by omega)
  have hlt : ∑ v ∈ S, ε * (((S.card : ℝ) - 1) * ((S.card : ℝ) - 1 - 1)) <
      ∑ v ∈ S, (pairs G (S.erase v) : ℝ) := by
    refine sum_lt_sum_of_nonempty hne fun v hv => ?_
    have := hcon v hv
    unfold Sparse at this
    rw [card_erase_of_mem hv, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_pairs_erase, Nat.cast_mul,
    Nat.cast_sub h2] at hlt
  unfold Sparse at hS
  have hn2 : (0 : ℝ) ≤ (S.card : ℝ) - 2 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
    linarith
  have := mul_le_mul_of_nonneg_left hS hn2
  push_cast at hlt
  nlinarith

/-- (B) A sparse set has a sparse subset of every smaller size. -/
theorem exists_subset_card_eq_sparse {G : SimpleGraph V} {ε : ℝ} {S : Finset V}
    (hS : Sparse G ε S) {t : ℕ} (ht : t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧ Sparse G ε T := by
  rcases le_or_gt t 1 with h1 | h1
  · obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq ht
    exact ⟨T, hTS, hT, sparse_of_card_le_one (hT ▸ h1)⟩
  obtain ⟨k, hk⟩ : ∃ k, S.card = t + k := ⟨S.card - t, by omega⟩
  induction k generalizing S with
  | zero => exact ⟨S, subset_rfl, by omega, hS⟩
  | succ k ih =>
    obtain ⟨v, hv, hv'⟩ := exists_erase_sparse hS (by omega)
    obtain ⟨T, hT, hTc, hTs⟩ :=
      ih hv' (by rw [card_erase_of_mem hv]; omega) (by rw [card_erase_of_mem hv]; omega)
    exact ⟨T, hT.trans (erase_subset _ _), hTc, hTs⟩

/-! ### Section 2: (A) the bipartite lemma -/

theorem bipartite_lemma (hk : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) (hS : 2 ≤ S.card)
    (hfree : FreeOn H G S) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      ε ^ (Fintype.card α - 1) * S.card / Fintype.card α ≤ A.card ∧
      ε ^ (Fintype.card α - 1) * S.card / Fintype.card α ≤ B.card ∧
      ((∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ε * B.card) ∨
       (∀ a ∈ A, ((B.filter (Gᶜ.Adj a)).card : ℝ) ≤ ε * B.card)) := by
  sorry

/-! ### Section 3: (C), (D) the density theorem -/

theorem densityProp_mono {ε₁ ε₂ δ δ' : ℝ} (h : DensityProp V α ε₁ ε₂ δ) (hδ : δ' ≤ δ) :
    DensityProp V α ε₁ ε₂ δ' := by
  sorry

theorem densityProp_one {ε₁ ε₂ : ℝ} (h : 1 ≤ ε₁ + ε₂) : DensityProp V α ε₁ ε₂ 1 := by
  sorry

theorem densityProp_step (hk : 2 ≤ Fintype.card α) {ε₁ ε₂ δ₁ δ₂ : ℝ} (h1 : 0 < ε₁)
    (h2 : 0 < ε₂) (h1' : ε₁ ≤ 1 / 2) (h2' : ε₂ ≤ 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hP1 : DensityProp V α (3 / 2 * ε₁) ε₂ δ₁) (hP2 : DensityProp V α ε₁ (3 / 2 * ε₂) δ₂) :
    DensityProp V α ε₁ ε₂
      ((min ε₁ ε₂ / 4) ^ Fintype.card α / Fintype.card α * min δ₁ δ₂) := by
  sorry

/-- (D) The density theorem with an explicit number `N` of steps. -/
theorem densityProp_eps (hk : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (N : ℕ) (hN : 1 ≤ (3 / 2 : ℝ) ^ N * ε) :
    DensityProp V α ε ε (((ε / 4) ^ Fintype.card α / Fintype.card α) ^ (2 * N)) := by
  sorry

/-! ### Section 4: (E) Turán-type bound and (F) the conclusion -/

theorem exists_indep_of_sparse {G : SimpleGraph V} {ε : ℝ} (hε : 0 ≤ ε) {T : Finset V}
    (hT : Sparse G ε T) :
    ∃ I ⊆ T, G.IsIndepSet (I : Set V) ∧ (T.card : ℝ) / (2 * (2 * ε * T.card + 1)) ≤ I.card := by
  sorry

theorem erha89 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (log n))) := by
  sorry

end Erdos61EHDogfood
