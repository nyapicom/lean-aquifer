/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/79.lean (Apache-2.0):
`Erdos79.erdos_79`, there are arbitrarily large minimally non-Ramsey-size-linear graphs
(Wigderson, arXiv:2409.05931, Theorem 1; non-constructive).

Proof plan (Wigderson's argument, with the Lovász local lemma replaced by first-moment deletion
because we choose the host graph dense enough):
1. Weighted sums over edge sets: `wt U p S = p ^ #S * (1 - p) ^ (#U - #S)` is the law of a
   random subset of `U` (each element with probability `p`). Total 1, `P(T ⊆ S) = p ^ #T`,
   `P(T ∩ S = ∅) = (1 - p) ^ #T`, and some outcome is at most (at least) the mean.
2. `exists_dense_girth`: for every `g` there is a graph with no cycle shorter than `g` and at
   least `3 · (number of vertices)` edges. Deletion: `G(M, D/M)` with `D = 8` has expected
   `D (M - 1) / 2` edges and at most `D ^ g` closed injective sequences of length `< g`; an
   outcome with `#edges - #short cycles ≥ mean`, minus one edge per short cycle.
3. `not_isRamseySizeLinear_of_dense`: `3 v ≤ e(G)` ⇒ `G` is not RSL, witness `H = K_n`.
   `G(M, 1/q)`, `q = 2 ^ s`, `M = q ^ 3`, `n = 2 ^ (s + 1) * (3 s + 1) + 1`:
   `E[#copies of G] ≤ M ^ v q ^ (-e) ≤ 1`, `E[#independent n-sets] ≤ M ^ n (1/2) ^ ⌊C(n,2)/q⌋`
   (`(1 - 1/q) ^ q ≤ 1/2`); an outcome with `X + (M/2 + 1) Y < M/2 + 1` has `Y = 0`, `X ≤ M/2`;
   delete a vertex per copy: `R(G, K_n) > M / 2 > c · C(n, 2)` for `s` large.
4. `isRamseySizeLinear_of_isAcyclic`: forests are RSL. A graph `C` on `N ≥ t · 2m` vertices
   without the forest `F` (`t` vertices) has in every vertex set a vertex of degree `≤ t - 2`
   inside it (min degree `≥ t - 1` ⇒ greedy leaf-by-leaf embedding of `F`), so a greedy
   independent set of size `≥ N / t ≥ 2m ≥ v(H)`, and `H ⊑ Cᶜ`. Constant `c = 2 t`.
5. Bookkeeping: the set in `graphRamsey` is nonempty (memo `exists_isNClique_or_compl`),
   RSL passes to contained graphs and isomorphic graphs.
6. `erdos_79`: host `G0` from 2 with girth `≥ max N 3`, not RSL by 3; a minimal non-RSL
   subgraph `G` of `G0` (finite poset). `G` is not a forest (4), so it has a cycle, of length
   `≥ N`, so `≥ N` vertices; proper subgraphs are RSL by minimality. Transport to `Fin n`.

Next: Work section 4 (forests are RSL), then 2, 3, 6.
-/
import FormalConjectures.ErdosProblems.«79»
import AquiferMemo.Ramsey

open SimpleGraph Finset

namespace Erdos79Minimal

/-! ### Section 1: random subsets as weighted sums -/

/-- The probability of the outcome `S` when each element of `U` is taken with probability
`p`. -/
noncomputable def wt {α : Type*} (U : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

theorem wt_nonneg {α : Type*} (U S : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ wt U p S := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem sum_wt {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, wt U p S = 1 := by
  simp only [wt]
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

theorem sum_wt_superset {α : Type*} [DecidableEq α] {U T : Finset α} (hT : T ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset with T ⊆ S, wt U p S = p ^ T.card := by
  rw [← mul_one (p ^ T.card), ← sum_wt (U \ T) p, Finset.mul_sum]
  apply Finset.sum_nbij' (fun S => S \ T) (fun R => R ∪ T)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact Finset.sdiff_subset_sdiff hS.1 le_rfl
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
    exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hT, Finset.subset_union_right⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_powerset] at hR
    exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR sdiff_disjoint)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSU, hTS⟩ := hS
    have h1 : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
    have h2 : (U \ T).card = U.card - T.card := Finset.card_sdiff_of_subset hT
    have h3 := Finset.card_le_card hTS
    have h4 := Finset.card_le_card hSU
    simp only [wt, h1, h2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h4
    rw [hm, hk]
    simp only [Nat.add_sub_cancel_left]
    rw [show T.card + k + m - T.card = k + m by omega, Nat.add_sub_cancel_left, pow_add]
    ring

/-- For `S ⊆ U`, the weight of `S` with parameter `p` is the weight of its complement `U \ S`
with parameter `1 - p` (swap the roles of taken and not taken). -/
theorem wt_compl {α : Type*} [DecidableEq α] {U S : Finset α} (hS : S ⊆ U) (p : ℝ) :
    wt U p S = wt U (1 - p) (U \ S) := by
  have h1 : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hS
  have h2 := Finset.card_le_card hS
  simp only [wt, h1, sub_sub_cancel]
  rw [Nat.sub_sub_self h2, mul_comm]

theorem sum_wt_disjoint {α : Type*} [DecidableEq α] {U T : Finset α} (hT : T ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset with Disjoint T S, wt U p S = (1 - p) ^ T.card := by
  rw [← sum_wt_superset hT (1 - p)]
  apply Finset.sum_nbij' (fun S => U \ S) (fun S => U \ S)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.2 ⟨hT, hS.2⟩⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.sdiff_subset, Finset.disjoint_sdiff.mono_left hS.2⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact wt_compl hS.1 p

theorem exists_le_sum_wt {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    ∃ S ∈ U.powerset, f S ≤ ∑ T ∈ U.powerset, wt U p T * f T := by
  obtain ⟨S, hS, hmin⟩ := U.powerset.exists_min_image f ⟨∅, Finset.empty_mem_powerset U⟩
  refine ⟨S, hS, ?_⟩
  calc f S = ∑ T ∈ U.powerset, wt U p T * f S := by rw [← Finset.sum_mul, sum_wt, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun T hT =>
      mul_le_mul_of_nonneg_left (hmin T hT) (wt_nonneg U T hp0 hp1)

theorem exists_sum_wt_le {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    ∃ S ∈ U.powerset, ∑ T ∈ U.powerset, wt U p T * f T ≤ f S := by
  obtain ⟨S, hS, hmax⟩ := U.powerset.exists_max_image f ⟨∅, Finset.empty_mem_powerset U⟩
  refine ⟨S, hS, ?_⟩
  calc _ ≤ ∑ T ∈ U.powerset, wt U p T * f S := Finset.sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_left (hmax T hT) (wt_nonneg U T hp0 hp1)
    _ = f S := by rw [← Finset.sum_mul, sum_wt, one_mul]

/-! ### Section 5: bookkeeping on `graphRamsey` and `IsRamseySizeLinear` -/

/-- The set in `graphRamsey` is nonempty (finite Ramsey). -/
theorem graphRamsey_set_nonempty {α β : Type*} [Fintype α] [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}.Nonempty := by
  set k := Fintype.card α + Fintype.card β
  refine ⟨4 ^ k, fun C => ?_⟩
  have hα : G.IsContained (⊤ : SimpleGraph (Fin k)) :=
    isContained_top_iff.2 ⟨(Fintype.equivFin α).toEmbedding.trans
      (Fin.castLEEmb (by omega))⟩
  have hβ : H.IsContained (⊤ : SimpleGraph (Fin k)) :=
    isContained_top_iff.2 ⟨(Fintype.equivFin β).toEmbedding.trans
      (Fin.castLEEmb (by omega))⟩
  rcases AquiferMemo.exists_ramsey k (by simp) C with h | h
  · exact Or.inl (hα.trans ((not_cliqueFree_iff_top_isContained k).1 h))
  · exact Or.inr (hβ.trans ((not_cliqueFree_iff_top_isContained k).1 h))

/-- A graph contained in an RSL graph is RSL. -/
theorem IsRamseySizeLinear.of_isContained {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β} (h : G'.IsContained G)
    (hG : G.IsRamseySizeLinear) : G'.IsRamseySizeLinear := by
  obtain ⟨c, hc, hG⟩ := hG
  refine ⟨c, hc, fun n H _ hH => le_trans ?_ (hG n H hH)⟩
  exact_mod_cast csInf_le_csInf' (graphRamsey_set_nonempty G H) <| by
    intro _ hm C; exact (hm C).imp_left h.trans

/-! ### Section 4: forests are Ramsey size linear -/

theorem isRamseySizeLinear_of_isAcyclic {α : Type*} [Fintype α] (F : SimpleGraph α)
    (hF : F.IsAcyclic) : F.IsRamseySizeLinear := by
  sorry

/-! ### Section 2: dense graphs of large girth -/

theorem exists_dense_girth (g : ℕ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 3 * m ≤ G.edgeSet.ncard ∧
      ∀ (v : Fin m) (c : G.Walk v v), c.IsCycle → g ≤ c.length := by
  sorry

/-! ### Section 3: dense graphs are not Ramsey size linear -/

/-- A witness on `Fin M` (no copy of `G`, no independent `n`-set) gives
`M < graphRamsey G K_n`. -/
theorem lt_graphRamsey_top {α : Type*} [Fintype α] {G : SimpleGraph α} {M n : ℕ}
    (C : SimpleGraph (Fin M)) (hG : ¬ G.IsContained C)
    (hK : ¬ (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ) :
    M < graphRamsey G (⊤ : SimpleGraph (Fin n)) := by
  sorry

theorem not_isRamseySizeLinear_of_dense {α : Type*} [Fintype α] (G : SimpleGraph α)
    (h : 3 * Fintype.card α ≤ G.edgeSet.ncard) : ¬ G.IsRamseySizeLinear := by
  sorry

/-! ### Section 6: the theorem -/

open scoped Classical in
theorem erdos_79 : ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
    ¬ G.IsRamseySizeLinear ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear := by
  sorry

end Erdos79Minimal
