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

Next: Work section 3 (dense graphs are not RSL), then 6.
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

/-- Handshake lemma with the edge count as `Set.ncard` (no `Fintype` instance on the edge
set to match). -/
theorem sum_degrees_eq_two_mul_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
  rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  -- the resident environment may pick another `Fintype` instance on the edge set
  congr <;> exact Subsingleton.elim _ _

/-- Handshake bound: a graph on `n` vertices without isolated vertices has `n ≤ 2 e`. -/
theorem card_le_two_mul_ncard_edgeSet {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hH : ∀ v, 0 < H.degree v) :
    Fintype.card V ≤ 2 * H.edgeSet.ncard := by
  classical
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v, H.degree v := Finset.sum_le_sum fun v _ => hH v
    _ = 2 * H.edgeSet.ncard := sum_degrees_eq_two_mul_ncard H

/-- A forest has a leaf in every nonempty vertex set: some `x ∈ A` has at most one neighbour
in `A`. To order the vertices of a forest so that each has at most one earlier neighbour. -/
theorem exists_le_one_nbr_of_isAcyclic {α : Type*} {F : SimpleGraph α} (hF : F.IsAcyclic)
    (A : Finset α) (hA : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, F.Adj x y → F.Adj x z → y = z := by
  classical
  by_contra hne
  push Not at hne
  have : Nonempty (A : Set α) := hA.to_subtype
  have h1 := (hF.induce (A : Set α)).ncard_edgeSet_add_one_le_card
  have h2 := sum_degrees_eq_two_mul_ncard (F.induce (A : Set α))
  have h3 : ∀ v, 2 ≤ (F.induce (A : Set α)).degree v := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := hne x hx
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.2 ⟨⟨y, hy⟩, by simpa using hxy, ⟨z, hz⟩,
      by simpa using hxz, fun h => hyz (congrArg Subtype.val h)⟩
  have h4 : 2 * Fintype.card (A : Set α) ≤ ∑ v, (F.induce (A : Set α)).degree v := by
    calc 2 * Fintype.card (A : Set α) = ∑ _v : (A : Set α), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => h3 v
  rw [Nat.card_eq_fintype_card] at h1
  omega

/-- Greedy embedding of a forest: if every vertex of a nonempty set `S` has at least
`card α - 1` neighbours in `S`, then any finite part `A` of the forest `F` maps injectively
into `S` preserving adjacency. -/
theorem exists_injOn_hom_of_isAcyclic {α β : Type*} [Fintype α] [DecidableEq β]
    {F : SimpleGraph α} (hF : F.IsAcyclic) {C : SimpleGraph β} [DecidableRel C.Adj]
    {S : Finset β} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, Fintype.card α - 1 ≤ #{w ∈ S | C.Adj v w}) (A : Finset α) :
    ∃ f : α → β, Set.InjOn f A ∧ (∀ a ∈ A, f a ∈ S) ∧
      ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj (f a) (f b) := by
  classical
  induction hk : A.card generalizing A with
  | zero =>
    rw [Finset.card_eq_zero] at hk
    subst hk
    exact ⟨fun _ => hS.choose, by simp, by simp, by simp⟩
  | succ k ih =>
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hleaf⟩ := exists_le_one_nbr_of_isAcyclic hF A hAne
    set A' := A.erase x
    have hA' : A'.card = k := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨f, hinj, hmem, hadj⟩ := ih A' hA'
    have hAt : A.card ≤ Fintype.card α := Finset.card_le_univ A
    have himg : (A'.image f).card ≤ k := hA' ▸ Finset.card_image_le
    -- choose the image `y` of `x`
    obtain ⟨y, hyS, hyimg, hyadj⟩ : ∃ y ∈ S, y ∉ A'.image f ∧
        ∀ u ∈ A', F.Adj x u → C.Adj (f u) y := by
      by_cases hu : ∃ u ∈ A', F.Adj x u
      · obtain ⟨u, hu, hxu⟩ := hu
        have huS := hmem u hu
        obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := (A'.image f).erase (f u)) (t := {w ∈ S | C.Adj (f u) w}) (by
            have := hdeg _ huS
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem f hu)]
            have : 1 ≤ k := hA' ▸ Finset.card_pos.2 ⟨u, hu⟩
            omega)
        simp only [Finset.mem_filter] at hy
        refine ⟨y, hy.1, fun hy' => hyn (Finset.mem_erase.2 ⟨fun h => ?_, hy'⟩), ?_⟩
        · subst h; exact C.irrefl hy.2
        · intro u' hu' hxu'
          have : u' = u := hleaf u' (Finset.mem_of_mem_erase hu') u
            (Finset.mem_of_mem_erase hu) hxu' hxu
          subst this; exact hy.2
      · push Not at hu
        obtain ⟨v, hv⟩ := hS
        have h1 : #{w ∈ S | C.Adj v w} ≤ (S.erase v).card :=
          Finset.card_le_card fun w hw => by
            simp only [Finset.mem_filter] at hw
            exact Finset.mem_erase.2 ⟨fun h => C.irrefl (h ▸ hw.2), hw.1⟩
        rw [Finset.card_erase_of_mem hv] at h1
        have h2 := hdeg v hv
        have h3 : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hv⟩
        obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := A'.image f) (t := S) (by omega)
        exact ⟨y, hy, hyn, fun u hu' hxu => absurd hxu (hu u hu')⟩
    have hyimg' : ∀ a ∈ A', f a ≠ y := fun a ha h => hyimg (h ▸ Finset.mem_image_of_mem f ha)
    have hcases : ∀ a ∈ A, a = x ∨ (a ≠ x ∧ a ∈ A') := fun a ha => by
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.mem_erase.2 ⟨h, ha⟩⟩
    refine ⟨fun a => if a = x then y else f a, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only at hab
      rcases hcases a ha with rfl | ⟨hax, ha'⟩ <;> rcases hcases b hb with rfl | ⟨hbx, hb'⟩
      · rfl
      · simp only [↓reduceIte, hbx] at hab; exact absurd hab.symm (hyimg' b hb')
      · simp only [↓reduceIte, hax] at hab; exact absurd hab (hyimg' a ha')
      · simp only [hax, hbx, ↓reduceIte] at hab; exact hinj ha' hb' hab
    · intro a ha
      rcases hcases a ha with rfl | ⟨hax, ha'⟩
      · simpa using hyS
      · simpa [hax] using hmem a ha'
    · intro a ha b hb hab
      rcases hcases a ha with rfl | ⟨hax, ha'⟩ <;> rcases hcases b hb with rfl | ⟨hbx, hb'⟩
      · exact absurd hab F.irrefl
      · simpa [hbx] using (hyadj b hb' hab).symm
      · simpa [hax] using hyadj a ha' hab.symm
      · simpa [hax, hbx] using hadj a ha' b hb' hab

/-- A forest `F` is contained in every graph that has a nonempty vertex set `S` in which every
vertex has at least `card α - 1` neighbours. -/
theorem isContained_of_isAcyclic_of_degree {α β : Type*} [Fintype α] [DecidableEq β]
    {F : SimpleGraph α} (hF : F.IsAcyclic) {C : SimpleGraph β} [DecidableRel C.Adj]
    {S : Finset β} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, Fintype.card α - 1 ≤ #{w ∈ S | C.Adj v w}) : F.IsContained C := by
  obtain ⟨f, hinj, -, hadj⟩ := exists_injOn_hom_of_isAcyclic hF hS hdeg Finset.univ
  exact ⟨⟨⟨f, fun h => hadj _ (Finset.mem_univ _) _ (Finset.mem_univ _) h⟩,
    fun a b hab => hinj (by simp) (by simp) hab⟩⟩

/-- Greedy independent set: if every nonempty vertex set has a vertex with at most `t - 1`
neighbours in it (`t ≥ 1`), then every set of at least `t k` vertices contains an independent
set of `k` vertices (a clique of the complement). -/
theorem exists_isClique_compl_of_degenerate {β : Type*} [DecidableEq β] {C : SimpleGraph β}
    [DecidableRel C.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hlow : ∀ S : Finset β, S.Nonempty → ∃ v ∈ S, #{w ∈ S | C.Adj v w} + 1 ≤ t) (k : ℕ) :
    ∀ S : Finset β, t * k ≤ S.card → ∃ I ⊆ S, Cᶜ.IsClique (I : Set β) ∧ k ≤ I.card := by
  induction k with
  | zero => exact fun S _ => ⟨∅, Finset.empty_subset _, by simp, le_rfl⟩
  | succ k ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.1 (by nlinarith)
    obtain ⟨v, hv, hvdeg⟩ := hlow S hSne
    set S' := (S.erase v).filter (fun w => ¬ C.Adj v w)
    have hcard : S.card ≤ S'.card + #{w ∈ S | C.Adj v w} + 1 := by
      calc S.card ≤ (insert v (S' ∪ {w ∈ S | C.Adj v w})).card :=
            Finset.card_le_card fun w hw => by
              by_cases h1 : w = v
              · simp [h1]
              · by_cases h2 : C.Adj v w
                · simp [hw, h2]
                · simp [S', hw, h1, h2]
        _ ≤ (S' ∪ {w ∈ S | C.Adj v w}).card + 1 := Finset.card_insert_le _ _
        _ ≤ _ := by have := Finset.card_union_le S' {w ∈ S | C.Adj v w}; omega
    obtain ⟨I, hIS, hI, hkI⟩ := ih S' (by rw [Nat.mul_succ] at hS; omega)
    have hvI : v ∉ I := fun h => by simpa [S'] using hIS h
    refine ⟨insert v I, Finset.insert_subset hv (hIS.trans
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))), ?_, ?_⟩
    · rw [Finset.coe_insert, isClique_insert]
      refine ⟨hI, fun b hb hvb => ?_⟩
      have := hIS hb
      simp only [S', Finset.mem_filter] at this
      exact (compl_adj C v b).2 ⟨hvb, this.2⟩
    · rw [Finset.card_insert_of_notMem hvI]; omega

theorem isRamseySizeLinear_of_isAcyclic {α : Type*} [Fintype α] (F : SimpleGraph α)
    (hF : F.IsAcyclic) : F.IsRamseySizeLinear := by
  classical
  set t := Fintype.card α
  refine ⟨2 * t + 1, by positivity, fun n H _ hH => ?_⟩
  have hn := card_le_two_mul_ncard_edgeSet H hH
  rw [Fintype.card_fin] at hn
  have hR : graphRamsey F H ≤ t * n := by
    apply Nat.sInf_le
    intro C
    by_cases hC : F.IsContained C
    · exact Or.inl hC
    right
    rcases Nat.eq_zero_or_pos t with ht | ht
    · have : IsEmpty α := Fintype.card_eq_zero_iff.1 ht
      exact absurd ⟨⟨⟨isEmptyElim, fun {a} => isEmptyElim a⟩, fun a => isEmptyElim a⟩⟩ hC
    have hlow : ∀ S : Finset (Fin (t * n)), S.Nonempty →
        ∃ v ∈ S, #{w ∈ S | C.Adj v w} + 1 ≤ t := by
      intro S hS
      by_contra h
      push Not at h
      exact hC (isContained_of_isAcyclic_of_degree hF hS fun v hv => by have := h v hv; omega)
    obtain ⟨I, -, hI, hk⟩ := exists_isClique_compl_of_degenerate ht hlow n Finset.univ (by simp)
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hk
    have hK : (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ :=
      (not_cliqueFree_iff_top_isContained n).1 fun h => h J ⟨hI.subset hJI, hJ⟩
    exact (isContained_top_iff.2 ⟨Function.Embedding.refl _⟩).trans hK
  have : graphRamsey F H ≤ (2 * t + 1) * H.edgeSet.ncard := by nlinarith
  exact_mod_cast this


/-! ### Section 2: dense graphs of large girth -/

/-- Expected number of the sets `τ i` (`i ∈ I`) contained in a random subset `S` of `U` (each
element with probability `p`): `E #{i ∈ I | τ i ⊆ S} = ∑ i ∈ I, p ^ #(τ i)`. First moment for
counting forbidden configurations. -/
theorem sum_wt_mul_card_filter_subset {α ι : Type*} [DecidableEq α] {U : Finset α} (p : ℝ)
    (I : Finset ι) (τ : ι → Finset α) (hτ : ∀ i ∈ I, τ i ⊆ U) :
    ∑ S ∈ U.powerset, wt U p S * (#{i ∈ I | τ i ⊆ S} : ℝ) = ∑ i ∈ I, p ^ (τ i).card := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, sum_wt_superset (hτ i hi)]

/-- A cycle has as many distinct edges as its length. -/
theorem card_edges_toFinset_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.edges.toFinset.card = c.length := by
  rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]

open scoped Classical in
/-- The cycles of length `k` in the complete graph on `Fin M`, with their base vertex. -/
noncomputable def topCycles (M k : ℕ) : Finset (Σ u : Fin M, (⊤ : SimpleGraph (Fin M)).Walk u u) :=
  Finset.univ.sigma fun u => ((⊤ : SimpleGraph (Fin M)).finsetWalkLength k u u).filter (·.IsCycle)

/-- There are at most `M ^ k` cycles of length `k` (with a base vertex) on `M` vertices: a
cycle is determined by its first `k` vertices. -/
theorem card_topCycles_le (M k : ℕ) : #(topCycles M k) ≤ M ^ k := by
  classical
  have := Finset.card_le_card_of_injOn (s := topCycles M k) (t := Finset.univ)
    (fun x => fun i : Fin k => x.2.getVert i) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using this
  rintro ⟨u, c⟩ hc ⟨w, d⟩ hd h
  simp only [topCycles, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
    mem_finsetWalkLength_iff, true_and] at hc hd
  have hk := hc.2.three_le_length
  have h' := fun i : Fin k => congrFun h i
  simp only at h'
  have huw : u = w := by
    have := h' ⟨0, by omega⟩
    simpa using this
  subst huw
  have : c = d := Walk.ext_getVert_le_length (by rw [hc.1, hd.1]) fun i hi => by
    rcases Nat.lt_or_ge i k with hik | hik
    · exact h' ⟨i, hik⟩
    · have h1 : i = c.length := by omega
      have h2 : i = d.length := by omega
      rw [h1, Walk.getVert_length, show c.length = d.length by omega, Walk.getVert_length]
  subst this
  rfl

theorem exists_dense_girth (g : ℕ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 3 * m ≤ G.edgeSet.ncard ∧
      ∀ (v : Fin m) (c : G.Walk v v), c.IsCycle → g ≤ c.length := by
  classical
  set M := 8 + g * 8 ^ g with hM
  have hM8 : 8 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set p : ℝ := 8 / M with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hMpos]; exact_mod_cast hM8
  set U : Finset (Sym2 (Fin M)) := Finset.univ.filter fun e => ¬ e.IsDiag with hU
  set I := (Finset.range g).sigma (topCycles M) with hI
  set τ : (Σ _ : ℕ, Σ u : Fin M, (⊤ : SimpleGraph (Fin M)).Walk u u) → Finset (Sym2 (Fin M)) :=
    fun i => i.2.2.edges.toFinset with hτ
  have hτU : ∀ i ∈ I, τ i ⊆ U := fun i _ e he => by
    simp only [hτ, List.mem_toFinset] at he
    simpa [hU] using SimpleGraph.not_isDiag_of_mem_edgeSet _ (Walk.edges_subset_edgeSet _ he)
  -- the expected number of edges
  have hE1 : ∑ S ∈ U.powerset, wt U p S * (S.card : ℝ) = U.card * p := by
    have h := sum_wt_mul_card_filter_subset (U := U) p U (fun e => {e}) (fun e he => by simpa)
    simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    congr 3
    simp only [Finset.singleton_subset_iff, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hS]
  -- the expected number of short cycles
  have hE2 : ∑ S ∈ U.powerset, wt U p S * (#{i ∈ I | τ i ⊆ S} : ℝ) ≤ g * 8 ^ g := by
    rw [sum_wt_mul_card_filter_subset p I τ hτU, hI, Finset.sum_sigma]
    calc ∑ k ∈ Finset.range g, ∑ x ∈ topCycles M k, p ^ (τ ⟨k, x⟩).card
        = ∑ k ∈ Finset.range g, (#(topCycles M k) : ℝ) * p ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl (g := fun _ => p ^ k), Finset.sum_const, nsmul_eq_mul]
          intro x hx
          simp only [topCycles, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            mem_finsetWalkLength_iff, true_and] at hx
          simp only [hτ, card_edges_toFinset_of_isCycle hx.2, hx.1]
      _ ≤ ∑ k ∈ Finset.range g, (8 : ℝ) ^ g := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ g := (Finset.mem_range.1 hk).le
          calc (#(topCycles M k) : ℝ) * p ^ k ≤ (M : ℝ) ^ k * p ^ k := by
                gcongr; exact_mod_cast card_topCycles_le M k
            _ = 8 ^ k := by rw [← mul_pow, hp, mul_div_cancel₀ _ hMpos.ne']
            _ ≤ 8 ^ g := pow_le_pow_right₀ (by norm_num) hk'
      _ = g * 8 ^ g := by simp
  have hUcard : (U.card : ℝ) = M * (M - 1) / 2 := by
    rw [hU, ← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin,
      Nat.cast_choose_two]
  obtain ⟨S, hSU, hS⟩ := exists_sum_wt_le U hp0 hp1
    (fun S => (S.card : ℝ) - #{i ∈ I | τ i ⊆ S})
  simp only [mul_sub, Finset.sum_sub_distrib, hE1] at hS
  rw [Finset.mem_powerset] at hSU
  have hmean : (U.card : ℝ) * p = 4 * (M - 1) := by
    rw [hUcard, hp]; field_simp; ring
  have hbig : 3 * M + #{i ∈ I | τ i ⊆ S} ≤ S.card := by
    have : (3 * M : ℝ) + #{i ∈ I | τ i ⊆ S} ≤ S.card := by
      have hMr : (M : ℝ) = 8 + g * 8 ^ g := by rw [hM]; push_cast; ring
      linarith
    exact_mod_cast this
  -- delete one edge of each short cycle in `S`
  set R := ({i ∈ I | τ i ⊆ S}).image fun i => s(i.2.1, i.2.2.getVert 1) with hR
  set G := SimpleGraph.fromEdgeSet ((S \ R : Finset (Sym2 (Fin M))) : Set (Sym2 (Fin M)))
    with hGdef
  have hG : G.edgeSet = ((S \ R : Finset (Sym2 (Fin M))) : Set (Sym2 (Fin M))) := by
    rw [hGdef, edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
    intro he
    have := hSU (Finset.mem_sdiff.1 he).1
    simpa [hU] using this
  refine ⟨M, G, ?_, ?_⟩
  · rw [hG, Set.ncard_coe_finset]
    have h1 := Finset.card_le_card_sdiff_add_card (s := S) (t := R)
    have h2 : #R ≤ #{i ∈ I | τ i ⊆ S} := Finset.card_image_le
    omega
  · intro v c hc
    by_contra hlt
    push Not at hlt
    set c' := c.mapLe (le_top : G ≤ ⊤) with hc'def
    have hc' : c'.IsCycle := hc.mapLe _
    have hmemI : (⟨c.length, ⟨v, c'⟩⟩ :
        Σ _ : ℕ, Σ u : Fin M, (⊤ : SimpleGraph (Fin M)).Walk u u) ∈ I := by
      simp only [hI, Finset.mem_sigma, Finset.mem_range, topCycles, Finset.mem_univ,
        Finset.mem_filter, mem_finsetWalkLength_iff, true_and]
      exact ⟨hlt, by rw [hc'def, Walk.length_mapLe], hc'⟩
    have hsub : τ ⟨c.length, ⟨v, c'⟩⟩ ⊆ S := fun e he => by
      simp only [hτ, List.mem_toFinset, hc'def, Walk.edges_mapLe_eq_edges] at he
      have := c.edges_subset_edgeSet he
      rw [hG] at this
      exact (Finset.mem_sdiff.1 this).1
    have hRmem : s(v, c.getVert 1) ∈ R := by
      rw [hR]
      refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hmemI, hsub⟩, ?_⟩
      simp [hc'def, Walk.mapLe, Walk.getVert_map]
    have hadj := c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
    rw [Walk.getVert_zero, zero_add] at hadj
    have : s(v, c.getVert 1) ∈ G.edgeSet := hadj
    rw [hG] at this
    exact (Finset.mem_sdiff.1 this).2 hRmem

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
