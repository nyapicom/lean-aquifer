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

Done (2026-12-11): verify L1. Sections 1 and 4 helpers moved to memos Bernoulli and Ramsey.
-/
import FormalConjectures.ErdosProblems.«79»
import AquiferMemo.Ramsey
import AquiferMemo.Bernoulli

open SimpleGraph Finset AquiferMemo

namespace Erdos79Minimal

/-! ### Section 1: random subsets as weighted sums (moved to memo `Bernoulli`) -/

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
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧ 3 * m ≤ G.edgeSet.ncard ∧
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
  refine ⟨M, G, by omega, ?_, ?_⟩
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
  have key : ∀ m, (∀ C : SimpleGraph (Fin m), G.IsContained C ∨
      (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ) → M < m := by
    intro m hm
    by_contra hle
    push Not at hle
    let f : Fin m ↪ Fin M := Fin.castLEEmb hle
    rcases hm (C.comap f) with h | h
    · exact hG (h.trans ⟨(Embedding.comap f C).toCopy⟩)
    · refine hK (h.trans ?_)
      have : (C.comap f)ᶜ = Cᶜ.comap f := by
        ext a b
        simp [compl_adj, f.injective.ne_iff]
      rw [this]
      exact ⟨(Embedding.comap f Cᶜ).toCopy⟩
  exact key _ (Nat.sInf_mem (graphRamsey_set_nonempty G (⊤ : SimpleGraph (Fin n))))

/-- First moment for copies of a graph in the random graph `G(M, p)`: for a set `E` of
non-diagonal pairs on `α` (the edges of a graph `G`), the expected number of embeddings
`φ : α ↪ Fin M` sending every pair of `E` into the random edge set is at most
`M ^ #α * p ^ #E`. -/
theorem sum_wt_mul_card_copies_le {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (Sym2 α))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) {M : ℕ} (U : Finset (Sym2 (Fin M)))
    (hU : ∀ e : Sym2 (Fin M), ¬ e.IsDiag → e ∈ U) {p : ℝ} (hp0 : 0 ≤ p) :
    ∑ S ∈ U.powerset, wt U p S *
        (#{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} : ℝ) ≤
      (M : ℝ) ^ Fintype.card α * p ^ #E := by
  have h := sum_wt_mul_card_filter_subset (U := U) p (Finset.univ : Finset (α ↪ Fin M))
    (fun φ => E.map φ.sym2Map) ?_
  · have h2 : ∑ S ∈ U.powerset, wt U p S * (#{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} : ℝ) =
        ∑ φ : α ↪ Fin M, p ^ #(E.map φ.sym2Map) := by
      -- the decidability instances here and in the general lemma differ (`rw` times out)
      convert h using 5
    rw [h2]
    simp only [Finset.card_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow M _
  · intro φ _ e he
    simp only [Finset.mem_map, Function.Embedding.sym2Map_apply] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hU _ (by rw [Sym2.isDiag_map φ.injective]; exact hE e' he')

/-- First moment for independent sets in the random graph `G(M, p)`: the expected number of
`n`-sets of `Fin M` containing no random edge is `C(M, n) * (1 - p) ^ C(n, 2)`. -/
theorem sum_wt_mul_card_indep_eq {M : ℕ} (U : Finset (Sym2 (Fin M)))
    (hU : ∀ e : Sym2 (Fin M), ¬ e.IsDiag → e ∈ U) (n : ℕ) (p : ℝ) :
    ∑ S ∈ U.powerset, wt U p S *
        (#{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
          Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S} : ℝ) =
      (M.choose n : ℝ) * (1 - p) ^ n.choose 2 := by
  have h := sum_wt_mul_card_filter_disjoint (U := U) p
    (Finset.powersetCard n (Finset.univ : Finset (Fin M)))
    (fun A => A.offDiag.image (Function.uncurry Sym2.mk)) ?_
  · have h2 : ∑ S ∈ U.powerset, wt U p S *
        (#{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
          Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S} : ℝ) =
        ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)),
          (1 - p) ^ #(A.offDiag.image (Function.uncurry Sym2.mk)) := by
      convert h using 5
    rw [h2, Finset.sum_congr rfl (g := fun _ => (1 - p) ^ n.choose 2), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro A hA
    rw [Sym2.card_image_offDiag, (Finset.mem_powersetCard.1 hA).2]
  · intro A _ e he
    simp only [Finset.mem_image, Finset.mem_offDiag] at he
    obtain ⟨⟨a, b⟩, ⟨-, -, hab⟩, rfl⟩ := he
    exact hU _ (by simpa using hab)

/-- The random graph `G(M, 1/q)` with `q = 2 ^ (s + 1)`, `M = 4 · 8 ^ s` (so `M q⁻³ = 1/2`) has,
with positive probability, no copy of a graph `G` with `e(G) ≥ 3 v(G) ≥ 3` and no independent
set of `n = 2 q (3 s + 3) + 1` vertices: `R(G, K_n) > M`. -/
theorem lt_graphRamsey_top_of_dense {α : Type*} [Fintype α] (G : SimpleGraph α)
    (hv : 0 < Fintype.card α) (h : 3 * Fintype.card α ≤ G.edgeSet.ncard) (s : ℕ) :
    4 * 8 ^ s < graphRamsey G (⊤ : SimpleGraph (Fin (4 * 2 ^ s * (3 * s + 3) + 1))) := by
  classical
  set M := 4 * 8 ^ s with hM
  set n := 4 * 2 ^ s * (3 * s + 3) + 1 with hn
  set q : ℕ := 2 * 2 ^ s with hq
  have hq1 : 1 ≤ q := by rw [hq]; have := Nat.one_le_two_pow (n := s); omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  set p : ℝ := 1 / q with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hqpos]; exact_mod_cast hq1
  have h8 : (8 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set U : Finset (Sym2 (Fin M)) := Finset.univ.filter fun e => ¬ e.IsDiag with hU
  have hUmem : ∀ e : Sym2 (Fin M), ¬ e.IsDiag → e ∈ U := fun e he => by simp [hU, he]
  set E : Finset (Sym2 α) := Finset.univ.filter (· ∈ G.edgeSet) with hE
  have hEcard : #E = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [hE]
  have hEdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (by simpa [hE] using he)
  -- expected number of copies of `G`
  have hX : ∑ S ∈ U.powerset, wt U p S * (#{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} : ℝ) ≤
      1 / 2 := by
    refine (sum_wt_mul_card_copies_le E hEdiag U hUmem hp0).trans ?_
    set v := Fintype.card α
    calc (M : ℝ) ^ v * p ^ #E ≤ (M : ℝ) ^ v * p ^ (3 * v) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 (hEcard ▸ h)) (by positivity)
      _ = ((M : ℝ) * p ^ 3) ^ v := by rw [pow_mul, mul_pow]
      _ = (1 / 2) ^ v := by
          congr 1
          rw [hM, hp, hq]; push_cast; rw [h8]; field_simp; ring
      _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hv.ne'
  -- expected number of independent `n`-sets
  have hY : ∑ S ∈ U.powerset, wt U p S *
      (#{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
        Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S} : ℝ) ≤ 1 / 4 := by
    rw [sum_wt_mul_card_indep_eq U hUmem n p]
    set k := 3 * s + 3
    have hchoose : n.choose 2 = q * (n * k) := by
      rw [Nat.choose_two_right, show n - 1 = 2 * (q * k) by rw [hn, hq]; ring_nf; omega,
        show n * (2 * (q * k)) = 2 * (q * (n * k)) by ring, Nat.mul_div_cancel_left _ two_pos]
    have h2n : 2 ≤ n := by
      rw [hn]; have : 0 < 4 * 2 ^ s * k := by positivity
      omega
    have hhalf : (1 / 2 : ℝ) ^ k = 1 / (8 * 8 ^ s) := by
      rw [one_div_pow]; congr 1
      rw [show k = 3 * (s + 1) by ring, pow_mul]; norm_num; ring
    calc (M.choose n : ℝ) * (1 - p) ^ n.choose 2 ≤ (M : ℝ) ^ n * ((1 - p) ^ q) ^ (n * k) := by
          rw [hchoose, pow_mul]
          gcongr
          exact_mod_cast Nat.choose_le_pow M n
      _ ≤ (M : ℝ) ^ n * ((1 / 2) ^ k) ^ n := by
          rw [show ((1 / 2 : ℝ) ^ k) ^ n = (1 / 2) ^ (n * k) by rw [← pow_mul, mul_comm]]
          gcongr
          exact one_sub_inv_pow_le_half hq1
      _ = (1 / 2) ^ n := by
          rw [← mul_pow, hhalf, hM]; congr 1; push_cast; field_simp; ring
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2n
      _ = 1 / 4 := by norm_num
  -- an outcome with no copy and no independent `n`-set
  obtain ⟨S, hSU, hS⟩ := exists_le_sum_wt U hp0 hp1 fun S =>
    (#{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} : ℝ) +
      #{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
        Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S}
  simp only [mul_add, Finset.sum_add_distrib] at hS
  have hlt : ((#{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} +
      #{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
        Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S} : ℕ) : ℝ) < 1 := by
    push_cast; linarith
  have hlt' := Nat.cast_lt_one.1 hlt
  have hX0 : #{φ : α ↪ Fin M | E.map φ.sym2Map ⊆ S} = 0 := by omega
  have hY0 : #{A ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) |
      Disjoint (A.offDiag.image (Function.uncurry Sym2.mk)) S} = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hX0 hY0
  apply lt_graphRamsey_top (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin M))))
  · rintro ⟨f⟩
    refine hX0 (x := f.toEmbedding) (Finset.mem_univ _) fun e he => ?_
    simp only [Finset.mem_map, Function.Embedding.sym2Map_apply] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := by simpa [hE] using he'
      have := f.toHom.map_adj hab
      rw [fromEdgeSet_adj] at this
      exact this.1
  · rintro ⟨f⟩
    refine hY0 (x := Finset.univ.map f.toEmbedding) ?_ ?_
    · simp [Finset.mem_powersetCard]
    · rw [Finset.disjoint_left]
      intro e he heS
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_map, Finset.mem_univ,
        true_and] at he
      obtain ⟨⟨a, b⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hxy⟩, rfl⟩ := he
      have hne : x ≠ y := fun h => hxy (h ▸ rfl)
      have := f.toHom.map_adj ((top_adj x y).2 hne)
      rw [compl_adj, fromEdgeSet_adj] at this
      exact this.2 ⟨heS, this.1⟩

/-- The arithmetic of Section 3: `C(n, 2)` with `n = 4 · 2 ^ s (3 s + 3) + 1` is
`O(s² 4 ^ s)`, so for every constant `c` some `s` has `c · C(n, 2) < 4 · 8 ^ s`. -/
theorem exists_mul_choose_two_lt (c : ℝ) :
    ∃ s : ℕ, c * ((4 * 2 ^ s * (3 * s + 3) + 1).choose 2 : ℕ) < 4 * (8 : ℝ) ^ s := by
  rcases le_or_gt c 0 with hc | hc
  · exact ⟨0, by
      have : c * ((4 * 2 ^ 0 * (3 * 0 + 3) + 1).choose 2 : ℕ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _)
      linarith⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (r := 2) (by norm_num)
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually (gt_mem_nhds (a := 1 / (180 * c))
    (by positivity))).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨s, ?_⟩
  set t := 2 ^ s with ht
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  set k := 3 * s + 3 with hk
  have hk6 : k ≤ 6 * s := by omega
  have hN : (4 * t * k + 1).choose 2 ≤ 720 * s ^ 2 * t ^ 2 := by
    have hk1 : 1 ≤ t * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (4 * t * k + 1).choose 2 ≤ (4 * t * k + 1) * (4 * t * k) := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]; exact Nat.div_le_self _ _
      _ ≤ (5 * (t * k)) * (4 * (t * k)) := by
          rw [show 4 * t * k = 4 * (t * k) by ring]; gcongr; omega
      _ = 20 * t ^ 2 * k ^ 2 := by ring
      _ ≤ 20 * t ^ 2 * (6 * s) ^ 2 := by gcongr
      _ = 720 * s ^ 2 * t ^ 2 := by ring
  have hs' : (180 * c) * (s : ℝ) ^ 2 < 2 ^ s := by
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    rw [div_lt_iff₀ h2, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hs
    linarith
  have h8 : (8 : ℝ) ^ s = (2 : ℝ) ^ s * ((2 : ℝ) ^ s) ^ 2 := by
    rw [← pow_succ', ← pow_mul, mul_comm, pow_mul]; norm_num
  calc c * ((4 * t * k + 1).choose 2 : ℕ) ≤ c * ((720 * s ^ 2 * t ^ 2 : ℕ) : ℝ) := by
        gcongr
    _ = 4 * ((180 * c) * (s : ℝ) ^ 2) * ((2 : ℝ) ^ s) ^ 2 := by rw [ht]; push_cast; ring
    _ < 4 * (2 : ℝ) ^ s * ((2 : ℝ) ^ s) ^ 2 := by gcongr
    _ = 4 * (8 : ℝ) ^ s := by rw [h8]; ring

theorem not_isRamseySizeLinear_of_dense {α : Type*} [Fintype α] [Nonempty α] (G : SimpleGraph α)
    (h : 3 * Fintype.card α ≤ G.edgeSet.ncard) : ¬ G.IsRamseySizeLinear := by
  rintro ⟨c, -, hR⟩
  obtain ⟨s, hs⟩ := exists_mul_choose_two_lt c
  set n := 4 * 2 ^ s * (3 * s + 3) + 1 with hn
  have h1 := lt_graphRamsey_top_of_dense G Fintype.card_pos h s
  have h2n : 2 ≤ n := by
    rw [hn]; have : 0 < 4 * 2 ^ s * (3 * s + 3) := by positivity
    omega
  have hdeg : ∀ v, 0 < (⊤ : SimpleGraph (Fin n)).degree v := by
    intro v
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2n
    obtain ⟨w, hw⟩ := exists_ne v
    exact (⊤ : SimpleGraph (Fin n)).degree_pos_iff_exists_adj v |>.2 ⟨w, hw.symm⟩
  have h2 := hR n ⊤ hdeg
  have hE : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    have := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [Fintype.card_fin] at this
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    convert this using 3
  rw [hE] at h2
  have h1' : (4 * 8 ^ s : ℝ) < graphRamsey G (⊤ : SimpleGraph (Fin n)) := by exact_mod_cast h1
  linarith

/-! ### Section 6: the theorem -/

/-- A subgraph is contained in (has a copy in) its image under an injective homomorphism. Use it
to move a subgraph of one graph to a subgraph of another along an embedding. -/
theorem coe_isContained_map_coe {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (H : G.Subgraph) :
    H.coe.IsContained (H.map f).coe := by
  refine ⟨⟨⟨fun v => ⟨f v, Set.mem_image_of_mem f v.2⟩, fun {a b} h => ?_⟩, ?_⟩⟩
  · exact ⟨a, b, h, rfl, rfl⟩
  · intro a b h
    exact Subtype.ext (hf (congrArg Subtype.val h))

/-- Under an injective homomorphism, the image of a proper subgraph is a proper subgraph of the
image of the whole graph (`Subgraph.map` is strictly monotone for injective maps). -/
theorem map_lt_map_top {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph} (hH : H < ⊤) :
    H.map f < (⊤ : G.Subgraph).map f := by
  refine lt_of_le_of_ne (Subgraph.map_mono hH.le) fun heq => hH.ne ?_
  refine le_antisymm le_top ⟨fun v _ => ?_, fun a b hab => ?_⟩
  · have : f v ∈ ((⊤ : G.Subgraph).map f).verts := ⟨v, trivial, rfl⟩
    rw [← heq] at this
    obtain ⟨u, hu, huv⟩ := this
    exact hf huv ▸ hu
  · have : ((⊤ : G.Subgraph).map f).Adj (f a) (f b) := ⟨a, b, hab, rfl, rfl⟩
    rw [← heq] at this
    obtain ⟨x, y, hxy, hx, hy⟩ := this
    rw [← hf hx, ← hf hy]
    exact hxy

open scoped Classical in
/-- A finite graph that is not Ramsey size linear has a subgraph that is minimally so: not RSL,
while all its proper subgraphs are RSL. -/
theorem exists_minimal_not_isRamseySizeLinear {V : Type*} [Fintype V] (G0 : SimpleGraph V)
    (h : ¬ G0.IsRamseySizeLinear) :
    ∃ K : G0.Subgraph, ¬ K.coe.IsRamseySizeLinear ∧ ∀ K' < K, K'.coe.IsRamseySizeLinear := by
  obtain ⟨K, hK, hmin⟩ := (wellFounded_lt (α := G0.Subgraph)).has_min
    {K | ¬ K.coe.IsRamseySizeLinear}
    ⟨⊤, fun hT => h (IsRamseySizeLinear.of_isContained Subgraph.topIso.symm.isContained hT)⟩
  exact ⟨K, hK, fun K' hK' => by_contra fun hn => hmin K' hn hK'⟩

/-- A subgraph that is not RSL contains a cycle (forests are RSL), so if all cycles of the host
graph have length at least `g`, the subgraph has at least `g` vertices. -/
theorem le_card_of_not_isRamseySizeLinear {V : Type*} {G0 : SimpleGraph V} {g : ℕ}
    (hg : ∀ (v : V) (c : G0.Walk v v), c.IsCycle → g ≤ c.length) (K : G0.Subgraph)
    [Fintype K.verts] (hK : ¬ K.coe.IsRamseySizeLinear) : g ≤ Fintype.card K.verts := by
  have hA : ¬ K.coe.IsAcyclic := fun hA => hK (isRamseySizeLinear_of_isAcyclic _ hA)
  simp only [IsAcyclic, not_forall, not_not] at hA
  obtain ⟨v, c, hc⟩ := hA
  calc g ≤ (c.map K.hom).length := hg _ _ (hc.map Subgraph.hom_injective)
    _ = c.length := Walk.length_map _ _
    _ ≤ Nat.card K.verts := hc.length_le_natCard
    _ = Fintype.card K.verts := Nat.card_eq_fintype_card

open scoped Classical in
theorem erdos_79 : ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
    ¬ G.IsRamseySizeLinear ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear := by
  intro N
  obtain ⟨m, G0, hm, hE, hg⟩ := exists_dense_girth (max N 3)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h0 := not_isRamseySizeLinear_of_dense G0 (by rwa [Fintype.card_fin])
  obtain ⟨K, hK, hmin⟩ := exists_minimal_not_isRamseySizeLinear G0 h0
  have hN : N ≤ Fintype.card K.verts :=
    le_trans (le_max_left _ _) (le_card_of_not_isRamseySizeLinear hg K hK)
  let φ : K.coe ≃g K.coe.overFin rfl := K.coe.overFinIso rfl
  refine ⟨_, hN, K.coe.overFin rfl,
    fun hG => hK (IsRamseySizeLinear.of_isContained φ.isContained hG), fun H hH => ?_⟩
  let ψ : K.coe.overFin rfl →g G0 := K.hom.comp φ.symm.toHom
  have hψ : Function.Injective ψ := Subgraph.hom_injective.comp φ.symm.injective
  have hlt : H.map ψ < K := by
    have htop : (⊤ : (K.coe.overFin rfl).Subgraph).map ψ = K := by
      rw [Subgraph.map_comp, Subgraph.map_iso_top, Subgraph.map_hom_top]
    exact lt_of_lt_of_eq (map_lt_map_top ψ hψ hH) htop
  exact IsRamseySizeLinear.of_isContained (coe_isContained_map_coe ψ hψ H) (hmin _ hlt)

end Erdos79Minimal
