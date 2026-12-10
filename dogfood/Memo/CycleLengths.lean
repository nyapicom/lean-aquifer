import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card.Arithmetic
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference

/-! Memo entries on the minimum-degree core and cycle lengths of a finite simple graph. -/

namespace AquiferMemo

open SimpleGraph
open scoped Classical BigOperators

/-- Pruning vertices of degree below the edge density leaves a nonempty induced core. -/
lemma density_to_minDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℝ) (hV : 0 < Fintype.card V)
    (hE : k * Fintype.card V ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ S : Set V, S.Nonempty ∧ k ≤ ((G.induce S).minDegree : ℝ) := by
  classical
  letI (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
      Fintype ↑H.edgeSet := H.fintypeEdgeSet
  let surplus (S : Set V) : ℝ :=
    Nat.card ↑(G.induce S).edgeSet - k * Nat.card S
  letI : Nonempty V := Fintype.card_pos_iff.mp hV
  have hu : (Set.univ : Set V).Nonempty := Set.univ_nonempty
  obtain ⟨S, hS, hmax⟩ := Set.exists_max_image {S : Set V | S.Nonempty} surplus
    (Set.toFinite _) ⟨Set.univ, hu⟩
  change S.Nonempty at hS
  haveI : Nonempty S := hS.to_subtype
  have hfull : 0 ≤ surplus Set.univ := by
    let e : G.induce Set.univ ≃g G := ⟨Equiv.Set.univ V, Iff.rfl⟩
    have he := e.card_edgeFinset_eq
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at he
    dsimp only [surplus]
    rw [he, Nat.card_congr e.toEquiv]
    apply sub_nonneg.mpr
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Nat.card_eq_fintype_card]
      using hE
  have hsurplus := hfull.trans (hmax Set.univ hu)
  refine ⟨S, hS, ?_⟩
  have hdegrees (v : S) : k ≤ ((G.induce S).degree v : ℝ) := by
    by_contra! hv
    let T : Set V := S \ {v.val}
    let e : (G.induce S).induce ({v}ᶜ : Set S) ≃g G.induce T :=
      ⟨{ toFun := fun x => ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
         invFun := fun x => ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, Iff.rfl⟩
    have he : (G.induce T).edgeFinset.card =
        (G.induce S).edgeFinset.card - (G.induce S).degree v := by
      rw [← e.card_edgeFinset_eq]
      exact ((G.induce S).card_edgeFinset_induce_compl_singleton v).trans
        ((G.induce S).card_edgeFinset_deleteIncidenceSet v)
    have hc : Nat.card T = Nat.card S - 1 := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_compl_set] <;> simp
    have hpos : 0 < Nat.card S := Nat.card_pos
    have hdeg := (G.induce S).degree_le_card_edgeFinset v
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at he hdeg
    have himprove : surplus S < surplus T := by
      dsimp only [surplus]
      rw [he, hc, Nat.cast_sub hdeg, Nat.cast_sub hpos]
      push_cast
      linarith
    have hT : T.Nonempty := by
      by_contra ht
      haveI : IsEmpty T := ⟨fun x => ht ⟨x.val, x.property⟩⟩
      have hbot : G.induce T = ⊥ := by
        ext x
        exact isEmptyElim x
      have hempty := SimpleGraph.edgeFinset_eq_empty.mpr hbot
      have he0 := congrArg Finset.card hempty
      simp only [edgeFinset_card, ← Nat.card_eq_fintype_card, Finset.card_empty] at he0
      have hc0 : Nat.card T = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
      have : surplus T = 0 := by
        simp only [surplus, he0, Nat.cast_zero, hc0, mul_zero, sub_zero]
      linarith
    exact himprove.not_ge (hmax T hT)
  exact Nat.ceil_le.mp ((G.induce S).le_minDegree_of_forall_le_degree ⌈k⌉₊
    (fun v => Nat.ceil_le.mpr (hdegrees v)))

/-- An injective graph homomorphism preserves all realized cycle lengths.
Use this to compare a subgraph, induced or otherwise, with its ambient graph. -/
lemma cycleLengths_subset_of_injective_hom {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) :
    G.cycleLengths ⊆ H.cycleLengths := by
  rintro n ⟨v, p, hp, hlen⟩
  exact ⟨f v, p.map f, Walk.IsCycle.map hf hp, by rwa [Walk.length_map]⟩

/-- An induced subgraph realizes only cycle lengths already realized in the original graph. -/
lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  exact cycleLengths_subset_of_injective_hom f.toHom f.injective

/-- In a finite graph the set of possible cycle lengths is finite, so one can sum over it. -/
lemma cycleLengths_finite {V : Type} [Finite V] (G : SimpleGraph V) : G.cycleLengths.Finite := by
  apply (Set.finite_Iic (Nat.card V)).subset
  rintro _ ⟨v, w, hw, rfl⟩
  exact hw.length_le_natCard

/-- A descent that pays for each loss of potential in a disjoint band gives
a lower bound on the total weight in terms of the initial potential. -/
lemma weight_ge_of_finset_descent {α β : Type*} [DecidableEq β]
    (support : α → Finset β) (weight : β → ℝ) (potential : α → ℝ)
    (slope threshold loss : ℝ) (hslope : 0 ≤ slope)
    (hnonneg : ∀ b, 0 ≤ weight b)
    (step : ∀ x, threshold < potential x →
      slope * (potential x - threshold) ≤ ∑ b ∈ support x, weight b ∨
        ∃ y, support y ⊂ support x ∧ potential x - loss ≤ potential y ∧
          slope * loss ≤ ∑ b ∈ support x \ support y, weight b)
    (x : α) :
    slope * (potential x - threshold) ≤ ∑ b ∈ support x, weight b := by
  suffices bound : ∀ n : ℕ, ∀ x : α, (support x).card = n →
      slope * (potential x - threshold) ≤ ∑ b ∈ support x, weight b from
    bound _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hthreshold : threshold < potential x
    · rcases step x hthreshold with hterminal | ⟨y, hsub, hpotential, hband⟩
      · exact hterminal
      · have hcard : (support y).card < n := hx ▸ Finset.card_lt_card hsub
        have hy := ih _ hcard y rfl
        have hchange := mul_le_mul_of_nonneg_left hpotential hslope
        have hsum := Finset.sum_sdiff hsub.le (f := weight)
        linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hslope
        (sub_nonpos.mpr (le_of_not_gt hthreshold))).trans
        (Finset.sum_nonneg fun b _ => hnonneg b)

/-- An edge-minimal subgraph preserving the marked degree bounds has every edge
incident to a marked vertex whose degree reaches that bound exactly. -/
lemma exists_minimal_marked_degree_subgraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (F : G.Subgraph) (X : Set V) (k : ℕ)
    (hdeg : ∀ v ∈ X, k ≤ (F.neighborSet v).ncard) :
    ∃ L : G.Subgraph, L ≤ F ∧ L.verts = F.verts ∧
      (∀ v ∈ X, k ≤ (L.neighborSet v).ncard) ∧
      ∀ v w, L.Adj v w →
        (v ∈ X ∧ (L.neighborSet v).ncard = k) ∨
        (w ∈ X ∧ (L.neighborSet w).ncard = k) := by
  classical
  let P (n : ℕ) := ∃ L : G.Subgraph, L ≤ F ∧ L.verts = F.verts ∧
    (∀ v ∈ X, k ≤ (L.neighborSet v).ncard) ∧ L.edgeSet.ncard = n
  have hP : ∃ n, P n := ⟨_, F, le_rfl, rfl, hdeg, rfl⟩
  obtain ⟨L, hLF, hverts, hLdeg, hmin⟩ := Nat.find_spec hP
  refine ⟨L, hLF, hverts, hLdeg, ?_⟩
  intro v w hvw
  by_contra! htight
  let L' := L.deleteEdges {s(v, w)}
  have hL' : L' ≤ L := Subgraph.deleteEdges_le _
  have hedge : L'.edgeSet ⊂ L.edgeSet := by
    refine lt_of_le_of_ne (Subgraph.edgeSet_mono hL') ?_
    intro heq
    have hmem : s(v, w) ∈ L'.edgeSet := heq.symm ▸ Subgraph.mem_edgeSet.mpr hvw
    exact (Subgraph.deleteEdges_adj _ _ _).mp (Subgraph.mem_edgeSet.mp hmem) |>.2 rfl
  have hpreserve : ∀ x ∈ X, k ≤ (L'.neighborSet x).ncard := by
    intro x hx
    have hdegx := hLdeg x hx
    by_cases heqx : x = v
    · subst x
      have hcover : L.neighborSet v ⊆ insert w (L'.neighborSet v) := by
        intro y hy
        by_cases hyw : y = w
        · exact Or.inl hyw
        · refine Or.inr ⟨hy, ?_⟩
          intro h
          rcases Sym2.eq_iff.mp h with h | h
          · exact hyw h.2
          · exact (G.ne_of_adj (L.adj_sub hvw)) h.1
      have hle := (Set.ncard_le_ncard hcover).trans (Set.ncard_insert_le _ _)
      have hne := htight.1 hx
      omega
    · by_cases heqw : x = w
      · subst x
        have hcover : L.neighborSet w ⊆ insert v (L'.neighborSet w) := by
          intro y hy
          by_cases hyv : y = v
          · exact Or.inl hyv
          · refine Or.inr ⟨hy, ?_⟩
            intro h
            rcases Sym2.eq_iff.mp h with h | h
            · exact heqx h.1
            · exact hyv h.2
        have hle := (Set.ncard_le_ncard hcover).trans (Set.ncard_insert_le _ _)
        have hne := htight.2 hx
        omega
      · exact hdegx.trans (Set.ncard_le_ncard fun y hy => by
          refine ⟨hy, ?_⟩
          intro h
          exact (Sym2.eq_iff.mp h).elim (fun h => heqx h.1) (fun h => heqw h.1))
  have hle := Nat.find_min' hP
    (show P L'.edgeSet.ncard from ⟨L', hL'.trans hLF, hverts, hpreserve, rfl⟩)
  have hlt := Set.ncard_lt_ncard hedge
  omega

/-- When a vertex is deleted, at most its degree many edges disappear. -/
lemma edge_ncard_le_delete_vertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (L : G.Subgraph) (v : V) :
    L.edgeSet.ncard ≤ (L.deleteVerts {v}).edgeSet.ncard + (L.neighborSet v).ncard := by
  classical
  let I := (fun w => s(v, w)) '' L.neighborSet v
  have hI : I.ncard ≤ (L.neighborSet v).ncard := Set.ncard_image_le (Set.toFinite _)
  have hcover : L.edgeSet ⊆ (L.deleteVerts {v}).edgeSet ∪ I := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro hxy
      have hadj := Subgraph.mem_edgeSet.mp hxy
      by_cases hx : x = v
      · subst x
        exact Or.inr ⟨y, hadj, rfl⟩
      · by_cases hy : y = v
        · subst y
          exact Or.inr ⟨x, hadj.symm, Sym2.eq_swap⟩
        · exact Or.inl (Subgraph.mem_edgeSet.mpr (Subgraph.deleteVerts_adj.mpr
            ⟨L.edge_vert hadj, hx, L.edge_vert hadj.symm, hy, hadj⟩))
  exact (Set.ncard_le_ncard hcover).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hI _))

/-- Pruning vertices below a real degree threshold loses at most the threshold
times the number of deleted vertices in edges. The core may be empty. -/
lemma exists_subgraph_pruned_degree {V : Type*} [Finite V] {G : SimpleGraph V}
    (L : G.Subgraph) (d : ℝ) :
    ∃ H : G.Subgraph, H ≤ L ∧
      (∀ v ∈ H.verts, d ≤ ((H.neighborSet v).ncard : ℝ)) ∧
      (L.edgeSet.ncard : ℝ) ≤ H.edgeSet.ncard + d * ((L.verts.ncard : ℝ) - H.verts.ncard) := by
  classical
  induction L using (measure (fun L : G.Subgraph => L.verts.ncard)).wf.induction with
  | h L ih =>
    by_cases hdeg : ∀ v ∈ L.verts, d ≤ ((L.neighborSet v).ncard : ℝ)
    · exact ⟨L, le_rfl, hdeg, by simp⟩
    push Not at hdeg
    obtain ⟨v, hv, hvdeg⟩ := hdeg
    let L' := L.deleteVerts {v}
    have hncard : L'.verts.ncard + 1 = L.verts.ncard := by
      change (L.verts \ {v}).ncard + 1 = L.verts.ncard
      have hsub : {v} ⊆ L.verts := Set.singleton_subset_iff.mpr hv
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_sdiff hsub, Set.ncard_singleton] at *
      omega
    obtain ⟨H, hHL', hHdeg, hcost⟩ := ih L' (by show L'.verts.ncard < L.verts.ncard; omega)
    refine ⟨H, hHL'.trans Subgraph.deleteVerts_le, hHdeg, ?_⟩
    have hedges := edge_ncard_le_delete_vertex L v
    change L.edgeSet.ncard ≤ L'.edgeSet.ncard + (L.neighborSet v).ncard at hedges
    have hcast : (L.edgeSet.ncard : ℝ) ≤ L'.edgeSet.ncard + (L.neighborSet v).ncard := by
      exact_mod_cast hedges
    have hcardCast : (L'.verts.ncard : ℝ) + 1 = L.verts.ncard := by
      exact_mod_cast hncard
    nlinarith

/-- The degree sum on the marked vertices gives twice the edge count as an
upper bound on their number times their degree lower bound. -/
lemma marked_mul_le_two_mul_edge_ncard {V : Type*} [Fintype V] {G : SimpleGraph V}
    (L : G.Subgraph) (X : Set V) (k : ℕ)
    (hdeg : ∀ v ∈ X, k ≤ (L.neighborSet v).ncard) :
    k * X.ncard ≤ 2 * L.edgeSet.ncard := by
  classical
  let : Fintype L.spanningCoe.edgeSet := L.spanningCoe.fintypeEdgeSet
  have hdegree (v : V) : (L.neighborSet v).ncard = L.spanningCoe.degree v := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    change ((Set.toFinite (L.spanningCoe.neighborSet v)).toFinset).card = L.spanningCoe.degree v
    simpa only [Set.Finite.toFinset_eq_toFinset, Set.toFinset_card] using
      L.spanningCoe.card_neighborSet_eq_degree v
  calc
    k * X.ncard = ∑ _v ∈ X.toFinset, k := by rw [Set.ncard_eq_toFinset_card']; simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ X.toFinset, L.spanningCoe.degree v :=
      Finset.sum_le_sum fun v hv => hdegree v ▸ hdeg v (Set.mem_toFinset.mp hv)
    _ ≤ ∑ v, L.spanningCoe.degree v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * L.edgeSet.ncard := by
      rw [L.spanningCoe.sum_degrees_eq_twice_card_edges, edgeFinset_card]
      congr 1
      change Fintype.card L.spanningCoe.edgeSet = L.spanningCoe.edgeSet.ncard
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- A subgraph covered by marked vertices with original degree at most `k` has
at most `k` times as many edges as remaining marked vertices. -/
lemma edge_ncard_le_marked_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H L : G.Subgraph} (hHL : H ≤ L) (X : Set V) (k : ℕ)
    (hcover : ∀ v w, H.Adj v w →
      (v ∈ X ∧ (L.neighborSet v).ncard ≤ k) ∨ (w ∈ X ∧ (L.neighborSet w).ncard ≤ k)) :
    H.edgeSet.ncard ≤ k * (H.verts ∩ X).ncard := by
  classical
  let M := (H.verts ∩ X) ∩ {v | (L.neighborSet v).ncard ≤ k}
  let E (v : V) : Finset (Sym2 V) :=
    ((fun w => s(v, w)) '' H.neighborSet v).toFinset
  have hsub : H.edgeSet.toFinset ⊆ M.toFinset.biUnion E := by
    intro e
    induction e using Sym2.ind with
    | h v w =>
      intro he
      have hadj := Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
      rw [Finset.mem_biUnion]
      rcases hcover v w hadj with hv | hw
      · exact ⟨v, Set.mem_toFinset.mpr ⟨⟨H.edge_vert hadj, hv.1⟩, hv.2⟩,
          Set.mem_toFinset.mpr ⟨w, hadj, rfl⟩⟩
      · exact ⟨w, Set.mem_toFinset.mpr ⟨⟨H.edge_vert hadj.symm, hw.1⟩, hw.2⟩,
          Set.mem_toFinset.mpr ⟨v, hadj.symm, Sym2.eq_swap⟩⟩
  have hsum : ∑ v ∈ M.toFinset, (E v).card ≤ ∑ _v ∈ M.toFinset, k := by
    apply Finset.sum_le_sum
    intro v hv
    have hvdeg : (L.neighborSet v).ncard ≤ k := (Set.mem_toFinset.mp hv).2
    change (((fun w => s(v, w)) '' H.neighborSet v).toFinset).card ≤ k
    rw [← Set.ncard_eq_toFinset_card']
    exact ((Set.ncard_image_le (Set.toFinite _)).trans
      (Set.ncard_le_ncard fun _ hw => hHL.2 hw)).trans hvdeg
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans hsum)
  simp only [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at hcard
  calc
    _ ≤ M.ncard * k := hcard
    _ ≤ (H.verts ∩ X).ncard * k :=
      Nat.mul_le_mul_right _ (Set.ncard_le_ncard Set.inter_subset_left)
    _ = _ := Nat.mul_comm _ _

/-- GKS Lemma 1. Thin edges and prune low-degree vertices while retaining at
least a quarter of the vertices with the original degree guarantee. -/
lemma exists_marked_degree_core_with_edge_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (F : G.Subgraph) (X : Set V) (hX : X ⊆ F.verts) (hXne : X.Nonempty)
    (k : ℕ) (hk : 0 < k) (d : ℝ)
    (hbudget : 4 * d * (F.verts.ncard : ℝ) ≤ k * X.ncard)
    (hdeg : ∀ v ∈ X, k ≤ (F.neighborSet v).ncard) :
    ∃ H : G.Subgraph, H ≤ F ∧ H.verts.Nonempty ∧ d ≤ (H.coe.minDegree : ℝ) ∧
      X.ncard ≤ 4 * (H.verts ∩ X).ncard ∧
      (∀ v w, H.Adj v w → v ∈ X ∨ w ∈ X) := by
  classical
  obtain ⟨L, hLF, hverts, hLdeg, htight⟩ := exists_minimal_marked_degree_subgraph F X k hdeg
  have hcover (v w : V) (h : L.Adj v w) : v ∈ X ∨ w ∈ X :=
    (htight v w h).imp And.left And.left
  obtain hdn | hdp := le_total d 0
  · have hXL : X ⊆ L.verts := hverts.symm ▸ hX
    refine ⟨L, hLF, hXne.mono hXL, hdn.trans (Nat.cast_nonneg _), ?_, hcover⟩
    rw [Set.inter_eq_right.mpr hXL]
    omega
  obtain ⟨H, hHL, hHdeg, hcost⟩ := exists_subgraph_pruned_degree L d
  have hlow : (k : ℝ) * X.ncard ≤ 2 * L.edgeSet.ncard := by
    exact_mod_cast marked_mul_le_two_mul_edge_ncard L X k hLdeg
  have hupp : (H.edgeSet.ncard : ℝ) ≤ k * (H.verts ∩ X).ncard := by
    exact_mod_cast edge_ncard_le_marked_mul hHL X k (fun v w h =>
      (htight v w (hHL.2 h)).imp (fun h => ⟨h.1, h.2.le⟩) (fun h => ⟨h.1, h.2.le⟩))
  have hnonneg : 0 ≤ d * (H.verts.ncard : ℝ) := mul_nonneg hdp (Nat.cast_nonneg _)
  have hfour : (k : ℝ) * X.ncard ≤ 4 * H.edgeSet.ncard := by
    rw [hverts] at hcost
    nlinarith
  have hcount : X.ncard ≤ 4 * (H.verts ∩ X).ncard := by
    have hmul : (k : ℝ) * (X.ncard : ℝ) ≤ (k : ℝ) * ((4 : ℝ) * (H.verts ∩ X).ncard) := by
      linarith
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact_mod_cast (le_of_mul_le_mul_left hmul hk')
  have hne : H.verts.Nonempty := by
    have hXpos := (Set.ncard_pos (Set.toFinite _)).mpr hXne
    have hinter : (H.verts ∩ X).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    exact hinter.mono Set.inter_subset_left
  refine ⟨H, hHL.trans hLF, hne, ?_, hcount, fun v w h => hcover v w (hHL.2 h)⟩
  let : Nonempty H.verts := hne.to_subtype
  apply Nat.ceil_le.mp
  apply H.coe.le_minDegree_of_forall_le_degree
  intro v
  apply Nat.ceil_le.mpr
  rw [H.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree]
  rw [← Set.ncard_eq_toFinset_card']
  exact hHdeg v v.property

/-- If every consecutive pair `s i, s (i + 1)` with `i < L` meets `A`, then at least half
of the `L` steps land in `A`: `L ≤ 2 * #{i ≤ L | s i ∈ A}`. Use it to count the marked
vertices of a path whose every edge meets a marked set (a vertex cover of the path). -/
lemma le_two_mul_card_filter_of_cover {α : Type*} (A : Set α) (s : ℕ → α) (L : ℕ)
    (hcov : ∀ i < L, s i ∈ A ∨ s (i + 1) ∈ A) :
    L ≤ 2 * ((Finset.range (L + 1)).filter (fun i => s i ∈ A)).card := by
  classical
  let c : ℕ → ℕ := fun n => ((Finset.range n).filter (fun i => s i ∈ A)).card
  have step : ∀ n, c (n + 1) = c n + if s n ∈ A then 1 else 0 := by
    intro n
    simp only [c, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have c0 : c 0 = 0 := by simp [c]
  change L ≤ 2 * c (L + 1)
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    obtain rfl | rfl | h2 : L = 0 ∨ L = 1 ∨ 2 ≤ L := by omega
    · omega
    · have e0 : c 1 = c 0 + if s 0 ∈ A then 1 else 0 := step 0
      have e1 : c 2 = c 1 + if s 1 ∈ A then 1 else 0 := step 1
      show 1 ≤ 2 * c 2
      rcases hcov 0 (by omega) with h | h
      · simp only [h, ↓reduceIte] at e0
        omega
      · simp only [h, ↓reduceIte] at e1
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
      have h1 : k + 1 ≤ 2 * c (k + 2) := ih (k + 1) (by omega) (fun i hi => hcov i (by omega))
      have h0 : k ≤ 2 * c (k + 1) := ih k (by omega) (fun i hi => hcov i (by omega))
      have e2 : c (k + 3) = c (k + 2) + if s (k + 2) ∈ A then 1 else 0 := step (k + 2)
      have e1 : c (k + 2) = c (k + 1) + if s (k + 1) ∈ A then 1 else 0 := step (k + 1)
      show k + 2 ≤ 2 * c (k + 3)
      rcases hcov (k + 1) (by omega) with h | h
      · simp only [h, ↓reduceIte] at e1
        omega
      · simp only [h, ↓reduceIte] at e2
        omega

/-- Weighted pigeonhole for a cover: if a nonempty finite set `A` is covered by the sets
`B i` (`i ∈ s`) and the positive weights satisfy `∑ 1 / w i ≤ 1`, then some `B i` contains
at least a `1 / w i` fraction of `A`. Use it to pick one class of a cover that is large
relative to a summable budget, e.g. `w i = i ^ 2` (GKS) or `w i = #s` (plain pigeonhole). -/
theorem exists_le_mul_ncard_inter_of_cover {α ι : Type*} {A : Set α} (hA : A.Finite)
    (hne : A.Nonempty) (s : Finset ι) (B : ι → Set α) (hcover : A ⊆ ⋃ i ∈ s, B i)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, (w i)⁻¹ ≤ 1) :
    ∃ i ∈ s, (A.ncard : ℝ) ≤ w i * (A ∩ B i).ncard := by
  by_contra! h
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨i, hi⟩
  have hApos : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).mpr hne
  have hcov : A ⊆ ⋃ i ∈ s, A ∩ B i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩
  have h1 : (A.ncard : ℝ) ≤ ∑ i ∈ s, ((A ∩ B i).ncard : ℝ) := by
    have := (Set.ncard_le_ncard hcov (Set.Finite.biUnion s.finite_toSet
      (fun i _ => hA.subset Set.inter_subset_left))).trans (Finset.set_ncard_biUnion_le s _)
    exact_mod_cast this
  have h2 : ∑ i ∈ s, ((A ∩ B i).ncard : ℝ) < ∑ i ∈ s, (A.ncard : ℝ) * (w i)⁻¹ := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    rw [lt_mul_inv_iff₀ (hw i hi), mul_comm]
    exact h i hi
  rw [← Finset.mul_sum] at h2
  nlinarith

/-- Pigeonhole with inverse-square budget (GKS §3 Claim 2): if a nonempty finite set `A` is
covered by sets `B i` with indices `i ≥ 2`, then `#A ≤ i ^ 2 * #(A ∩ B i)` for some `i`,
since `∑_{i ≥ 2} 1 / i ^ 2 ≤ 1`. -/
theorem exists_le_sq_mul_ncard_inter_of_cover {α : Type*} {A : Set α} (hA : A.Finite)
    (hne : A.Nonempty) (s : Finset ℕ) (B : ℕ → Set α) (hcover : A ⊆ ⋃ i ∈ s, B i)
    (hs : ∀ i ∈ s, 2 ≤ i) : ∃ i ∈ s, A.ncard ≤ i ^ 2 * (A ∩ B i).ncard := by
  have hsub : s ⊆ Finset.Ioo 1 (s.sup id + 1) := by
    intro i hi
    have := Finset.le_sup (f := id) hi
    have := hs i hi
    simp only [id] at *
    rw [Finset.mem_Ioo]
    omega
  have hsum : ∑ i ∈ s, (((i : ℝ) ^ 2))⁻¹ ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have := sum_Ioo_inv_sq_le (α := ℝ) 1 (s.sup id + 1)
    norm_num at this ⊢
    linarith
  obtain ⟨i, hi, hle⟩ := exists_le_mul_ncard_inter_of_cover hA hne s B hcover
    (fun i => (i : ℝ) ^ 2) (fun i hi => by have := hs i hi; positivity) hsum
  exact ⟨i, hi, by exact_mod_cast hle⟩

/-- Plain pigeonhole for a cover: a nonempty finite set covered by the sets `B i` (`i ∈ s`)
meets one of them in at least `#A / #s` elements, `#A ≤ #s * #(A ∩ B i)`. -/
theorem exists_le_card_mul_ncard_inter_of_cover {α ι : Type*} {A : Set α} (hA : A.Finite)
    (hne : A.Nonempty) (s : Finset ι) (B : ι → Set α) (hcover : A ⊆ ⋃ i ∈ s, B i) :
    ∃ i ∈ s, A.ncard ≤ s.card * (A ∩ B i).ncard := by
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨i, hi⟩
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  obtain ⟨i, hi, hle⟩ := exists_le_mul_ncard_inter_of_cover hA hne s B hcover
    (fun _ => (s.card : ℝ)) (fun _ _ => hc) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
  exact ⟨i, hi, by exact_mod_cast hle⟩


/-- A polynomial times a smaller exponential is eventually below a larger exponential:
for naturals `a < b`, eventually `c * n ^ k * a ^ n < b ^ n`. Use it to choose a threshold
past which a polynomial loss is absorbed by an exponential gain (e.g. `(8/9)^n n³ → 0`). -/
lemma eventually_mul_pow_mul_pow_lt_pow (c k a b : ℕ) (hab : a < b) :
    ∀ᶠ n in Filter.atTop, c * n ^ k * a ^ n < b ^ n := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le a).trans_lt hab
  have hr : |(a : ℝ) / b| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hb]
    exact_mod_cast hab
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k hr).const_mul (c : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb n
  have hreal : (c : ℝ) * n ^ k * a ^ n < b ^ n :=
    calc (c : ℝ) * n ^ k * a ^ n = c * (n ^ k * ((a : ℝ) / b) ^ n) * b ^ n := by
          rw [div_pow]; field_simp
      _ < 1 * b ^ n := mul_lt_mul_of_pos_right hn hbn
      _ = b ^ n := one_mul _
  exact_mod_cast hreal

section WalkCycles

open SimpleGraph

/-- A path ends at the far end only: its first vertex is not in the tail of its support. -/
lemma start_not_mem_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have hnd := hp.support_nodup
  rw [← Walk.cons_tail_support] at hnd
  exact (List.nodup_cons.mp hnd).1

/-- Two paths `u → v` and `v → w` that share only the vertex `v` concatenate to a path.
Use it to glue path pieces (tree paths, joins) into a longer path. -/
lemma isPath_append_of_inter {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  intro x hxp hxq
  have hxv := h x hxp (List.mem_of_mem_tail hxq)
  subst hxv
  exact start_not_mem_support_tail hq hxq

/-- Two paths `u → v` and `v → u` meeting only at their ends close a cycle, so the sum of
their lengths is a cycle length once it is at least `3`. -/
lemma length_add_mem_cycleLengths_of_paths {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {q : G.Walk v u} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v)
    (hlen : 3 ≤ p.length + q.length) : p.length + q.length ∈ G.cycleLengths := by
  refine ⟨u, p.append q, hp.isCycle_append hq ?_ (by omega), Walk.length_append _ _⟩
  intro x hxp hxq
  rcases h x (List.mem_of_mem_tail hxp) (List.mem_of_mem_tail hxq) with rfl | rfl
  · exact start_not_mem_support_tail hp hxp
  · exact start_not_mem_support_tail hq hxq

/-- A closed chain of four paths `P : u → v`, `J₂ : v → b`, `Q : b → a`, `J₁ : a → u` is a
cycle when `P` and `Q` are disjoint paths inside a set `S`, the connecting paths `J₁`, `J₂`
meet `S` only at their ends and meet each other only inside `S`. Use it for the cycles of
Gyárfás–Komlós–Szemerédi: two disjoint tree paths closed by two joins (edges or two-edge
paths through vertices outside the tree). -/
lemma length_mem_cycleLengths_of_four_paths {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v b a : V} {P : G.Walk u v} {J₂ : G.Walk v b} {Q : G.Walk b a} {J₁ : G.Walk a u}
    (hP : P.IsPath) (hJ₂ : J₂.IsPath) (hQ : Q.IsPath) (hJ₁ : J₁.IsPath)
    (hPS : ∀ x ∈ P.support, x ∈ S) (hQS : ∀ x ∈ Q.support, x ∈ S)
    (hPQ : ∀ x ∈ P.support, x ∉ Q.support)
    (hJ₁S : ∀ x ∈ J₁.support, x ∈ S → x = a ∨ x = u)
    (hJ₂S : ∀ x ∈ J₂.support, x ∈ S → x = v ∨ x = b)
    (hJJ : ∀ x ∈ J₁.support, x ∈ J₂.support → x ∈ S)
    (hlen : 3 ≤ P.length + J₂.length + Q.length + J₁.length) :
    P.length + J₂.length + Q.length + J₁.length ∈ G.cycleLengths := by
  have h1 : (P.append J₂).IsPath := by
    refine isPath_append_of_inter hP hJ₂ fun x hxP hxJ => ?_
    rcases hJ₂S x hxJ (hPS x hxP) with h | rfl
    · exact h
    · exact absurd Q.start_mem_support (hPQ x hxP)
  have h2 : ((P.append J₂).append Q).IsPath := by
    refine isPath_append_of_inter h1 hQ fun x hx hxQ => ?_
    rcases (Walk.mem_support_append_iff _ _).mp hx with hxP | hxJ
    · exact absurd hxQ (hPQ x hxP)
    · rcases hJ₂S x hxJ (hQS x hxQ) with rfl | h
      · exact absurd hxQ (hPQ x P.end_mem_support)
      · exact h
  have h3 := length_add_mem_cycleLengths_of_paths h2 hJ₁ (fun x hx hxJ => by
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hxQ
    · rcases (Walk.mem_support_append_iff _ _).mp hx with hxP | hxJ₂
      · exact (hJ₁S x hxJ (hPS x hxP)).symm
      · exact (hJ₁S x hxJ (hJJ x hxJ hxJ₂)).symm
    · exact (hJ₁S x hxJ (hQS x hxQ)).symm)
    (by rw [Walk.length_append, Walk.length_append]; omega)
  rwa [Walk.length_append, Walk.length_append] at h3

end WalkCycles

/-- If `f` takes different values at any two indices of `s ⊆ ℕ` that are at least `2` apart,
then `s` has at most twice as many elements as `f` has values on it: `#s ≤ 2 #f(s)`. To count
distinct values (e.g. distinct cycle lengths) of a sequence that strictly decreases over every
two steps. -/
lemma card_le_two_mul_card_image_of_step (s : Finset ℕ) {β : Type*} [DecidableEq β]
    (f : ℕ → β) (hf : ∀ i ∈ s, ∀ j ∈ s, i + 2 ≤ j → f i ≠ f j) :
    s.card ≤ 2 * (s.image f).card := by
  refine Finset.card_le_mul_card_image s 2 (fun b _ => ?_)
  set t := s.filter (fun a => f a = b) with ht_def
  by_cases ht : t.Nonempty
  · have hsub : t ⊆ {t.min' ht, t.min' ht + 1} := by
      intro a ha
      have hm := t.min'_le a ha
      have hmt := t.min'_mem ht
      replace ha := Finset.mem_filter.mp ha
      replace hmt := Finset.mem_filter.mp hmt
      have : a ≤ t.min' ht + 1 := by
        by_contra h
        exact hf _ hmt.1 a ha.1 (by omega) (hmt.2.trans ha.2.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp

/-- A subgraph has no cycle longer than its number of vertices: every cycle length of `H.coe`
is at most `H.verts.ncard`. Use it to show that long cycle lengths of `G` are not realized
inside a small subgraph. -/
theorem subgraph_cycleLength_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) {a : ℕ} (ha : a ∈ H.coe.cycleLengths) : a ≤ H.verts.ncard := by
  obtain ⟨v, w, hw, rfl⟩ := ha
  rw [← Nat.card_coe_set_eq]
  exact hw.length_le_natCard

/-- A property that holds at some point of `[1, n]` and fails at another changes between two
consecutive points of `[1, n]`. -/
theorem exists_consecutive_change (P : ℕ → Prop) {n a b : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    (hb : 1 ≤ b) (hbn : b ≤ n) (hPa : P a) (hPb : ¬ P b) :
    ∃ x, 1 ≤ x ∧ x + 1 ≤ n ∧ (P x ↔ ¬ P (x + 1)) := by
  by_contra hcon
  have hstep : ∀ x, 1 ≤ x → x + 1 ≤ n → (P x ↔ P (x + 1)) := fun x hx hxn => by
    by_contra h
    exact hcon ⟨x, hx, hxn, by tauto⟩
  have hall : ∀ j, 1 + j ≤ n → (P 1 ↔ P (1 + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [ih (by omega), hstep (1 + j) (by omega) (by omega), add_assoc]
  have h1 := hall (a - 1) (by omega)
  have h2 := hall (b - 1) (by omega)
  rw [show 1 + (a - 1) = a by omega] at h1
  rw [show 1 + (b - 1) = b by omega] at h2
  exact hPb (h2.mp (h1.mpr hPa))

/-- GKS Lemma 3 (§4 of Gyárfás–Komlós–Szemerédi 1984): for a two-colouring `P` of `[1, n]` using both colours, there is an
`m ≥ 2` such that every `k ≤ n / 3` not divisible by `m` is the difference of two points of
`[1, n]` with different colours. Use it to show that a set of differences between two classes
contains all numbers in a range except multiples of one modulus (the colouring is periodic with
the least missing difference as period). -/
theorem exists_modulus_two_coloring_differences (P : ℕ → Prop) {n : ℕ} (hU : ∃ x, 1 ≤ x ∧ x ≤ n ∧ P x)
    (hV : ∃ x, 1 ≤ x ∧ x ≤ n ∧ ¬ P x) :
    ∃ m ≥ 2, ∀ k, 1 ≤ k → 3 * k ≤ n → ¬ m ∣ k →
      ∃ x, 1 ≤ x ∧ x + k ≤ n ∧ (P x ↔ ¬ P (x + k)) := by
  classical
  let D : ℕ → Prop := fun d => ∃ x, 1 ≤ x ∧ x + d ≤ n ∧ (P x ↔ ¬ P (x + d))
  have hex : ∃ d, 1 ≤ d ∧ ¬ D d := ⟨n, by
    obtain ⟨x, hx, hxn, -⟩ := hU
    omega, fun ⟨x, hx, hxn, _⟩ => by omega⟩
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ ¬ D m := Nat.find_spec hex
  have hmin : ∀ d, 1 ≤ d → d < m → D d := fun d hd hdm => by
    by_contra h
    exact Nat.find_min hex hdm ⟨hd, h⟩
  have hD1 : D 1 := by
    obtain ⟨a, ha, han, hPa⟩ := hU
    obtain ⟨b, hb, hbn, hPb⟩ := hV
    exact exists_consecutive_change P ha han hb hbn hPa hPb
  have hm2 : 2 ≤ m := by
    by_contra h
    exact hm.2 (by rwa [show m = 1 by omega])
  have hper : ∀ x, 1 ≤ x → x + m ≤ n → (P x ↔ P (x + m)) := by
    intro x hx hxn
    by_contra h
    exact hm.2 ⟨x, hx, hxn, by tauto⟩
  have hperj : ∀ j x, 1 ≤ x → x + j * m ≤ n → (P x ↔ P (x + j * m)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx hxn
      rw [ih x hx (by nlinarith), hper (x + j * m) (by omega) (by rw [add_mul] at hxn; omega)]
      rw [add_mul, one_mul, add_assoc]
  refine ⟨m, hm2, fun k hk hkn hmk => ?_⟩
  have hs : 1 ≤ k % m := by
    rcases Nat.eq_zero_or_pos (k % m) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hmk
    · exact h
  have hsm : k % m < m := Nat.mod_lt _ (by omega)
  have hk_eq : k % m + m * (k / m) = k := Nat.mod_add_div k m
  rcases Nat.eq_zero_or_pos (k / m) with hr | hr
  · rw [hr, mul_zero, add_zero] at hk_eq
    exact hk_eq ▸ hmin _ hs hsm
  obtain ⟨x0, hx0, hx0n, hP0⟩ := hmin _ hs hsm
  have hx0_eq : (x0 - 1) % m + 1 + (x0 - 1) / m * m = x0 := by
    have := Nat.mod_add_div (x0 - 1) m
    rw [mul_comm] at this
    omega
  obtain ⟨a, ha⟩ : ∃ a, a = (x0 - 1) % m + 1 := ⟨_, rfl⟩
  rw [← ha] at hx0_eq
  have ham : a ≤ m := by
    have := Nat.mod_lt (x0 - 1) (show 0 < m by omega)
    omega
  have hmk' : m ≤ k := by nlinarith
  refine ⟨a, by omega, by omega, ?_⟩
  have h1 : P a ↔ P x0 := by
    rw [← hx0_eq]
    exact hperj _ _ (by omega) (by omega)
  have h2 : P (a + k % m) ↔ P (x0 + k % m) := by
    rw [← hx0_eq, show a + (x0 - 1) / m * m + k % m = a + k % m + (x0 - 1) / m * m by ring]
    exact hperj _ _ (by omega) (by omega)
  have hk' : k % m + k / m * m = k := by rw [Nat.mul_comm]; exact hk_eq
  have h3 : P (a + k % m) ↔ P (a + k) := by
    have := hperj (k / m) (a + k % m) (by omega) (by omega)
    rwa [show a + k % m + k / m * m = a + k by omega] at this
  rw [h1, ← h3, h2]
  exact hP0

end AquiferMemo
