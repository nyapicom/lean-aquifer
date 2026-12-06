import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference

/-! Memo entries on the minimum-degree core and cycle lengths of a finite simple graph. -/

namespace AquiferMemo

open SimpleGraph
open scoped Classical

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

end AquiferMemo
