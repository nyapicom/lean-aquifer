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

/-- An induced subgraph realizes only cycle lengths already realized in the original graph. -/
lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  intro n hn
  obtain ⟨v, p, hp, hlen⟩ := hn
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  exact ⟨f v, p.map f.toHom, Walk.IsCycle.map f.injective hp, by simpa using hlen⟩

/-- In a finite graph the set of possible cycle lengths is finite, so one can sum over it. -/
lemma cycleLengths_finite {V : Type} [Finite V] (G : SimpleGraph V) : G.cycleLengths.Finite := by
  apply (Set.finite_Iic (Nat.card V)).subset
  rintro _ ⟨v, w, hw, rfl⟩
  exact hw.length_le_natCard

end AquiferMemo
