/-
Memo entries on uncountable sets of real numbers (Aquifer dogfooding, 2026-12).
-/
import Mathlib

/-! Splitting uncountable sets of reals and choosing increasing sequences in them. -/

namespace AquiferMemo

/-- An uncountable set of reals is split by some point `z` into two uncountable parts (below and
above `z`); Erdős–Rado's Lemma 1 for ℝ, to divide an uncountable set into uncountable pieces. -/
theorem exists_split_uncountable_real {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ z : ℝ, ¬ (A ∩ Set.Iio z).Countable ∧ ¬ (A ∩ Set.Ioi z).Countable := by
  by_contra hcon
  push_neg at hcon
  apply hA
  let S : Set ℝ := {a ∈ A | ∀ q : ℚ, (a < q → ¬ (A ∩ Set.Iio (q : ℝ)).Countable) ∧
    ((q : ℝ) < a → ¬ (A ∩ Set.Ioi (q : ℝ)).Countable)}
  have hS : S.Subsingleton := by
    intro a ha b hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact (hb.2 q).2 hq2 (hcon q ((ha.2 q).1 hq1))
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact (ha.2 q).2 hq2 (hcon q ((hb.2 q).1 hq1))
  have hcover : A ⊆ (⋃ q : ℚ, ⋃ (_ : (A ∩ Set.Iio (q : ℝ)).Countable), A ∩ Set.Iio (q : ℝ)) ∪
      (⋃ q : ℚ, ⋃ (_ : (A ∩ Set.Ioi (q : ℝ)).Countable), A ∩ Set.Ioi (q : ℝ)) ∪ S := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inr haS
    · have : ∃ q : ℚ, (a < q ∧ (A ∩ Set.Iio (q : ℝ)).Countable) ∨
          ((q : ℝ) < a ∧ (A ∩ Set.Ioi (q : ℝ)).Countable) := by
        by_contra h
        push_neg at h
        exact haS ⟨ha, fun q => ⟨fun h1 h2 => absurd h2 ((h q).1 h1),
          fun h1 h2 => absurd h2 ((h q).2 h1)⟩⟩
      obtain ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := this
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨h2, ha, h1⟩⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨h2, ha, h1⟩⟩))
  refine Set.Countable.mono hcover ((Set.Countable.union ?_ ?_).union hS.countable)
  · exact Set.countable_iUnion fun q => Set.countable_iUnion fun h => h
  · exact Set.countable_iUnion fun q => Set.countable_iUnion fun h => h

/-- An uncountable set of reals contains `ω` uncountable blocks, each lying entirely below the
next (to build sequences or sets of a given order type inside an uncountable set). -/
theorem exists_blocks_uncountable_real {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ B : ℕ → Set ℝ, (∀ i, B i ⊆ A ∧ ¬ (B i).Countable) ∧
      ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y := by
  have h : ∀ C : Set ℝ, ∃ z : ℝ, ¬ C.Countable →
      ¬ (C ∩ Set.Iio z).Countable ∧ ¬ (C ∩ Set.Ioi z).Countable := by
    intro C
    by_cases hC : C.Countable
    · exact ⟨0, fun h => absurd hC h⟩
    · obtain ⟨z, hz⟩ := exists_split_uncountable_real hC
      exact ⟨z, fun _ => hz⟩
  choose zf hzf using h
  let nxt : Set ℝ → Set ℝ := fun C => C ∩ Set.Ioi (zf C)
  let R : ℕ → Set ℝ := fun n => nxt^[n] A
  have hRs : ∀ n, R (n + 1) = R n ∩ Set.Ioi (zf (R n)) := fun n =>
    Function.iterate_succ_apply' nxt n A
  have hR : ∀ n, ¬ (R n).Countable ∧ R n ⊆ A := by
    intro n
    induction n with
    | zero => exact ⟨hA, subset_rfl⟩
    | succ n ih =>
      rw [hRs]
      exact ⟨(hzf _ ih.1).2, Set.inter_subset_left.trans ih.2⟩
  have hanti : Antitone R := antitone_nat_of_succ_le fun n => by
    rw [hRs]; exact Set.inter_subset_left
  refine ⟨fun n => R n ∩ Set.Iio (zf (R n)), fun i => ⟨Set.inter_subset_left.trans (hR i).2,
    (hzf _ (hR i).1).1⟩, ?_⟩
  intro i j hij x hx y hy
  have hy' : y ∈ R (i + 1) := hanti hij hy.1
  rw [hRs] at hy'
  exact lt_trans hx.2 hy'.2

/-- An uncountable set of reals contains a strictly increasing sequence. -/
theorem exists_strictMono_uncountable_real {A : Set ℝ} (hA : ¬ A.Countable) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ i, f i ∈ A := by
  obtain ⟨B, hB, hord⟩ := exists_blocks_uncountable_real hA
  have hne : ∀ i, (B i).Nonempty := fun i =>
    Set.nonempty_iff_ne_empty.mpr fun h => (hB i).2 (h ▸ Set.countable_empty)
  choose f hf using hne
  exact ⟨f, strictMono_nat_of_lt_succ fun n => hord n (n + 1) n.lt_succ_self _ (hf n) _ (hf (n + 1)),
    fun i => (hB i).1 (hf i)⟩

/-- Choosing one point from each of increasing uncountable blocks of reals while avoiding a
countable set `E` and, for each earlier point `x`, a countable set `U x`: there is an increasing
sequence in the blocks, outside `E`, whose later terms avoid `U` of the earlier ones (a greedy
construction of a set with no `U`-pairs, as in Erdős–Rado's proof of (29)). -/
theorem exists_seq_avoid_blocks_real (Bl : ℕ → Set ℝ) (hBl : ∀ i, ¬ (Bl i).Countable)
    (hord : ∀ i j, i < j → ∀ x ∈ Bl i, ∀ y ∈ Bl j, x < y) (E : Set ℝ) (hE : E.Countable)
    (U : ℝ → Set ℝ) (hU : ∀ i, ∀ x ∈ Bl i, (U x).Countable) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ n, ∃ i, f n ∈ Bl i) ∧ (∀ n, f n ∉ E) ∧
      ∀ i j, i < j → f j ∉ U (f i) := by
  obtain ⟨f, hP, hr⟩ := exists_seq_of_forall_finset_exists
    (fun x => (∃ i, x ∈ Bl i) ∧ x ∉ E) (fun x y => x < y ∧ y ∉ U x) (by
      intro s hs
      choose! idx hidx using fun x (hx : x ∈ s) => (hs x hx).1
      let k := s.sup idx + 1
      have hC : (E ∪ ⋃ x ∈ s, U x).Countable :=
        hE.union (s.countable_toSet.biUnion fun x hx => hU _ x (hidx x hx))
      obtain ⟨y, hy, hyC⟩ : ∃ y ∈ Bl k, y ∉ E ∪ ⋃ x ∈ s, U x := by
        by_contra h
        push_neg at h
        exact hBl k (hC.mono h)
      refine ⟨y, ⟨⟨k, hy⟩, fun h => hyC (Or.inl h)⟩, fun x hx => ⟨?_, fun h => hyC
        (Or.inr (Set.mem_biUnion hx h))⟩⟩
      exact hord _ _ (Nat.lt_succ_of_le (Finset.le_sup hx)) x (hidx x hx) y hy)
  exact ⟨f, strictMono_nat_of_lt_succ fun n => (hr n (n + 1) n.lt_succ_self).1,
    fun n => (hP n).1, fun n => (hP n).2, fun i j h => (hr i j h).2⟩

end AquiferMemo
