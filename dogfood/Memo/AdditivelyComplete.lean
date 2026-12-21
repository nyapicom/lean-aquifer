/-
Memo entries on additive completeness, subset-sum unions, and doubling-sequence gluing (Aquifer dogfooding, 2026-12).
-/
import AquiferMemo.CompleteSeq
import FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.CompletePartialOrder

/-! Additive completeness criteria: disjoint union of subset sums, Graham's doubling-sequence gluing, and binomial doubling bounds. -/

namespace AquiferMemo

open Finset

/-- Disjoint union additivity for `subsetSums`: if `U` and `W` are disjoint subsets of an
`AddCommMonoid M`, `x ∈ subsetSums U`, and `y ∈ subsetSums W`, then `x + y ∈ subsetSums (U ∪ W)`.
Use when combining independent subset-sum constructions (such as a finite residue block and an
arithmetic progression or doubling tail) on disjoint parts of a set. -/
theorem add_mem_subsetSums_union {M : Type*} [AddCommMonoid M] {U W : Set M}
    (hUW : Disjoint U W) {x y : M} (hx : x ∈ subsetSums U) (hy : y ∈ subsetSums W) :
    x + y ∈ subsetSums (U ∪ W) := by
  classical
  rcases hx with ⟨A, hAU, rfl⟩
  rcases hy with ⟨B, hBW, rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    exact Set.disjoint_left.mp hUW (hAU ha) (hBW hb)
  refine ⟨A ∪ B, ?_, (Finset.sum_union hAB).symm⟩
  intro z hz
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hA | hB
  · exact Or.inl (hAU hA)
  · exact Or.inr (hBW hB)

/-- Doubling-sequence remainder split: if `K > 0` and `w : ℕ → ℕ` satisfies `w 0 ≤ K` and
`w (j + 1) ≤ 2 * w j` for all `j`, then every natural number `x ≤ (K - 1) + ∑ j ∈ Finset.range m, w j`
can be written as `r + ∑ j ∈ t, w j` with `r < K` and `t ⊆ Finset.range m`. Use as the inductive
greedy-covering engine behind Graham's gluing criterion for additive completeness. -/
theorem exists_split_of_doubling_seq {K : ℕ} (hK : 0 < K) {w : ℕ → ℕ}
    (hw0 : w 0 ≤ K) (hstep : ∀ m, w (m + 1) ≤ 2 * w m) (m : ℕ) :
    ∀ x ≤ (K - 1) + ∑ j ∈ Finset.range m, w j,
      ∃ r < K, ∃ t ⊆ Finset.range m, x = r + ∑ j ∈ t, w j := by
  have hw_le : ∀ n, w n ≤ K + ∑ j ∈ Finset.range n, w j := by
    intro n
    induction n with
    | zero => simpa using hw0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hstep n
      omega
  let w' : ℕ ⊕ Fin (K - 1) → ℕ := Sum.elim w (fun _ => 1)
  let s : ℕ → Finset (ℕ ⊕ Fin (K - 1)) := fun n =>
    (Finset.univ.image Sum.inr) ∪ ((Finset.range n).image Sum.inl)
  have hsum : ∀ n, ∑ i ∈ s n, w' i = (K - 1) + ∑ j ∈ Finset.range n, w j := by
    intro n
    have hdisj : Disjoint (Finset.univ.image (Sum.inr : Fin (K - 1) → ℕ ⊕ Fin (K - 1)))
        ((Finset.range n).image Sum.inl) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩
      cases h
    dsimp [s, w']
    rw [Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab),
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inl.inj hab)]
    simp
  have hcov : ∀ n, ∀ x ≤ ∑ i ∈ s n, w' i, ∃ T ⊆ s n, ∑ i ∈ T, w' i = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx' : x ≤ (Finset.univ : Finset (Fin (K - 1))).card := by
        simpa [hsum 0] using hx
      obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq hx'
      refine ⟨U.image Sum.inr, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_image, s, Finset.range_zero, Finset.image_empty,
          Finset.union_empty] at hz ⊢
        rcases hz with ⟨a, _, rfl⟩
        exact ⟨a, Finset.mem_univ a, rfl⟩
      · rw [Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab)]
        simpa [w'] using hUcard
    | succ n ih =>
      have hnot : Sum.inl n ∉ s n := by
        simp [s]
      have hs_eq : s (n + 1) = insert (Sum.inl n) (s n) := by
        ext z
        rcases z with j | a
        · simp [s, Finset.range_add_one]
        · simp [s]
      rw [hs_eq]
      refine AquiferMemo.subsetSum_insert_covers hnot w' ih ?_
      rw [hsum n]
      have := hw_le n
      dsimp [w']
      omega
  intro x hx
  rw [← hsum m] at hx
  obtain ⟨T, hTs, hTx⟩ := hcov m x hx
  let t : Finset ℕ := (Finset.range m).filter (fun j => Sum.inl j ∈ T)
  let u : Finset (Fin (K - 1)) := Finset.univ.filter (fun a => Sum.inr a ∈ T)
  have hT_eq : T = u.image Sum.inr ∪ t.image Sum.inl := by
    ext z
    rcases z with j | a
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, t, u]
      constructor
      · intro hz
        right
        have hzs := hTs hz
        simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_range] at hzs
        rcases hzs with ⟨_, h⟩ | ⟨j', hj', hj'eq⟩
        · cases h
        · obtain rfl := Sum.inl.inj hj'eq
          exact ⟨_, ⟨Finset.mem_range.mpr hj', hz⟩, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨j', ⟨_, hj'⟩, hj'eq⟩)
        · cases h
        · obtain rfl := Sum.inl.inj hj'eq
          exact hj'
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, t, u]
      constructor
      · intro hz
        left
        exact ⟨a, ⟨Finset.mem_univ a, hz⟩, rfl⟩
      · rintro (⟨a', ⟨_, ha'⟩, ha'eq⟩ | ⟨_, _, h⟩)
        · obtain rfl := Sum.inr.inj ha'eq
          exact ha'
        · cases h
  have hdisj_ut : Disjoint (u.image (Sum.inr : Fin (K - 1) → ℕ ⊕ Fin (K - 1))) (t.image Sum.inl) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨_, _, rfl⟩
    rcases hz2 with ⟨_, _, h⟩
    cases h
  refine ⟨u.card, ?_, t, Finset.filter_subset _ _, ?_⟩
  · have : u.card ≤ K - 1 := by simpa using Finset.card_le_univ u
    omega
  · rw [← hTx, hT_eq, Finset.sum_union hdisj_ut,
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab),
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inl.inj hab)]
    simp [w']

/-- Graham's interval-and-doubling gluing criterion for additive completeness: if `subsetSums U`
contains a contiguous interval `[d, d + K)` (`0 < K`) and `W` (disjoint from `U`) contains the
range of an injective positive sequence `w : ℕ → ℕ` with `w 0 ≤ K` and `w (m + 1) ≤ 2 * w m` for
all `m`, then `IsAddComplete (U ∪ W)`. Use to extend a finite-length interval of subset sums to all
sufficiently large integers via a sparse doubling tail. -/
theorem isAddComplete_of_interval_and_doubling_seq {U W : Set ℕ} (hUW : Disjoint U W)
    {d K : ℕ} (hK : 0 < K) (hU : ∀ r < K, d + r ∈ subsetSums U)
    {w : ℕ → ℕ} (hw_inj : Function.Injective w) (hw_mem : ∀ m, w m ∈ W)
    (hw_pos : ∀ m, 0 < w m) (hw0 : w 0 ≤ K) (hstep : ∀ m, w (m + 1) ≤ 2 * w m) :
    IsAddComplete (U ∪ W) := by
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨d, fun n hn => ?_⟩
  have hsum_ge : ∀ m, m ≤ ∑ j ∈ Finset.range m, w j := by
    intro m
    calc m = ∑ _j ∈ Finset.range m, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range m, w j := Finset.sum_le_sum fun j _ => hw_pos j
  have hx_le : n - d ≤ (K - 1) + ∑ j ∈ Finset.range (n - d), w j :=
    le_trans (hsum_ge (n - d)) (Nat.le_add_left _ _)
  obtain ⟨r, hrK, t, _, hsplit⟩ := exists_split_of_doubling_seq hK hw0 hstep (n - d) (n - d) hx_le
  have hn_eq : n = (d + r) + ∑ j ∈ t, w j := by omega
  rw [hn_eq]
  refine add_mem_subsetSums_union hUW (hU r hrK) ?_
  refine ⟨t.image w, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact hw_mem j
  · rw [Finset.sum_image (fun a _ b _ hab => hw_inj hab)]

/-- Binomial doubling bound for natural powers: if `2 * k * d ≤ x`, then `(x + d) ^ k ≤ 2 * x ^ k`.
Use to verify the doubling condition `w (m + 1) ≤ 2 * w m` for sequences of `k`-th powers `(x_m)^k`
whose bases grow by small steps `d = x_{m+1} - x_m`. -/
theorem add_pow_le_two_mul_pow {k x d : ℕ} (h : 2 * k * d ≤ x) :
    (x + d) ^ k ≤ 2 * x ^ k := by
  have hterm : ∀ i ≤ k, 2 ^ i * (k.choose i * x ^ (k - i) * d ^ i) ≤ x ^ k := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hik : i < k := hi
      have hih := ih (le_of_lt hik)
      have hmul : (i + 1) * (2 ^ (i + 1) * (k.choose (i + 1) * x ^ (k - (i + 1)) * d ^ (i + 1))) ≤
          x ^ k := by
        have hch : k.choose (i + 1) * (i + 1) = k.choose i * (k - i) :=
          Nat.choose_succ_right_eq k i
        have hpow_x : x ^ (k - i) = x ^ (k - (i + 1)) * x := by
          have hsub : k - i = (k - (i + 1)) + 1 := by omega
          rw [hsub, pow_succ]
        have hstep_d : 2 * (k - i) * d ≤ x :=
          le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (Nat.sub_le k i))) h
        calc (i + 1) * (2 ^ (i + 1) * (k.choose (i + 1) * x ^ (k - (i + 1)) * d ^ (i + 1)))
            = 2 ^ i * ((k.choose (i + 1) * (i + 1)) * x ^ (k - (i + 1)) * d ^ i) * (2 * d) := by
                rw [pow_succ, pow_succ]; ring
          _ = 2 ^ i * ((k.choose i * (k - i)) * x ^ (k - (i + 1)) * d ^ i) * (2 * d) := by
                rw [hch]
          _ = 2 ^ i * (k.choose i * x ^ (k - (i + 1)) * d ^ i) * (2 * (k - i) * d) := by ring
          _ ≤ 2 ^ i * (k.choose i * x ^ (k - (i + 1)) * d ^ i) * x :=
                Nat.mul_le_mul_left _ hstep_d
          _ = 2 ^ i * (k.choose i * (x ^ (k - (i + 1)) * x) * d ^ i) := by ring
          _ = 2 ^ i * (k.choose i * x ^ (k - i) * d ^ i) := by rw [hpow_x]
          _ ≤ x ^ k := hih
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)) hmul
  have hgeom : ∀ n, ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.reduceSubDiff]
      have : 2 ^ (n + 1) + 2 * 2 ^ n = 2 * 2 ^ (n + 1) := by rw [pow_succ']; ring
      omega
  have hscaled : 2 ^ k * (x + d) ^ k ≤ 2 ^ k * (2 * x ^ k) := by
    rw [add_comm x d, add_pow, Finset.mul_sum]
    calc ∑ i ∈ Finset.range (k + 1), 2 ^ k * (d ^ i * x ^ (k - i) * k.choose i)
        ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) * x ^ k := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h2 : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hik]
          calc 2 ^ k * (d ^ i * x ^ (k - i) * k.choose i)
              = 2 ^ (k - i) * (2 ^ i * (k.choose i * x ^ (k - i) * d ^ i)) := by rw [h2]; ring
            _ ≤ 2 ^ (k - i) * x ^ k := Nat.mul_le_mul_left _ (hterm i hik)
      _ = (∑ i ∈ Finset.range (k + 1), 2 ^ (k - i)) * x ^ k := by rw [← Finset.sum_mul]
      _ ≤ (2 * 2 ^ k) * x ^ k := Nat.mul_le_mul_right _ (hgeom k)
      _ = 2 ^ k * (2 * x ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by positivity)

end AquiferMemo
