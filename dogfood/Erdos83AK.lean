/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/83.lean (Apache-2.0):
`Erdos83.erdos_83.variants.ahlswede_khachatrian`, the complete intersection theorem
(Ahlswede–Khachatrian, Europ. J. Combin. 18 (1997) 125–136; free copy
https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf).

Proof plan (`pre L = {x | x < L}`, `fam r` = k-sets with `≥ t + r` elements in `pre (t + 2r)`,
`c = k - t + 1`). Only `∃ r` is needed, so no exact optimum, no uniqueness.
0. Small `n` (`n + t ≤ 2k`): every k-set is in `fam (k - t)`.
1. Shifting (`UV.compression {i} {j}`) keeps size, uniformity, t-intersection; an optimal family
   of least weight is left-compressed (`exists_optimal_leftComp`).
2. Complement-reverse duality `𝒜 ↦ {rev Aᶜ}`: optimal, left-compressed for `(n - k, n - 2k + t)`.
3. Lemma 6 of AK (pushing–pulling) as a one-step descent of prefix invariance: optimal +
   left-compressed + `c (t + 2r + 1) < n (r + 1)` + invariant on `pre L` with `L > t + 2r`
   ⇒ invariant on `pre (L - 1)` (`prefix_descent`; paper pp. 129–132, cases (a) and (b)).
   From `L = n` down: invariant on `pre (t + 2r)` (`prefixInv_window`).
4. Choose `r` least with `c (t + 2r + 1) < n (r + 1)`, `ρ ∈ {r, r - 1}` with
   `n ρ < c (t + 2ρ - 1)` (`choose_r`). Apply 3 to `𝒜` at `r` and to its dual at `k - t - ρ`.
5. Lemma 7 of AK in trace form (`cross_union`): a member's trace on `pre a` and another member's
   complement trace on `[b, n)` together have `≥ n - k + t` points. Hence `𝒜 ⊆ fam r` or
   `𝒜 ⊆ fam ρ` (`exists_subset_fam`), and `#F ≤ #𝒜 ≤ #(fam _)`.
Paper notes (steps with page numbers, Mathlib names, edge cases): dogfood/notes/erdos83-ak-paper.md.

次: Finish. All sections done, no `sorry`; `verify Erdos83AK.erdos_83_ak` passes (L1, 2026-12-16).
Section 3 (`prefix_descent`) is proved in trace form via defects (`defects`, `no_defect`, cases
(a) `noncentral_le` + `arith_noncentral`, (b) `central_le` + `exists_many_avoid` + `arith_central`).
Memo candidates: `exists_extend_avoid`, `trace_tinter`, `mem_of_trace_subset`, `exists_push`,
`card_trace_eq`, `exists_many_avoid`, `card_le_of_replace`.
-/
import FormalConjectures.ErdosProblems.«83»

open Finset

namespace Erdos83AK

variable {n : ℕ}

/-! ### Definitions -/

/-- All members have `k` elements. -/
def Uniform (k : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop := ∀ A ∈ 𝒜, #A = k

/-- Any two members (possibly equal) share at least `t` elements. -/
def TInter (t : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop := ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B)

/-- `𝒜` is a largest `k`-uniform `t`-intersecting family on `Fin n`. -/
def Optimal (k t : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  Uniform k 𝒜 ∧ TInter t 𝒜 ∧ ∀ ℬ : Finset (Finset (Fin n)), Uniform k ℬ → TInter t ℬ → #ℬ ≤ #𝒜

/-- Left-compressed: replacing an element `j` of a member by a smaller unused `i` stays inside. -/
def LeftComp (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜

/-- The prefix `{x | x < L}` of `Fin n`. -/
def pre (n L : ℕ) : Finset (Fin n) := {x | (x : ℕ) < L}

/-- Membership of a `k`-set in `𝒜` depends only on its trace on `pre n L`. -/
def PrefixInv (k : ℕ) (𝒜 : Finset (Finset (Fin n))) (L : ℕ) : Prop :=
  ∀ B C : Finset (Fin n), #B = k → #C = k → B ∩ pre n L = C ∩ pre n L → (B ∈ 𝒜 ↔ C ∈ 𝒜)

/-- The Ahlswede–Khachatrian family, written as in the formal-conjectures statement. -/
def fam (n k t r : ℕ) : Finset (Finset (Fin n)) :=
  {A : Finset (Fin n) | A.card = k ∧ t + r ≤ (A.filter fun i : Fin n => (i : ℕ) < t + 2 * r).card}

/-- Complement, then reverse the ground set: the dual family. -/
def dual (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  𝒜.image fun A => (Aᶜ).map Fin.revPerm.toEmbedding

/-! ### Section 1: shifting, optimal left-compressed families, duality -/

/-- The shift of a single set: `UV.compress {i} {j} A` replaces `j ∈ A` by `i ∉ A`, else
leaves `A` alone. -/
lemma compress_single {α : Type*} [DecidableEq α] (i j : α) (A : Finset α) :
    UV.compress {i} {j} A = if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
  unfold UV.compress
  by_cases h : i ∉ A ∧ j ∈ A
  · have hij : i ≠ j := fun e => h.1 (e ▸ h.2)
    rw [if_pos (by simp [h.1, h.2]), if_pos h]
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    by_cases hx : x = i
    · subst hx; simp [hij]
    · simp [hx]; tauto
  · rw [if_neg (by simpa using h), if_neg h]

/-- Members of a shifted family: kept members whose shift is also present, or shifted sets. -/
lemma mem_compression_single {α : Type*} [DecidableEq α] {i j : α} {𝒜 : Finset (Finset α)}
    {A' : Finset α} (h : A' ∈ UV.compression {i} {j} 𝒜) :
    (A' ∈ 𝒜 ∧ (i ∉ A' → j ∈ A' → insert i (A'.erase j) ∈ 𝒜)) ∨
      (∃ A ∈ 𝒜, i ∉ A ∧ j ∈ A ∧ A' = insert i (A.erase j)) := by
  rw [UV.mem_compression] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, B, hB, hBe⟩
  · left
    refine ⟨h1, fun hi hj => ?_⟩
    rwa [compress_single, if_pos ⟨hi, hj⟩] at h2
  · right
    rw [compress_single] at hBe
    split_ifs at hBe with hc
    · exact ⟨B, hB, hc.1, hc.2, hBe.symm⟩
    · exact absurd (hBe ▸ hB) h1

/-- Shifting both sets keeps the size of their intersection. -/
lemma card_inter_shift_both {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (hjA : j ∈ A) (hiB : i ∉ B) (hjB : j ∈ B) :
    #(insert i (A.erase j) ∩ insert i (B.erase j)) = #(A ∩ B) := by
  have : insert i (A.erase j) ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
    ext x; simp only [mem_inter, mem_insert, mem_erase]; tauto
  rw [this, card_insert_of_notMem (by simp [hiA]), card_erase_of_mem (by simp [hjA, hjB])]
  have : 0 < #(A ∩ B) := card_pos.2 ⟨j, mem_inter.2 ⟨hjA, hjB⟩⟩
  omega

/-- Shifting `A` does not shrink its intersection with `B` unless `B` contains `j` but not `i`. -/
lemma card_inter_shift_le {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (hjA : j ∈ A) (hB : j ∉ B ∨ i ∈ B) :
    #(A ∩ B) ≤ #(insert i (A.erase j) ∩ B) := by
  rcases hB with hjB | hiB
  · apply card_le_card
    intro x hx
    simp only [mem_inter, mem_insert, mem_erase] at hx ⊢
    exact ⟨Or.inr ⟨fun e => hjB (e ▸ hx.2), hx.1⟩, hx.2⟩
  · have : insert i (A.erase j) ∩ B = insert i ((A ∩ B).erase j) := by
      ext x
      simp only [mem_inter, mem_insert, mem_erase]
      by_cases hx : x = i
      · subst hx; simp [hiB]
      · simp [hx]; tauto
    rw [this, card_insert_of_notMem (by simp [hiA])]
    have := pred_card_le_card_erase (s := A ∩ B) (a := j)
    omega

/-- When `B` contains `j` but not `i`, shifting `A` against `B` is shifting `B` against `A`. -/
lemma inter_shift_eq {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (hiB : i ∉ B) :
    insert i (A.erase j) ∩ B = A ∩ insert i (B.erase j) := by
  ext x
  simp only [mem_inter, mem_insert, mem_erase]
  by_cases hx : x = i
  · subst hx; simp [hiA, hiB]
  · simp [hx]; tauto

/-- A shifted member against a kept member still meets in `t` points. -/
lemma tinter_shift_mixed {t : ℕ} {i j : Fin n} {𝒜 : Finset (Finset (Fin n))} (h : TInter t 𝒜)
    {A B : Finset (Fin n)} (hA : A ∈ 𝒜) (hiA : i ∉ A) (hjA : j ∈ A) (hB : B ∈ 𝒜)
    (hB' : i ∉ B → j ∈ B → insert i (B.erase j) ∈ 𝒜) :
    t ≤ #(insert i (A.erase j) ∩ B) := by
  by_cases hc : i ∉ B ∧ j ∈ B
  · rw [inter_shift_eq hiA hc.1]; exact h _ hA _ (hB' hc.1 hc.2)
  · exact (h A hA B hB).trans (card_inter_shift_le hiA hjA (by tauto))

/-- Shifting (UV-compression with singletons) keeps a family `t`-intersecting. -/
lemma tinter_compression {t : ℕ} (i j : Fin n) {𝒜 : Finset (Finset (Fin n))}
    (h : TInter t 𝒜) : TInter t (UV.compression {i} {j} 𝒜) := by
  intro A' hA' B' hB'
  rcases mem_compression_single hA' with ⟨hA1, hA2⟩ | ⟨A, hA, hiA, hjA, rfl⟩ <;>
    rcases mem_compression_single hB' with ⟨hB1, hB2⟩ | ⟨B, hB, hiB, hjB, rfl⟩
  · exact h _ hA1 _ hB1
  · rw [inter_comm]; exact tinter_shift_mixed h hB hiB hjB hA1 hA2
  · exact tinter_shift_mixed h hA hiA hjA hB1 hB2
  · rw [card_inter_shift_both hiA hjA hiB hjB]; exact h _ hA _ hB

/-- Shifting `j` to `i` changes the element sum by `i - j`. -/
lemma sum_shift {i j : Fin n} {A : Finset (Fin n)} (hiA : i ∉ A) (hjA : j ∈ A) :
    (∑ a ∈ insert i (A.erase j), (a : ℕ)) + j = i + ∑ a ∈ A, (a : ℕ) := by
  rw [sum_insert (by simp [hiA]), add_assoc, sum_erase_add _ _ hjA]

/-- A shift `j → i` with `i < j` that moves some member out of the family lowers the total
weight `∑ A, ∑ a ∈ A, a`. -/
lemma weight_compression_lt {i j : Fin n} (hij : i < j) {𝒜 : Finset (Finset (Fin n))}
    {A : Finset (Fin n)} (hA : A ∈ 𝒜) (hjA : j ∈ A) (hiA : i ∉ A)
    (hn : insert i (A.erase j) ∉ 𝒜) :
    ∑ B ∈ UV.compression {i} {j} 𝒜, ∑ a ∈ B, (a : ℕ) < ∑ B ∈ 𝒜, ∑ a ∈ B, (a : ℕ) := by
  have hij' : (i : ℕ) < j := hij
  rw [UV.compression, sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn]
  conv_rhs => rw [← filter_union_filter_not_eq (fun a => UV.compress {i} {j} a ∈ 𝒜) 𝒜,
    sum_union (disjoint_filter_filter_not _ _ _)]
  refine Nat.add_lt_add_left (sum_lt_sum ?_ ?_) _
  · intro B _
    rw [compress_single]
    split_ifs with hc
    · have := sum_shift hc.1 hc.2; omega
    · exact le_rfl
  · refine ⟨A, mem_filter.2 ⟨hA, by rwa [compress_single, if_pos ⟨hiA, hjA⟩]⟩, ?_⟩
    rw [compress_single, if_pos ⟨hiA, hjA⟩]
    have := sum_shift hiA hjA; omega

/-- There is a largest `k`-uniform `t`-intersecting family that is left-compressed
(take one of least total weight `∑ A, ∑ a ∈ A, a`; a nontrivial shift would lower it). -/
lemma exists_optimal_leftComp (n k t : ℕ) :
    ∃ 𝒜 : Finset (Finset (Fin n)), Optimal k t 𝒜 ∧ LeftComp 𝒜 := by
  classical
  set S : Finset (Finset (Finset (Fin n))) := univ.filter (fun 𝒜 => Uniform k 𝒜 ∧ TInter t 𝒜)
    with hSdef
  have hS : (∅ : Finset (Finset (Fin n))) ∈ S :=
    mem_filter.2 ⟨mem_univ _, by simp [Uniform], by simp [TInter]⟩
  obtain ⟨𝒜₀, h𝒜₀S, hmax⟩ := S.exists_max_image card ⟨_, hS⟩
  obtain ⟨𝒜, h𝒜S', hmin⟩ := (S.filter fun 𝒜 => #𝒜 = #𝒜₀).exists_min_image
    (fun 𝒜 => ∑ A ∈ 𝒜, ∑ a ∈ A, (a : ℕ)) ⟨𝒜₀, mem_filter.2 ⟨h𝒜₀S, rfl⟩⟩
  simp only [S, mem_filter, mem_univ, true_and] at h𝒜S' hmax hmin
  obtain ⟨⟨hu, ht⟩, hcard⟩ := h𝒜S'
  refine ⟨𝒜, ⟨hu, ht, fun ℬ hℬu hℬt => hcard ▸ hmax ℬ ⟨hℬu, hℬt⟩⟩, ?_⟩
  intro i j hij A hA hjA hiA
  by_contra hn
  have hu' : Uniform k (UV.compression {i} {j} 𝒜) := fun B hB =>
    Set.Sized.uvCompression (by simp) (fun A hA => hu A hA) hB
  have := hmin (UV.compression {i} {j} 𝒜)
    ⟨⟨hu', tinter_compression i j ht⟩, by rw [UV.card_compression, hcard]⟩
  exact absurd this (not_le.2 (weight_compression_lt hij hA hjA hiA hn))

/-- Membership in the complement-reverse of a set. -/
lemma mem_dualSet {A : Finset (Fin n)} {x : Fin n} :
    x ∈ (Aᶜ).map Fin.revPerm.toEmbedding ↔ x.rev ∉ A := by
  simp [mem_map_equiv]

/-- Complement-reverse is injective. -/
lemma dualSet_injective :
    Function.Injective fun A : Finset (Fin n) => (Aᶜ).map Fin.revPerm.toEmbedding := by
  intro A B h
  ext x
  have := congrArg (x.rev ∈ ·) h
  simp only [mem_dualSet, Fin.rev_rev, eq_iff_iff] at this
  tauto

lemma card_dualSet (A : Finset (Fin n)) : #((Aᶜ).map Fin.revPerm.toEmbedding) = n - #A := by
  simp [card_compl]

lemma card_dual (𝒜 : Finset (Finset (Fin n))) : #(dual 𝒜) = #𝒜 :=
  card_image_of_injective _ dualSet_injective

lemma uniform_dual {k : ℕ} {𝒜 : Finset (Finset (Fin n))} (h : Uniform k 𝒜) :
    Uniform (n - k) (dual 𝒜) := by
  intro D hD
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
  rw [card_dualSet, h A hA]

lemma tinter_dual {k t : ℕ} {𝒜 : Finset (Finset (Fin n))} (hu : Uniform k 𝒜)
    (h : TInter t 𝒜) : TInter (n + t - 2 * k) (dual 𝒜) := by
  intro D hD E hE
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hE
  have : (Aᶜ).map Fin.revPerm.toEmbedding ∩ (Bᶜ).map Fin.revPerm.toEmbedding =
      ((A ∪ B)ᶜ).map Fin.revPerm.toEmbedding := by
    ext x; simp only [mem_inter, mem_dualSet, mem_union]; tauto
  rw [this, card_dualSet]
  have h1 := card_union_add_card_inter A B
  have h2 : #(A ∪ B) ≤ n := (card_le_univ _).trans (by simp)
  have h3 := h A hA B hB
  rw [hu A hA, hu B hB] at h1
  omega

/-- The dual of a largest `k`-uniform `t`-intersecting family is a largest `(n - k)`-uniform
`(n - 2k + t)`-intersecting family. -/
lemma optimal_dual {k t : ℕ} (hkn : k ≤ n) (hn : 2 * k ≤ n + t) {𝒜 : Finset (Finset (Fin n))}
    (h : Optimal k t 𝒜) : Optimal (n - k) (n + t - 2 * k) (dual 𝒜) := by
  refine ⟨uniform_dual h.1, tinter_dual h.1 h.2.1, fun ℬ hu ht => ?_⟩
  have h1 := uniform_dual hu
  have h2 := tinter_dual hu ht
  rw [show n - (n - k) = k by omega] at h1
  rw [show n + (n + t - 2 * k) - 2 * (n - k) = t by omega] at h2
  have := h.2.2 _ h1 h2
  rw [card_dual] at this
  rwa [card_dual]

/-- The dual of a left-compressed family is left-compressed. -/
lemma leftComp_dual {𝒜 : Finset (Finset (Fin n))} (h : LeftComp 𝒜) : LeftComp (dual 𝒜) := by
  intro i j hij D hD hjD hiD
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
  rw [mem_dualSet] at hjD
  rw [mem_dualSet, not_not] at hiD
  have hA' := h j.rev i.rev (Fin.rev_lt_rev.2 hij) A hA hiD hjD
  refine mem_image.2 ⟨_, hA', ?_⟩
  have hij' : i ≠ j := hij.ne
  ext x
  simp only [mem_dualSet, mem_insert, mem_erase, Fin.rev_inj]
  by_cases hx : x = i
  · subst hx; simp [hij', hiD]
  · by_cases hxj : x = j
    · subst hxj; simp [hx, hjD]
    · simp [hx, hxj]

/-- Every family is prefix invariant on a prefix covering the ground set. -/
lemma prefixInv_of_le {k L : ℕ} (𝒜 : Finset (Finset (Fin n))) (hL : n ≤ L) :
    PrefixInv k 𝒜 L := by
  have hpre : pre n L = univ := by
    ext x; simp only [pre, mem_filter, mem_univ, true_and, iff_true]; have := x.isLt; omega
  intro B C _ _ h
  simp only [hpre, inter_univ] at h
  rw [h]

/-! ### Section 2: choice of `r`, Lemma 7 of AK, assembly -/

/-- The two parameters: `r` with `(k-t+1)(t+2r+1) < n (r+1)` and `ρ ≤ r ≤ ρ + 1` with
`n ρ < (k-t+1)(t+2ρ-1)` (the dual condition). False for `t = 1` (`ρ = 0` fails). -/
lemma choose_r {n k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t) :
    ∃ r ρ : ℕ, ρ ≤ r ∧ r ≤ ρ + 1 ∧ ρ ≤ k - t ∧
      (k - t + 1) * (t + 2 * r + 1) < n * (r + 1) ∧ n * ρ < (k - t + 1) * (t + 2 * ρ - 1) := by
  generalize hcdef : k - t + 1 = c
  have hc1 : 1 ≤ c := by omega
  have hnc : 2 * c + t ≤ n + 1 := by omega
  have hex : ∃ r, c * (t + 2 * r + 1) < n * (r + 1) :=
    ⟨c, by nlinarith [Nat.mul_le_mul_right (c + 1) hnc]⟩
  obtain ⟨r, hr, hmin⟩ : ∃ r, c * (t + 2 * r + 1) < n * (r + 1) ∧
      ∀ m < r, ¬ c * (t + 2 * m + 1) < n * (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hrc : r ≤ c := by
    by_contra h
    exact hmin c (by omega) (by nlinarith [Nat.mul_le_mul_right (c + 1) hnc])
  by_cases h1 : n * r < c * (t + 2 * r - 1)
  · refine ⟨r, r, le_rfl, by omega, ?_, hr, h1⟩
    by_contra hcon
    have hrc' : r = c := by omega
    subst hrc'
    have : (t + 2 * r - 1) * r ≤ n * r := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have hr0 : r ≠ 0 := by
      rintro h0
      apply h1
      rw [h0, Nat.mul_zero]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hm := hmin s (by omega)
    rw [show t + 2 * (s + 1) - 1 = t + 2 * s + 1 by omega] at h1
    refine ⟨s + 1, s, by omega, le_rfl, by omega, hr, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, t + 2 * s + 1 = u + 2 := ⟨t + 2 * s - 1, by omega⟩
    rw [show t + 2 * s - 1 = u by omega]
    rw [hu] at h1 hm
    nlinarith

/-- Iterated left shifts: points `Z` below `L` missing from a member `A` of a left-compressed
family can replace as many points of `A` at or above `L`. The result is a member of the same size
whose trace on `pre n L` is `(A ∩ pre n L) ∪ Z`. -/
lemma exists_push {L : ℕ} {𝒜 : Finset (Finset (Fin n))} (hlc : LeftComp 𝒜) {A : Finset (Fin n)}
    (hA : A ∈ 𝒜) {Z : Finset (Fin n)} (hZ : Z ⊆ pre n L) (hZA : Disjoint Z A)
    (hcard : #Z ≤ #(A \ pre n L)) :
    ∃ A' ∈ 𝒜, A' ∩ pre n L = (A ∩ pre n L) ∪ Z ∧ #A' = #A := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨A, hA, by simp, rfl⟩
  | @insert z Z hz ih =>
    obtain ⟨A0, hA0, htr, hcA0⟩ := ih ((subset_insert _ _).trans hZ)
      (disjoint_of_subset_left (subset_insert _ _) hZA)
      ((card_le_card (subset_insert _ _)).trans hcard)
    have hzL : z ∈ pre n L := hZ (mem_insert_self _ _)
    have hzA : z ∉ A := disjoint_left.1 hZA (mem_insert_self _ _)
    have hzA0 : z ∉ A0 := by
      intro h
      have : z ∈ A0 ∩ pre n L := mem_inter.2 ⟨h, hzL⟩
      rw [htr] at this
      simp only [mem_union, mem_inter] at this
      tauto
    have hdisj : Disjoint (A ∩ pre n L) Z := disjoint_left.2 fun x hx hxZ =>
      disjoint_left.1 hZA (mem_insert_of_mem hxZ) (mem_inter.1 hx).1
    have h1 := card_sdiff_add_card_inter A0 (pre n L)
    have h2 := card_sdiff_add_card_inter A (pre n L)
    rw [htr, card_union_of_disjoint hdisj] at h1
    rw [card_insert_of_notMem hz] at hcard
    obtain ⟨j, hj⟩ : (A0 \ pre n L).Nonempty := by
      rw [← card_pos]; omega
    rw [mem_sdiff] at hj
    have hzj : z < j := by
      have := hj.2
      simp only [pre, mem_filter, mem_univ, true_and, not_lt] at hzL this
      exact Fin.lt_def.2 (by omega)
    refine ⟨insert z (A0.erase j), hlc z j hzj A0 hA0 hj.1 hzA0, ?_, ?_⟩
    · ext x
      have hx := congrArg (x ∈ ·) htr
      simp only [mem_inter, mem_union, eq_iff_iff] at hx
      simp only [mem_inter, mem_insert, mem_erase, mem_union]
      by_cases hxz : x = z
      · subst hxz; simp [hzL]
      · by_cases hxj : x = j
        · subst hxj
          have : x ∉ Z := fun h => hj.2 (hZ (mem_insert_of_mem h))
          simp [hj.2, hxz, this]
        · simp only [hxz, hxj, false_or, ne_eq, not_false_eq_true, true_and]
          tauto
    · rw [card_insert_of_notMem (by simp [hzA0]), card_erase_of_mem hj.1, hcA0]
      have : 0 < #A0 := card_pos.2 ⟨j, hj.1⟩
      omega

/-- In a left-compressed `k`-uniform family invariant on `pre n L`, membership is up-closed in
the trace: a `k`-set containing the trace of a member on `pre n L` is a member. -/
lemma mem_of_trace_subset {k L : ℕ} {𝒜 : Finset (Finset (Fin n))} (hu : Uniform k 𝒜)
    (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L) {B B' : Finset (Fin n)} (hB : B ∈ 𝒜)
    (hB' : #B' = k) (hsub : B ∩ pre n L ⊆ B') : B' ∈ 𝒜 := by
  classical
  set Z := (B' ∩ pre n L) \ B with hZdef
  have hZeq : (B ∩ pre n L) ∪ Z = B' ∩ pre n L := by
    ext x
    simp only [Z, mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (h | h)
      · exact ⟨hsub (mem_inter.2 h), h.2⟩
      · exact h.1
    · intro h
      by_cases hx : x ∈ B
      · exact Or.inl ⟨hx, h.2⟩
      · exact Or.inr ⟨h, hx⟩
  have hdisj : Disjoint (B ∩ pre n L) Z :=
    disjoint_left.2 fun x hx hxZ => (mem_sdiff.1 hxZ).2 (mem_inter.1 hx).1
  have h1 := card_union_of_disjoint hdisj
  rw [hZeq] at h1
  have h2 := card_sdiff_add_card_inter B (pre n L)
  have h3 : #(B' ∩ pre n L) ≤ #B' := card_le_card inter_subset_left
  have hBk := hu B hB
  obtain ⟨A', hA', htr, hc⟩ := exists_push hlc hB (Z := Z) (sdiff_subset.trans inter_subset_right)
    (disjoint_left.2 fun x hxZ hxB => (mem_sdiff.1 hxZ).2 hxB) (by omega)
  rw [hZeq] at htr
  exact (hinv A' B' (hc.trans hBk) hB' htr).1 hA'

/-- A set splits into its part below `L` and its part at or above `L`. -/
lemma card_inter_pre_add_suf (A : Finset (Fin n)) (L : ℕ) :
    #(A ∩ pre n L) + #(A ∩ ({x | L ≤ (x : ℕ)} : Finset (Fin n))) = #A := by
  have e1 : A ∩ pre n L = A.filter (fun x : Fin n => (x : ℕ) < L) := by ext; simp [pre]
  have e2 : A ∩ ({x | L ≤ (x : ℕ)} : Finset (Fin n)) =
      A.filter (fun x : Fin n => ¬ (x : ℕ) < L) := by ext; simp
  rw [e1, e2]
  exact card_filter_add_card_filter_not _

/-- Inside `s`, a set and its complement split `s`. -/
lemma card_compl_inter_add (C s : Finset (Fin n)) : #(Cᶜ ∩ s) + #(C ∩ s) = #s := by
  rw [show Cᶜ ∩ s = s \ C by ext; simp [and_comm], inter_comm]
  exact card_sdiff_add_card_inter s C

lemma card_pre {L : ℕ} (hL : L ≤ n) : #(pre n L) = L := by
  rw [pre, Fin.card_filter_val_lt]; omega

lemma filter_eq_inter_pre (A : Finset (Fin n)) (L : ℕ) :
    A.filter (fun i : Fin n => (i : ℕ) < L) = A ∩ pre n L := by
  ext; simp [pre]

/-! ### Section 3: Lemma 6 of AK (pushing–pulling) as a descent

Trace form of AK pp. 129–132. Write `P = pre n L`, `P' = pre n (L - 1)`, `p = L - 1`. A *defect*
is `X ⊆ P'` such that `insert p X` is the trace on `P` of a member but `X` is not
(`defects`). Invariance on `P'` fails exactly when a defect `X` with `k - #X ≤ n - L` exists
(a `k`-set with trace `X` that is not a member). Two defects `X`, `V` share `t` points unless
`#X + #V + 2 = L + t` (AK (P), Lemma 5; `defect_pair`). For `a = #X`, `b = L + t - 2 - a`:
(a) `a ≠ b`: adding the `k`-sets with a defect trace of size `a` and removing the members over
defects of size `b` keeps the family `t`-intersecting, so optimality gives (3.7)–(3.8)
`#D_a C(N, k-a) ≤ #D_b C(N, k-b-1)` (`N = n - L`), and symmetrically; these contradict
`n ≥ 2k - t + 2` (3.11) (`noncentral_le`, `arith_noncentral`).
(b) `a = b` (`L = t + 2s`): some `x < p` is missed by `≥ s/(L-1)` of the defects of size `a`
(`exists_many_avoid`); adding only those gives (3.15)–(3.17), contradicting `hr` since `s > r`
(`central_le`, `arith_central`, `central_hr`). Optimality replaces AK's minimal generating sets.
-/

/-- Extending `S` to an `m`-set: either the new points avoid `Z` or they include all of `Zᶜ`. -/
lemma exists_extend_avoid {α : Type*} [Fintype α] [DecidableEq α] (S Z : Finset α) {m : ℕ}
    (hS : #S ≤ m) (hm : m ≤ Fintype.card α) :
    ∃ S', S ⊆ S' ∧ #S' = m ∧ (S' ⊆ S ∪ Zᶜ ∨ Zᶜ ⊆ S') := by
  by_cases h : m ≤ #(S ∪ Zᶜ)
  · obtain ⟨S', h1, h2, h3⟩ := exists_subsuperset_card_eq subset_union_left hS h
    exact ⟨S', h1, h3, Or.inl h2⟩
  · obtain ⟨S', h1, h2, h3⟩ := exists_subsuperset_card_eq (n := m) (subset_univ (S ∪ Zᶜ))
      (by omega) (by simpa using hm)
    exact ⟨S', subset_union_left.trans h1, h3, Or.inr (subset_union_right.trans h1)⟩

/-- AK Lemma 1, trace form: in a left-compressed `k`-uniform `t`-intersecting family invariant
on `pre n L`, with `2k < n + t`, the traces on `pre n L` of two members share `t` points
(extend the traces to members meeting in fewer points otherwise). -/
lemma trace_tinter {k t L : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hu : Uniform k 𝒜) (hti : TInter t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L)
    {B C : Finset (Fin n)} (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) : t ≤ #(B ∩ C ∩ pre n L) := by
  by_contra hlt
  push_neg at hlt
  set U := B ∩ pre n L with hU
  set V := C ∩ pre n L with hV
  have hUk : #U ≤ k := (card_le_card inter_subset_left).trans (hu B hB).le
  have hVk : #V ≤ k := (card_le_card inter_subset_left).trans (hu C hC).le
  have hkn : k ≤ Fintype.card (Fin n) := (hu B hB) ▸ card_le_univ B
  have hkn' : k ≤ n := by simpa using hkn
  obtain ⟨B', hUB', hB'k, hB'⟩ := exists_extend_avoid U V hUk hkn
  obtain ⟨C', hVC', hC'k, hC'⟩ := exists_extend_avoid V B' hVk hkn
  have key := hti B' (mem_of_trace_subset hu hlc hinv hB hB'k hUB') C'
    (mem_of_trace_subset hu hlc hinv hC hC'k hVC')
  have hI : U ∩ V = B ∩ C ∩ pre n L := by ext; simp only [U, V, mem_inter]; tauto
  have hVn : #Vᶜ = n - #V := by rw [card_compl, Fintype.card_fin]
  have hVle : #V ≤ n := by simpa using card_le_univ V
  rcases hC' with hC' | hC'
  · have h1 : B' ∩ C' ⊆ B' ∩ V := by
      intro x hx
      rw [mem_inter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rcases mem_union.1 (hC' hx.2) with h | h
      · exact h
      · exact absurd hx.1 (mem_compl.1 h)
    rcases hB' with hB' | hB'
    · have h2 : B' ∩ V ⊆ U ∩ V := by
        intro x hx
        rw [mem_inter] at hx ⊢
        refine ⟨?_, hx.2⟩
        rcases mem_union.1 (hB' hx.1) with h | h
        · exact h
        · exact absurd hx.2 (mem_compl.1 h)
      have := card_le_card (h1.trans h2)
      rw [hI] at this
      omega
    · have h3 := card_compl_inter_add V B'
      rw [inter_eq_left.2 hB', hVn, hB'k] at h3
      have := card_le_card h1
      rw [inter_comm B' V] at this
      omega
  · have huniv : B' ∪ C' = univ := by
      ext x
      simp only [mem_union, mem_univ, iff_true]
      by_cases hx : x ∈ B'
      · exact Or.inl hx
      · exact Or.inr (hC' (mem_compl.2 hx))
    have := card_union_add_card_inter B' C'
    rw [huniv, card_univ, Fintype.card_fin, hB'k, hC'k] at this
    omega

lemma pre_eq_insert {L : ℕ} {p : Fin n} (hpL : (p : ℕ) + 1 = L) :
    pre n L = insert p (pre n (L - 1)) := by
  ext y
  simp only [pre, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

lemma notMem_pre_pred {L : ℕ} {p : Fin n} (hpL : (p : ℕ) + 1 = L) : p ∉ pre n (L - 1) := by
  simp only [pre, mem_filter, mem_univ, true_and]
  omega

lemma inter_pre_of_mem {L : ℕ} {p : Fin n} (hpL : (p : ℕ) + 1 = L) {A : Finset (Fin n)}
    (hpA : p ∈ A) : A ∩ pre n L = insert p (A ∩ pre n (L - 1)) := by
  rw [pre_eq_insert hpL, inter_insert_of_mem hpA]

lemma inter_pre_of_notMem {L : ℕ} {p : Fin n} (hpL : (p : ℕ) + 1 = L) {A : Finset (Fin n)}
    (hpA : p ∉ A) : A ∩ pre n L = A ∩ pre n (L - 1) := by
  rw [pre_eq_insert hpL, inter_insert_of_notMem hpA]

/-- AK Lemma 5, trace form: if a member `B` contains `p = L - 1` and a point `x < p` is missed
by `B` and by a member `C`, then (shifting `p → x` in `B`) the traces of `B` and `C` on
`pre n (L - 1)` share `t` points. -/
lemma trace_tinter_shift {k t L : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hu : Uniform k 𝒜) (hti : TInter t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L)
    {B C : Finset (Fin n)} (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) {p x : Fin n} (hpL : (p : ℕ) + 1 = L)
    (hxp : x < p) (hpB : p ∈ B) (hxB : x ∉ B) (hxC : x ∉ C) :
    t ≤ #(B ∩ C ∩ pre n (L - 1)) := by
  have h := trace_tinter hn hu hti hlc hinv (hlc x p hxp B hB hpB hxB) hC
  refine h.trans (card_le_card ?_)
  intro y hy
  simp only [mem_inter, mem_insert, mem_erase, pre, mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨⟨h1 | ⟨h1, h2⟩, h3⟩, h4⟩ := hy
  · subst h1; exact absurd h3 hxC
  · refine ⟨⟨h2, h3⟩, ?_⟩
    have : (y : ℕ) ≠ p := fun e => h1 (Fin.ext e)
    omega

/-- Two members containing `p = L - 1`: their traces on `pre n (L - 1)` share `t` points, or
they share exactly `t - 1` and cover `pre n (L - 1)`, so their sizes add up to `L + t - 2`
(AK (P), p. 129). -/
lemma trace_pair {k t L : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hu : Uniform k 𝒜) (hti : TInter t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L)
    {B C : Finset (Fin n)} (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) {p : Fin n} (hpL : (p : ℕ) + 1 = L)
    (hpB : p ∈ B) (hpC : p ∈ C) :
    t ≤ #(B ∩ C ∩ pre n (L - 1)) ∨ (#(B ∩ C ∩ pre n (L - 1)) + 1 = t ∧
      #(B ∩ pre n (L - 1)) + #(C ∩ pre n (L - 1)) + 2 = L + t) := by
  by_cases hx : ∃ x, x < p ∧ x ∉ B ∧ x ∉ C
  · obtain ⟨x, hxp, hxB, hxC⟩ := hx
    exact Or.inl (trace_tinter_shift hn hu hti hlc hinv hB hC hpL hxp hpB hxB hxC)
  · push_neg at hx
    have h1 := trace_tinter hn hu hti hlc hinv hB hC
    rw [inter_pre_of_mem hpL (mem_inter.2 ⟨hpB, hpC⟩),
      card_insert_of_notMem (fun h => notMem_pre_pred hpL (mem_inter.1 h).2)] at h1
    have hcov : (B ∩ pre n (L - 1)) ∪ (C ∩ pre n (L - 1)) = pre n (L - 1) := by
      ext y
      simp only [mem_union, mem_inter, pre, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.2
      · intro hy
        by_cases hyB : y ∈ B
        · exact Or.inl ⟨hyB, hy⟩
        · exact Or.inr ⟨hx y (Fin.lt_def.2 (by omega)) hyB, hy⟩
    have h2 := card_union_add_card_inter (B ∩ pre n (L - 1)) (C ∩ pre n (L - 1))
    rw [hcov, card_pre (by omega),
      show B ∩ pre n (L - 1) ∩ (C ∩ pre n (L - 1)) = B ∩ C ∩ pre n (L - 1) by
        ext; simp only [mem_inter]; tauto] at h2
    omega

/-- Defect traces for the descent from `pre n L` to `pre n (L - 1)` (`p = L - 1`): the sets
`X ⊆ pre n (L - 1)` such that `insert p X` is the trace on `pre n L` of a member but `X` is
not (AK's layers `R'_i`, without minimality). -/
def defects (𝒜 : Finset (Finset (Fin n))) (L : ℕ) (p : Fin n) : Finset (Finset (Fin n)) :=
  (pre n (L - 1)).powerset.filter fun X =>
    (∃ B ∈ 𝒜, B ∩ pre n L = insert p X) ∧ ∀ A ∈ 𝒜, A ∩ pre n L ≠ X

/-- The `k`-sets whose trace on `pre n L` lies in `U`. -/
def withTrace (k L : ℕ) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun C => C ∩ pre n L ∈ U

/-- The members containing `p` whose trace on `pre n (L - 1)` lies in `S`. -/
def remFam (𝒜 : Finset (Finset (Fin n))) (L : ℕ) (p : Fin n) (S : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  𝒜.filter fun A => p ∈ A ∧ A ∩ pre n (L - 1) ∈ S

/-- Unpacking a defect: a member `B ∋ p` has trace `X` on `pre n (L - 1)`, no member has
trace `X` on `pre n L`. -/
lemma defect_witness {𝒜 : Finset (Finset (Fin n))} {L : ℕ} {p : Fin n}
    (hpL : (p : ℕ) + 1 = L) {X : Finset (Fin n)} (hX : X ∈ defects 𝒜 L p) :
    X ⊆ pre n (L - 1) ∧ (∀ A ∈ 𝒜, A ∩ pre n L ≠ X) ∧
      ∃ B ∈ 𝒜, p ∈ B ∧ B ∩ pre n (L - 1) = X := by
  simp only [defects, mem_filter, mem_powerset] at hX
  obtain ⟨hXP, ⟨B, hB, hBX⟩, hnot⟩ := hX
  have hpB : p ∈ B := (mem_inter.1 (hBX ▸ mem_insert_self p X)).1
  refine ⟨hXP, hnot, B, hB, hpB, ?_⟩
  rw [inter_pre_of_mem hpL hpB] at hBX
  have hp' : p ∉ B ∩ pre n (L - 1) := fun h => notMem_pre_pred hpL (mem_inter.1 h).2
  have hpX : p ∉ X := fun h => notMem_pre_pred hpL (hXP h)
  have := congrArg (·.erase p) hBX
  simpa only [erase_insert hp', erase_insert hpX] using this

/-- Two defects share `t` points unless their sizes add up to `L + t - 2` (AK (3.5)). -/
lemma defect_pair {k t L : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hu : Uniform k 𝒜) (hti : TInter t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L)
    {p : Fin n} (hpL : (p : ℕ) + 1 = L) {X V : Finset (Fin n)} (hX : X ∈ defects 𝒜 L p)
    (hV : V ∈ defects 𝒜 L p) : t ≤ #(X ∩ V) ∨ #X + #V + 2 = L + t := by
  obtain ⟨-, -, B, hB, hpB, hBX⟩ := defect_witness hpL hX
  obtain ⟨-, -, C, hC, hpC, hCV⟩ := defect_witness hpL hV
  have e : B ∩ C ∩ pre n (L - 1) = X ∩ V := by
    rw [← hBX, ← hCV]; ext; simp only [mem_inter]; tauto
  rcases trace_pair hn hu hti hlc hinv hB hC hpL hpB hpC with h | ⟨-, h⟩
  · exact Or.inl (e ▸ h)
  · exact Or.inr (hBX ▸ hCV ▸ h)

/-- Replacing part of an optimal family: if `(𝒜 \ ℛ) ∪ 𝒩` is still `k`-uniform and
`t`-intersecting and `𝒩` is disjoint from `𝒜`, then `#𝒩 ≤ #ℛ`. -/
lemma card_le_of_replace {k t : ℕ} {𝒜 ℛ 𝒩 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜)
    (hN : ∀ C ∈ 𝒩, #C = k) (hdisj : Disjoint 𝒜 𝒩) (hti : TInter t ((𝒜 \ ℛ) ∪ 𝒩)) :
    #𝒩 ≤ #ℛ := by
  have hu : Uniform k ((𝒜 \ ℛ) ∪ 𝒩) := by
    intro C hC
    rcases mem_union.1 hC with h | h
    · exact hopt.1 C (mem_sdiff.1 h).1
    · exact hN C h
  have h1 := hopt.2.2 _ hu hti
  rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset hdisj)] at h1
  have h2 := card_sdiff_add_card_inter 𝒜 ℛ
  have h3 := card_le_card (inter_subset_right (s₁ := 𝒜) (s₂ := ℛ))
  omega

/-- AK (3.4)–(3.5) for the replaced family: `(𝒜 \ remFam S) ∪ withTrace U` is `t`-intersecting
when the added defect traces `U` pairwise share `t` points and every defect meeting some
`X ∈ U` in fewer than `t` points is in `S` (its members are removed). -/
lemma tinter_replace {k t L : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hu : Uniform k 𝒜) (hti : TInter t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L)
    {p : Fin n} (hpL : (p : ℕ) + 1 = L) {U S : Finset (Finset (Fin n))}
    (hUD : U ⊆ defects 𝒜 L p) (hUU : ∀ X ∈ U, ∀ X' ∈ U, t ≤ #(X ∩ X'))
    (hUS : ∀ X ∈ U, ∀ V ∈ defects 𝒜 L p, #(X ∩ V) < t → V ∈ S) :
    TInter t ((𝒜 \ remFam 𝒜 L p S) ∪ withTrace k L U) := by
  have hno : ∀ C ∈ withTrace k L U, ∀ A ∈ 𝒜 \ remFam 𝒜 L p S, t ≤ #(C ∩ A) := by
    intro C hC A hA
    have hXU : C ∩ pre n L ∈ U := (mem_filter.1 hC).2
    obtain ⟨-, -, B, hB, hpB, hBX⟩ := defect_witness hpL (hUD hXU)
    simp only [remFam, mem_sdiff, mem_filter, not_and] at hA
    obtain ⟨hA, hAS⟩ := hA
    by_cases hpA : p ∈ A
    · rcases trace_pair hn hu hti hlc hinv hB hA hpL hpB hpA with h | ⟨h1, -⟩
      · refine h.trans (card_le_card ?_)
        intro y hy
        have hy' : y ∈ B ∩ pre n (L - 1) := mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hy).1).1,
          (mem_inter.1 hy).2⟩
        rw [hBX] at hy'
        exact mem_inter.2 ⟨(mem_inter.1 hy').1, (mem_inter.1 (mem_inter.1 hy).1).2⟩
      · exfalso
        set V := A ∩ pre n (L - 1) with hVdef
        have hXV : B ∩ A ∩ pre n (L - 1) = C ∩ pre n L ∩ V := by
          rw [← hBX]; ext; simp only [V, mem_inter]; tauto
        have hVD : V ∈ defects 𝒜 L p := by
          simp only [defects, mem_filter, mem_powerset]
          refine ⟨inter_subset_right, ⟨A, hA, inter_pre_of_mem hpL hpA⟩, fun A' hA' hA'V => ?_⟩
          have h3 := trace_tinter hn hu hti hlc hinv hA' hB
          have h4 : A' ∩ B ∩ pre n L ⊆ B ∩ A ∩ pre n (L - 1) := by
            intro y hy
            have hy1 : y ∈ A' ∩ pre n L := mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hy).1).1,
              (mem_inter.1 hy).2⟩
            rw [hA'V] at hy1
            exact mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hy).1).2,
              (mem_inter.1 hy1).1⟩, (mem_inter.1 hy1).2⟩
          have := card_le_card h4
          omega
        exact hAS hA hpA (hUS _ hXU V hVD (by rw [← hXV]; omega))
    · have h := trace_tinter hn hu hti hlc hinv hB hA
      refine h.trans (card_le_card ?_)
      intro y hy
      have hy1 : y ∈ B ∩ pre n L := mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hy).1).1,
        (mem_inter.1 hy).2⟩
      have hyA := (mem_inter.1 (mem_inter.1 hy).1).2
      rw [inter_pre_of_mem hpL hpB, hBX] at hy1
      rcases mem_insert.1 hy1 with h | h
      · exact absurd (h ▸ hyA) hpA
      · exact mem_inter.2 ⟨(mem_inter.1 h).1, hyA⟩
  intro C hC D hD
  rcases mem_union.1 hC with hC | hC <;> rcases mem_union.1 hD with hD | hD
  · exact hti C (mem_sdiff.1 hC).1 D (mem_sdiff.1 hD).1
  · rw [inter_comm]; exact hno D hD C hC
  · exact hno C hC D hD
  · refine (hUU _ (mem_filter.1 hC).2 _ (mem_filter.1 hD).2).trans (card_le_card ?_)
    intro y hy
    simp only [mem_inter] at hy ⊢
    exact ⟨hy.1.1, hy.2.1⟩

/-- The `k`-sets with a prescribed trace `Y ⊆ pre n L` number `C(n - L, k - #Y)`. -/
lemma card_trace_eq {k L : ℕ} (hL : L ≤ n) {Y : Finset (Fin n)} (hY : Y ⊆ pre n L)
    (hYk : #Y ≤ k) :
    #((powersetCard k (univ : Finset (Fin n))).filter fun C => C ∩ pre n L = Y) =
      (n - L).choose (k - #Y) := by
  have hc : #((pre n L)ᶜ) = n - L := by rw [card_compl, Fintype.card_fin, card_pre hL]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun C => C \ pre n L) (fun Z => Y ∪ Z) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hC ⊢
    refine ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, ?_⟩
    have := card_sdiff_add_card_inter C (pre n L)
    rw [hC.2] at this
    omega
  · intro Z hZ
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hZ ⊢
    have hdisj : Disjoint Y Z := disjoint_left.2 fun x hx hxZ => mem_compl.1 (hZ.1 hxZ) (hY hx)
    refine ⟨by rw [card_union_of_disjoint hdisj, hZ.2]; omega, ?_⟩
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h' (mem_compl.1 (hZ.1 h))
    · intro h; exact ⟨Or.inl h, hY h⟩
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hC
    rw [← hC.2]
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · intro Z hZ
    simp only [mem_coe, mem_powersetCard] at hZ
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (hY h) h'
      · exact h
    · intro h; exact ⟨Or.inr h, mem_compl.1 (hZ.1 h)⟩

/-- Upper bound version of `card_trace_eq` without the size condition. -/
lemma card_trace_le {k L : ℕ} (hL : L ≤ n) {Y : Finset (Fin n)} (hY : Y ⊆ pre n L) :
    #((powersetCard k (univ : Finset (Fin n))).filter fun C => C ∩ pre n L = Y) ≤
      (n - L).choose (k - #Y) := by
  by_cases hYk : #Y ≤ k
  · exact (card_trace_eq hL hY hYk).le
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    · ext C
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, notMem_empty, iff_false,
        not_and]
      intro hC hCY
      have := card_le_card (inter_subset_left (s₁ := C) (s₂ := pre n L))
      rw [hCY] at this
      omega

/-- Count of `withTrace` for traces of a fixed size `a ≤ k`. -/
lemma card_withTrace {k L a : ℕ} (hL : L ≤ n) {U : Finset (Finset (Fin n))}
    (hU : ∀ X ∈ U, X ⊆ pre n L ∧ #X = a) (hak : a ≤ k) :
    #(withTrace k L U) = #U * (n - L).choose (k - a) := by
  have hfib := card_eq_sum_card_fiberwise (f := fun C => C ∩ pre n L) (s := withTrace k L U)
    (t := U) (fun C hC => (mem_filter.1 hC).2)
  rw [hfib]
  rw [sum_const_nat (m := (n - L).choose (k - a))]
  intro X hX
  rw [← (hU X hX).2, ← card_trace_eq hL (hU X hX).1 ((hU X hX).2 ▸ hak), withTrace,
    filter_filter]
  congr 1
  apply filter_congr
  intro C _
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hX, h⟩

/-- Count of `remFam` for defect traces of a fixed size `a`. -/
lemma card_remFam_le {k L a : ℕ} (hL : L ≤ n) {𝒜 : Finset (Finset (Fin n))} (hu : Uniform k 𝒜)
    {p : Fin n} (hpL : (p : ℕ) + 1 = L) {S : Finset (Finset (Fin n))}
    (hS : ∀ V ∈ S, V ⊆ pre n (L - 1) ∧ #V = a) :
    #(remFam 𝒜 L p S) ≤ #S * (n - L).choose (k - (a + 1)) := by
  rw [mul_comm]
  refine card_le_mul_card_image_of_maps_to (f := fun A => A ∩ pre n (L - 1))
    (fun A hA => (mem_filter.1 hA).2.2) _ ?_
  intro V hV
  have hVP : insert p V ⊆ pre n L := by
    rw [pre_eq_insert hpL]; exact insert_subset_insert _ (hS V hV).1
  have hcard : #(insert p V) = a + 1 := by
    rw [card_insert_of_notMem (fun h => notMem_pre_pred hpL ((hS V hV).1 h)), (hS V hV).2]
  rw [← hcard]
  refine le_trans (card_le_card ?_) (card_trace_le hL hVP)
  intro A hA
  simp only [remFam, mem_filter] at hA
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨hu A hA.1.1, by rw [inter_pre_of_mem hpL hA.1.2.1, hA.2]⟩

/-- New `k`-sets with a defect trace are not members. -/
lemma disjoint_withTrace {k L : ℕ} {𝒜 : Finset (Finset (Fin n))} {p : Fin n}
    (hpL : (p : ℕ) + 1 = L) {U : Finset (Finset (Fin n))} (hUD : U ⊆ defects 𝒜 L p) :
    Disjoint 𝒜 (withTrace k L U) := by
  refine disjoint_left.2 fun C hC hC' => ?_
  exact (defect_witness hpL (hUD (mem_filter.1 hC').2)).2.1 C hC rfl

lemma uniform_withTrace {k L : ℕ} {U : Finset (Finset (Fin n))} :
    ∀ C ∈ withTrace k L U, #C = k := fun C hC =>
  (mem_powersetCard.1 (mem_filter.1 hC).1).2

lemma defects_size {𝒜 : Finset (Finset (Fin n))} {L a : ℕ} {p : Fin n} (hpL : (p : ℕ) + 1 = L) :
    ∀ X ∈ (defects 𝒜 L p).filter (#· = a), X ⊆ pre n L ∧ #X = a := by
  intro X hX
  rw [mem_filter] at hX
  refine ⟨(defect_witness hpL hX.1).1.trans ?_, hX.2⟩
  rw [pre_eq_insert hpL]; exact subset_insert _ _

/-- AK case (a), (3.7)–(3.8): for `a + b + 2 = L + t`, `a ≠ b`, adding the `k`-sets whose
trace is a defect of size `a` and removing the members over defects of size `b` keeps the
family `t`-intersecting, so optimality bounds the gain by the loss. -/
lemma noncentral_le {k t L a b : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L) (hLn : L ≤ n)
    {p : Fin n} (hpL : (p : ℕ) + 1 = L) (hab : a + b + 2 = L + t) (hne : a ≠ b) (hak : a ≤ k) :
    #((defects 𝒜 L p).filter (#· = a)) * (n - L).choose (k - a) ≤
      #((defects 𝒜 L p).filter (#· = b)) * (n - L).choose (k - (b + 1)) := by
  have hUD : (defects 𝒜 L p).filter (#· = a) ⊆ defects 𝒜 L p := filter_subset _ _
  have h := card_le_of_replace hopt uniform_withTrace (disjoint_withTrace (k := k) hpL hUD)
    (tinter_replace hn hopt.1 hopt.2.1 hlc hinv hpL (S := (defects 𝒜 L p).filter (#· = b)) hUD
      ?_ ?_)
  · rw [card_withTrace hLn (defects_size hpL) hak] at h
    refine h.trans (card_remFam_le hLn hopt.1 hpL fun V hV => ?_)
    rw [mem_filter] at hV
    exact ⟨(defect_witness hpL hV.1).1, hV.2⟩
  · intro X hX X' hX'
    rw [mem_filter] at hX hX'
    rcases defect_pair hn hopt.1 hopt.2.1 hlc hinv hpL hX.1 hX'.1 with h | h
    · exact h
    · omega
  · intro X hX V hV hlt
    rw [mem_filter] at hX ⊢
    rcases defect_pair hn hopt.1 hopt.2.1 hlc hinv hpL hX.1 hV with h | h
    · omega
    · exact ⟨hV, by omega⟩

/-- AK case (b), (3.15)–(3.16): for `2a + 2 = L + t` and a point `x < p`, adding the `k`-sets
whose trace is a defect `X` of size `a` with `x ∉ X` (`T`) and removing the members over the
other defects of size `a` keeps the family `t`-intersecting (Lemma 5 with the shift `p → x`). -/
lemma central_le {k t L a : ℕ} (hn : 2 * k < n + t) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L) (hLn : L ≤ n)
    {p : Fin n} (hpL : (p : ℕ) + 1 = L) (hab : 2 * a + 2 = L + t) (hak : a ≤ k) {x : Fin n}
    (hxp : x < p) :
    #(((defects 𝒜 L p).filter (#· = a)).filter (x ∉ ·)) * (n - L).choose (k - a) ≤
      (#((defects 𝒜 L p).filter (#· = a)) -
        #(((defects 𝒜 L p).filter (#· = a)).filter (x ∉ ·))) * (n - L).choose (k - (a + 1)) := by
  set Da := (defects 𝒜 L p).filter (#· = a) with hDa
  set T := Da.filter (x ∉ ·) with hT
  have hTD : T ⊆ defects 𝒜 L p := (filter_subset _ _).trans (filter_subset _ _)
  have hTT : ∀ X ∈ T, ∀ X' ∈ T, t ≤ #(X ∩ X') := by
    intro X hX X' hX'
    rw [mem_filter] at hX hX'
    obtain ⟨-, -, B, hB, hpB, hBX⟩ := defect_witness hpL (mem_filter.1 hX.1).1
    obtain ⟨-, -, C, hC, hpC, hCX⟩ := defect_witness hpL (mem_filter.1 hX'.1).1
    have hxP : x ∈ pre n (L - 1) := by
      simp only [pre, mem_filter, mem_univ, true_and]; have := Fin.lt_def.1 hxp; omega
    have hxB : x ∉ B := fun h => hX.2 (hBX ▸ mem_inter.2 ⟨h, hxP⟩)
    have hxC : x ∉ C := fun h => hX'.2 (hCX ▸ mem_inter.2 ⟨h, hxP⟩)
    have h := trace_tinter_shift hn hopt.1 hopt.2.1 hlc hinv hB hC hpL hxp hpB hxB hxC
    rwa [show B ∩ C ∩ pre n (L - 1) = X ∩ X' by rw [← hBX, ← hCX]; ext; simp only [mem_inter]; tauto] at h
  have h := card_le_of_replace hopt uniform_withTrace (disjoint_withTrace (k := k) hpL hTD)
    (tinter_replace hn hopt.1 hopt.2.1 hlc hinv hpL (S := Da \ T) hTD hTT ?_)
  · rw [card_withTrace hLn (fun X hX => defects_size hpL X (mem_filter.1 hX).1) hak] at h
    refine h.trans ((card_remFam_le (a := a) hLn hopt.1 hpL fun V hV => ?_).trans ?_)
    · have := defects_size (𝒜 := 𝒜) (a := a) hpL V (mem_sdiff.1 hV).1
      exact ⟨(defect_witness hpL (mem_filter.1 (mem_sdiff.1 hV).1).1).1, this.2⟩
    · rw [card_sdiff_of_subset (filter_subset _ _)]
  · intro X hX V hV hlt
    rw [mem_sdiff]
    have hXa := mem_filter.1 (mem_filter.1 hX).1
    rcases defect_pair hn hopt.1 hopt.2.1 hlc hinv hpL hXa.1 hV with h | h
    · omega
    · have hVa : V ∈ Da := mem_filter.2 ⟨hV, by omega⟩
      refine ⟨hVa, fun hVT => ?_⟩
      have := hTT X hX V hVT
      omega

/-- Averaging: for a family `D` of `a`-subsets of `Q`, some point of `Q` is missed by at least
the share `(#Q - a) / #Q` of the members of `D` (double counting point–set non-incidences). -/
lemma exists_many_avoid {α : Type*} [DecidableEq α] {Q : Finset α} (hQ : Q.Nonempty)
    {D : Finset (Finset α)} {a : ℕ} (hD : ∀ X ∈ D, X ⊆ Q ∧ #X = a) :
    ∃ x ∈ Q, #D * (#Q - a) ≤ #Q * #(D.filter (x ∉ ·)) := by
  have hsum : ∑ x ∈ Q, #(D.filter (x ∉ ·)) = #D * (#Q - a) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := D)
      (fun x X => x ∉ X)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, sum_const_nat]
    intro X hX
    rw [← sdiff_eq_filter, card_sdiff_of_subset (hD X hX).1, (hD X hX).2]
  obtain ⟨x, hx, h⟩ := exists_le_of_sum_le hQ (f := fun _ => #D * (#Q - a))
    (g := fun x => #Q * #(D.filter (x ∉ ·))) (by rw [sum_const, ← mul_sum, hsum, smul_eq_mul])
  exact ⟨x, hx, h⟩

/-- Arithmetic of AK (3.11): with `α' + β' + 2 ≤ N` the two replacement inequalities
`x C(N, α'+1) ≤ y C(N, β')`, `y C(N, β'+1) ≤ x C(N, α')` force `x = 0`. -/
lemma arith_noncentral {N α' β' x y : ℕ} (hx : 0 < x) (hN : α' + β' + 2 ≤ N)
    (h1 : x * N.choose (α' + 1) ≤ y * N.choose β')
    (h2 : y * N.choose (β' + 1) ≤ x * N.choose α') : False := by
  have e1 := Nat.choose_succ_right_eq N α'
  have e2 := Nat.choose_succ_right_eq N β'
  have hP : 0 < x * N.choose α' := Nat.mul_pos hx (Nat.choose_pos (by omega))
  obtain ⟨u, hu⟩ : ∃ u, N - α' = β' + 2 + u := ⟨N - α' - β' - 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, N - β' = α' + 2 + v := ⟨N - β' - α' - 2, by omega⟩
  rw [hu] at e1
  rw [hv] at e2
  -- P (β'+2) ≤ Q (α'+1), Q (α'+2) ≤ P (β'+1)
  set P := x * N.choose α'
  set Q := y * N.choose β'
  have k1 : P * (β' + 2) ≤ Q * (α' + 1) := by
    have h := Nat.mul_le_mul_right (α' + 1) h1
    have e : x * N.choose (α' + 1) * (α' + 1) = P * (β' + 2 + u) := by
      rw [mul_assoc, e1]; simp only [P]; ring
    rw [e] at h
    nlinarith [Nat.zero_le (P * u)]
  have k2 : Q * (α' + 2) ≤ P * (β' + 1) := by
    have h := Nat.mul_le_mul_right (β' + 1) h2
    have e : y * N.choose (β' + 1) * (β' + 1) = Q * (α' + 2 + v) := by
      rw [mul_assoc, e2]; simp only [Q]; ring
    rw [e] at h
    nlinarith [Nat.zero_le (Q * v)]
  nlinarith

/-- Arithmetic of AK (3.17): `τ C(N, α'+1) ≤ (d - τ) C(N, α')`, `s d ≤ u τ` and
`(α' + 1) u < s (N + 1)` are incompatible for `d > 0`, `α' ≤ N`. -/
lemma arith_central {N α' s u τ d : ℕ} (hd : 0 < d) (hτ : τ ≤ d) (hα : α' ≤ N)
    (h1 : τ * N.choose (α' + 1) ≤ (d - τ) * N.choose α') (h2 : s * d ≤ u * τ)
    (h3 : (α' + 1) * u < s * (N + 1)) : False := by
  have hC := Nat.choose_pos hα
  have e1 := Nat.add_one_mul_choose_eq N α'
  have e2 := Nat.choose_succ_succ' N α'
  obtain ⟨e, rfl⟩ : ∃ e, d = τ + e := ⟨d - τ, by omega⟩
  rw [show τ + e - τ = e by omega] at h1
  have k1 : τ * (N + 1).choose (α' + 1) ≤ (τ + e) * N.choose α' := by rw [e2]; nlinarith
  have k2 : τ * (N + 1) * N.choose α' ≤ (τ + e) * (α' + 1) * N.choose α' := by
    have := Nat.mul_le_mul_right (α' + 1) k1
    nlinarith
  have k3 : τ * (N + 1) ≤ (τ + e) * (α' + 1) := Nat.le_of_mul_le_mul_right k2 hC
  have k4 : s * (τ + e) * (N + 1) ≤ u * τ * (N + 1) := Nat.mul_le_mul_right _ h2
  have k5 : u * (τ * (N + 1)) ≤ u * ((τ + e) * (α' + 1)) := Nat.mul_le_mul_left _ k3
  have k6 : (α' + 1) * u * (τ + e) < s * (N + 1) * (τ + e) := Nat.mul_lt_mul_of_pos_right h3 hd
  nlinarith

/-- The inequality behind AK (3.17)–(3.18): `(t + 2s - 1)/s` decreases in `s`, so
`(k-t+1)(t+2r+1) < n(r+1)` and `s ≥ r + 1` give `(k - a)(L - 1) < s (n - L + 1)` for
`L = t + 2s`, `a = t + s - 1 < k`. -/
lemma central_hr {n k t r s : ℕ} (ht : 1 ≤ t) (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1))
    (hs : r + 1 ≤ s) (hLn : t + 2 * s ≤ n) (hk : t + s ≤ k) :
    (k - (t + s - 1)) * (t + 2 * s - 1) < s * (n - (t + 2 * s) + 1) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨α, rfl⟩ : ∃ α, k = t' + s + α + 1 := ⟨k - t' - s - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = t' + 1 + 2 * s + N := ⟨n - (t' + 1 + 2 * s), by omega⟩
  rw [show t' + s + α + 1 - (t' + 1) + 1 = α + 1 + s by omega] at hr
  rw [show t' + s + α + 1 - (t' + 1 + s - 1) = α + 1 by omega,
    show t' + 1 + 2 * s - 1 = t' + 2 * s by omega,
    show t' + 1 + 2 * s + N - (t' + 1 + 2 * s) + 1 = N + 1 by omega]
  have k1 : (t' + 2 * s) * (r + 1) ≤ (t' + 1 + 2 * r + 1) * s := by
    nlinarith [Nat.mul_le_mul_left t' hs]
  have k2 : (α + 1 + s) * (t' + 2 * s) * (r + 1) < (t' + 1 + 2 * s + N) * s * (r + 1) := by
    calc (α + 1 + s) * (t' + 2 * s) * (r + 1) = (α + 1 + s) * ((t' + 2 * s) * (r + 1)) := by
          ring
      _ ≤ (α + 1 + s) * ((t' + 1 + 2 * r + 1) * s) := Nat.mul_le_mul_left _ k1
      _ = (α + 1 + s) * (t' + 1 + 2 * r + 1) * s := by ring
      _ < (t' + 1 + 2 * s + N) * (r + 1) * s := Nat.mul_lt_mul_of_pos_right hr (by omega)
      _ = (t' + 1 + 2 * s + N) * s * (r + 1) := by ring
  have k3 := Nat.lt_of_mul_lt_mul_right k2
  nlinarith [k3]

/-- AK Lemma 6, core: no defect of size `a` with `k - a ≤ n - L` exists (cases (a) and (b)). -/
lemma no_defect {k t r L : ℕ} (ht : 1 ≤ t) (hn2 : 2 * k + 2 ≤ n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hinv : PrefixInv k 𝒜 L) (hL : t + 2 * r < L)
    (hLn : L ≤ n) {p : Fin n} (hpL : (p : ℕ) + 1 = L) {X : Finset (Fin n)}
    (hX : X ∈ defects 𝒜 L p) (hXk : k - #X ≤ n - L) : False := by
  have hn : 2 * k < n + t := by omega
  obtain ⟨hXP, -, B, hB, hpB, hBX⟩ := defect_witness hpL hX
  -- sizes of defects
  have hsize : ∀ V ∈ defects 𝒜 L p, #V + 1 ≤ k ∧ #V + 1 ≤ L := by
    intro V hV
    obtain ⟨hVP, -, C, hC, hpC, hCV⟩ := defect_witness hpL hV
    have h1 := card_le_card (inter_subset_left (s₁ := C) (s₂ := pre n L))
    rw [inter_pre_of_mem hpL hpC, hCV,
      card_insert_of_notMem (fun h => notMem_pre_pred hpL (hVP h)), hopt.1 C hC] at h1
    have h2 := card_le_card hVP
    rw [card_pre (by omega)] at h2
    omega
  set a := #X with ha
  have hak := (hsize X hX).1
  have haL := (hsize X hX).2
  set Da := (defects 𝒜 L p).filter (#· = a) with hDa
  have hd : 0 < #Da := card_pos.2 ⟨X, mem_filter.2 ⟨hX, rfl⟩⟩
  by_cases hab : 2 * a + 2 = L + t
  · -- case (b): `L = t + 2s`, `a = t + s - 1`
    set s := L - 1 - a with hs
    have hQ : (pre n (L - 1)).Nonempty := ⟨⟨0, by omega⟩, by simp [pre]; omega⟩
    obtain ⟨x, hx, hxT⟩ := exists_many_avoid hQ (D := Da) (a := a) fun V hV =>
      ⟨(defect_witness hpL (mem_filter.1 hV).1).1, (mem_filter.1 hV).2⟩
    have hxp : x < p := by
      simp only [pre, mem_filter, mem_univ, true_and] at hx; exact Fin.lt_def.2 (by omega)
    have h := central_le hn hopt hlc hinv hLn hpL hab (by omega) hxp
    rw [card_pre (by omega)] at hxT
    have h3 := central_hr ht hr (s := s) (by omega) (by omega) (by omega)
    rw [show t + s - 1 = a by omega, show t + 2 * s = L by omega] at h3
    rw [show k - a = (k - (a + 1)) + 1 by omega] at h h3
    exact arith_central hd (card_le_card (filter_subset _ _)) (by omega) h
      (show s * #Da ≤ (L - 1) * _ by rw [mul_comm]; exact hxT)
      h3
  · -- case (a)
    set b := L + t - 2 - a with hb
    have hab' : a + b + 2 = L + t := by omega
    have h1 := noncentral_le hn hopt hlc hinv hLn hpL hab' (by omega) (by omega)
    set Db := (defects 𝒜 L p).filter (#· = b) with hDb
    have hCa : 0 < (n - L).choose (k - a) := Nat.choose_pos hXk
    by_cases hDb0 : #Db = 0
    · rw [hDb0, zero_mul] at h1
      exact absurd h1 (not_le.2 (Nat.mul_pos hd hCa))
    obtain ⟨V, hV⟩ := card_pos.1 (Nat.pos_of_ne_zero hDb0)
    have hbk := (hsize V (mem_filter.1 hV).1).1
    rw [(mem_filter.1 hV).2] at hbk
    have h2 := noncentral_le hn hopt hlc hinv hLn hpL (a := b) (b := a) (by omega) (by omega)
      (by omega)
    rw [show k - a = (k - (a + 1)) + 1 by omega] at h1
    rw [show k - b = (k - (b + 1)) + 1 by omega] at h2
    exact arith_noncentral hd (by omega) h1 h2

/-- AK Lemma 6, one step: an optimal left-compressed family invariant on `pre L`, with
`L > t + 2r` and `(k - t + 1)(t + 2r + 1) < n (r + 1)`, is invariant on `pre (L - 1)`. -/
lemma prefix_descent {k t r L : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hL : t + 2 * r < L) (hinv : PrefixInv k 𝒜 L) :
    PrefixInv k 𝒜 (L - 1) := by
  by_cases hLn : n + 1 ≤ L
  · exact prefixInv_of_le 𝒜 (by omega)
  push_neg at hLn
  -- `n = 2k - t + 1` forces `r ≥ k - t + 1`, i.e. `L > n`
  have hn2 : 2 * k + 2 ≤ n + t := by
    by_contra h
    have hn' : n + t = 2 * k + 1 := by omega
    have hrc : k - t + 1 ≤ r := by
      by_contra hrc
      push_neg at hrc
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, k - (t' + 1) + 1 = c := ⟨_, rfl⟩
      rw [hc] at hr hrc
      have hnc : n = 2 * c + t' := by omega
      subst hnc
      have : t' * (r + 1) ≤ t' * c := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    omega
  set p : Fin n := ⟨L - 1, by omega⟩ with hp
  have hpL : (p : ℕ) + 1 = L := by simp only [p]; omega
  have key : ∀ B C : Finset (Fin n), #B = k → #C = k →
      B ∩ pre n (L - 1) = C ∩ pre n (L - 1) → B ∈ 𝒜 → C ∈ 𝒜 := by
    intro B C hB hC heq hBm
    by_cases hpC : p ∈ C
    · apply mem_of_trace_subset hopt.1 hlc hinv hBm hC
      intro y hy
      by_cases hpB : p ∈ B
      · rw [inter_pre_of_mem hpL hpB, heq] at hy
        rcases mem_insert.1 hy with h | h
        · exact h ▸ hpC
        · exact (mem_inter.1 h).1
      · rw [inter_pre_of_notMem hpL hpB, heq] at hy
        exact (mem_inter.1 hy).1
    · by_cases hpB : p ∈ B
      · by_contra hCm
        have hCX : C ∩ pre n L = B ∩ pre n (L - 1) := by
          rw [inter_pre_of_notMem hpL hpC, heq]
        refine no_defect ht hn2 hr hopt hlc hinv hL (by omega) hpL (X := B ∩ pre n (L - 1)) ?_ ?_
        · simp only [defects, mem_filter, mem_powerset]
          refine ⟨inter_subset_right, ⟨B, hBm, inter_pre_of_mem hpL hpB⟩, fun A hA hAX => ?_⟩
          exact hCm ((hinv A C (hopt.1 A hA) hC (by rw [hAX, hCX])).1 hA)
        · rw [← hCX]
          have h1 := card_inter_pre_add_suf C L
          have h2 := card_inter_pre_add_suf (univ : Finset (Fin n)) L
          rw [univ_inter, univ_inter, card_pre (by omega), card_univ, Fintype.card_fin] at h2
          have h3 := card_le_card (inter_subset_right (s₁ := C)
            (s₂ := ({x | L ≤ (x : ℕ)} : Finset (Fin n))))
          omega
      · exact (hinv B C hB hC (by
          rw [inter_pre_of_notMem hpL hpB, inter_pre_of_notMem hpL hpC, heq])).1 hBm
  intro B C hB hC heq
  exact ⟨key B C hB hC heq, key C B hC hB heq.symm⟩

/-- AK Lemma 6: an optimal left-compressed family is invariant on `pre (t + 2r)` when
`(k - t + 1)(t + 2r + 1) < n (r + 1)`. -/
lemma prefixInv_window {k t r : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) : PrefixInv k 𝒜 (t + 2 * r) := by
  have key : ∀ d, PrefixInv k 𝒜 (t + 2 * r + (n - d)) := by
    intro d
    induction d with
    | zero => exact prefixInv_of_le 𝒜 (by omega)
    | succ d ih =>
      by_cases hd : d < n
      · have := prefix_descent ht htk hn hr hopt hlc (by omega) ih
        rwa [show t + 2 * r + (n - d) - 1 = t + 2 * r + (n - (d + 1)) by omega] at this
      · rwa [show n - (d + 1) = n - d by omega]
  simpa using key n

/-- AK Lemma 7, trace form: for an optimal left-compressed `𝒜` invariant on `pre a`, whose
dual is invariant on `pre b'` (so `𝒜`'s complements are determined on `[n - b', n)`), the trace
of a member `B` on `pre a` and the complement trace of a member `C` on `[n - b', n)` cover
at least `n - k + t` points. -/
lemma cross_union {k t a b' : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜)
    (ha : PrefixInv k 𝒜 a) (hb : PrefixInv (n - k) (dual 𝒜) b') {B C : Finset (Fin n)}
    (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) :
    n - k + t ≤ #((B ∩ pre n a) ∪ (Cᶜ ∩ ({x | n - b' ≤ (x : ℕ)} : Finset (Fin n)))) := by
  classical
  have hu := hopt.1
  set X := B ∩ pre n a with hX
  set Y := Cᶜ ∩ ({x | n - b' ≤ (x : ℕ)} : Finset (Fin n)) with hY
  by_contra hlt
  push Not at hlt
  obtain ⟨F, hXYF, hF⟩ := exists_superset_card_eq (s := X ∪ Y) (n := n - k + t - 1)
    (by omega) (by simp; omega)
  have hXB : #X ≤ k := (card_le_card inter_subset_left).trans (hu B hB).le
  obtain ⟨B₁, hXB₁, hB₁F, hB₁⟩ :=
    exists_subsuperset_card_eq (subset_union_left.trans hXYF) hXB (by omega)
  have hYC : #Y ≤ n - k :=
    (card_le_card inter_subset_left).trans (by rw [card_compl, hu C hC]; simp)
  obtain ⟨G, hYG, hGF, hG⟩ :=
    exists_subsuperset_card_eq (subset_union_right.trans hXYF) hYC (by omega)
  have hB₁mem : B₁ ∈ 𝒜 := mem_of_trace_subset hu hlc ha hB hB₁ hXB₁
  have hD : G.map Fin.revPerm.toEmbedding ∈ dual 𝒜 := by
    refine mem_of_trace_subset (uniform_dual hu) (leftComp_dual hlc) hb
      (B := (Cᶜ).map Fin.revPerm.toEmbedding) (mem_image_of_mem _ hC) (by simp [hG]) ?_
    intro x hx
    rw [mem_inter, mem_dualSet] at hx
    have hxb : (x : ℕ) < b' := by simpa [pre] using hx.2
    rw [mem_map_equiv]
    apply hYG
    simp only [hY, mem_inter, mem_compl, mem_filter, mem_univ, true_and]
    refine ⟨by simpa using hx.1, ?_⟩
    rw [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    omega
  obtain ⟨C₁, hC₁, hC₁e⟩ := mem_image.1 hD
  have hCG : C₁ᶜ = G := (map_inj).1 hC₁e
  have hsub : B₁ ∩ C₁ ⊆ F \ G := by
    intro x hx
    rw [mem_inter] at hx
    rw [mem_sdiff, ← hCG, mem_compl, not_not]
    exact ⟨hB₁F hx.1, hx.2⟩
  have h1 := card_le_card hsub
  rw [card_sdiff_of_subset hGF] at h1
  have h2 := hopt.2.1 B₁ hB₁mem C₁ hC₁
  omega

/-- AK §5: an optimal left-compressed family lies inside some `fam n k t r`. -/
lemma exists_subset_fam {k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) :
    ∃ r, 𝒜 ⊆ fam n k t r := by
  classical
  obtain ⟨r, ρ, hρr, hrρ, hρk, hr, hρ⟩ := choose_r ht htk hn
  have hkn : k < n := by omega
  have hA := prefixInv_window (by omega) htk hn hr hopt hlc
  have hopt' := optimal_dual hkn.le (by omega) hopt
  have hρn : t + 2 * ρ < n := by omega
  have hr' : (n - k - (n + t - 2 * k) + 1) * (n + t - 2 * k + 2 * (k - t - ρ) + 1) <
      n * (k - t - ρ + 1) := by
    rw [show n - k - (n + t - 2 * k) + 1 = k - t + 1 by omega,
      show n + t - 2 * k + 2 * (k - t - ρ) + 1 = n - (t + 2 * ρ - 1) by omega,
      show k - t - ρ + 1 = k - t + 1 - ρ by omega]
    have hun : t + 2 * ρ - 1 ≤ n := by omega
    have hρc : ρ ≤ k - t + 1 := by omega
    generalize k - t + 1 = c at hρ hρc ⊢
    generalize t + 2 * ρ - 1 = u at hρ hun ⊢
    obtain ⟨p, rfl⟩ : ∃ p, n = u + p := ⟨n - u, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, c = ρ + q := ⟨c - ρ, by omega⟩
    rw [show u + p - u = p by omega, show ρ + q - ρ = q by omega]
    nlinarith
  have hD := prefixInv_window (r := k - t - ρ) (by omega) (by omega) (by omega) hr' hopt'
    (leftComp_dual hlc)
  have hsuf : n - (n + t - 2 * k + 2 * (k - t - ρ)) = t + 2 * ρ := by omega
  by_cases hall : ∀ B ∈ 𝒜, t + r ≤ #(B ∩ pre n (t + 2 * r))
  · refine ⟨r, fun B hB => ?_⟩
    simp only [fam, mem_filter, mem_univ, true_and]
    rw [filter_eq_inter_pre]
    exact ⟨hopt.1 B hB, hall B hB⟩
  · push Not at hall
    obtain ⟨B, hB, hBlt⟩ := hall
    refine ⟨ρ, fun C hC => ?_⟩
    simp only [fam, mem_filter, mem_univ, true_and]
    rw [filter_eq_inter_pre]
    refine ⟨hopt.1 C hC, ?_⟩
    have h1 := cross_union (by omega) htk hn hopt hlc hA hD hB hC
    rw [hsuf] at h1
    have h2 := card_union_le (B ∩ pre n (t + 2 * r))
      (Cᶜ ∩ ({x | t + 2 * ρ ≤ (x : ℕ)} : Finset (Fin n)))
    have h3 := card_inter_pre_add_suf C (t + 2 * ρ)
    have h4 := card_inter_pre_add_suf (univ : Finset (Fin n)) (t + 2 * ρ)
    have h5 := card_compl_inter_add C ({x | t + 2 * ρ ≤ (x : ℕ)} : Finset (Fin n))
    rw [univ_inter, univ_inter, card_pre hρn.le, card_univ, Fintype.card_fin] at h4
    rw [hopt.1 C hC] at h3
    omega

/-- Small ground sets: every `k`-uniform family lies in `fam n k t (k - t)`. -/
lemma subset_fam_small {k t : ℕ} (htk : t ≤ k) (hn : n + t ≤ 2 * k)
    {F : Finset (Finset (Fin n))} (hF : ∀ A ∈ F, A.card = k) : F ⊆ fam n k t (k - t) := by
  intro A hA
  have hk := hF A hA
  simp only [fam, mem_filter, mem_univ, true_and]
  rw [filter_true_of_mem (fun x _ => by have := x.isLt; omega)]
  omega

theorem erdos_83_ak (m k t : ℕ) (ht : 2 ≤ t) (htk : t ≤ k) (hkm : k ≤ m)
    (F : Finset (Finset (Fin m))) (hF : ∀ A ∈ F, A.card = k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card) :
    ∃ r : ℕ, F.card ≤ ({A : Finset (Fin m) | A.card = k ∧
      t + r ≤ (A.filter fun i : Fin m => (i : ℕ) < t + 2 * r).card} : Finset _).card := by
  by_cases hsmall : m + t ≤ 2 * k
  · exact ⟨k - t, card_le_card (subset_fam_small htk hsmall hF)⟩
  · obtain ⟨𝒜, hopt, hlc⟩ := exists_optimal_leftComp m k t
    obtain ⟨r, hr⟩ := exists_subset_fam ht htk (by omega) hopt hlc
    exact ⟨r, (hopt.2.2 F hF hinter).trans (card_le_card hr)⟩

example : type_of% @erdos_83_ak = type_of% @Erdos83.erdos_83.variants.ahlswede_khachatrian := rfl

end Erdos83AK
