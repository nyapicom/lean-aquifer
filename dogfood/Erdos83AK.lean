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

次: Work section 2 (subagent): `choose_r`, `cross_union`, `exists_subset_fam`, `prefixInv_window`
(from `prefix_descent` by descent from `L = n`, start `prefixInv_of_le`). Then `prefix_descent` (AK Lemma 6).
Section 1 is done (shifting, weight argument, duality helpers `mem_dualSet`, `card_dual`, …).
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

/-! ### Section 3: Lemma 6 of AK (pushing–pulling) as a descent -/

/-- AK Lemma 6, one step: an optimal left-compressed family invariant on `pre L`, with
`L > t + 2r` and `(k - t + 1)(t + 2r + 1) < n (r + 1)`, is invariant on `pre (L - 1)`. -/
lemma prefix_descent {k t r L : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hL : t + 2 * r < L) (hinv : PrefixInv k 𝒜 L) :
    PrefixInv k 𝒜 (L - 1) := by
  sorry

/-- AK Lemma 6: an optimal left-compressed family is invariant on `pre (t + 2r)` when
`(k - t + 1)(t + 2r + 1) < n (r + 1)`. -/
lemma prefixInv_window {k t r : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) : PrefixInv k 𝒜 (t + 2 * r) := by
  sorry

/-! ### Section 2: choice of `r`, Lemma 7 of AK, assembly -/

/-- The two parameters: `r` with `(k-t+1)(t+2r+1) < n (r+1)` and `ρ ≤ r ≤ ρ + 1` with
`n ρ < (k-t+1)(t+2ρ-1)` (the dual condition). False for `t = 1` (`ρ = 0` fails). -/
lemma choose_r {n k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t) :
    ∃ r ρ : ℕ, ρ ≤ r ∧ r ≤ ρ + 1 ∧ ρ ≤ k - t ∧
      (k - t + 1) * (t + 2 * r + 1) < n * (r + 1) ∧ n * ρ < (k - t + 1) * (t + 2 * ρ - 1) := by
  sorry

/-- AK Lemma 7, trace form: for an optimal left-compressed `𝒜` invariant on `pre a`, whose
dual is invariant on `pre b'` (so `𝒜`'s complements are determined on `[n - b', n)`), the trace
of a member `B` on `pre a` and the complement trace of a member `C` on `[n - b', n)` cover
at least `n - k + t` points. -/
lemma cross_union {k t a b' : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜)
    (ha : PrefixInv k 𝒜 a) (hb : PrefixInv (n - k) (dual 𝒜) b') {B C : Finset (Fin n)}
    (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) :
    n - k + t ≤ #((B ∩ pre n a) ∪ (Cᶜ ∩ ({x | n - b' ≤ (x : ℕ)} : Finset (Fin n)))) := by
  sorry

/-- AK §5: an optimal left-compressed family lies inside some `fam n k t r`. -/
lemma exists_subset_fam {k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) :
    ∃ r, 𝒜 ⊆ fam n k t r := by
  sorry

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
