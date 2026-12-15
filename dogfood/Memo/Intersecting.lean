/-
Memo entries on `t`-intersecting families of finite sets (Aquifer dogfooding, 2026-12).
From the proof of the Ahlswede–Khachatrian complete intersection theorem, Erdős 83
`variants.ahlswede_khachatrian` (dogfood/Erdos83AK.lean).
Apache-2.0.
-/
import Mathlib

/-! Shifting (`UV.compression {i} {j}`) keeps a family `t`-intersecting and lowers a weight,
complement-reverse duality on `Fin n`, and traces of left-compressed families on an initial
segment. Families are `Finset (Finset α)`; "`t`-intersecting" is written out as
`∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B)` and "left-compressed" as
`∀ i j, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜`. -/

open Finset

namespace AquiferMemo

/-! ### Shifting a family (`UV.compression` with singletons) -/

/-- **Shift of a single set.** `UV.compress {i} {j} A` replaces `j ∈ A` by `i ∉ A`
(`insert i (A.erase j)`) when `i ∉ A` and `j ∈ A`, and leaves `A` alone otherwise. -/
theorem compress_single {α : Type*} [DecidableEq α] (i j : α) (A : Finset α) :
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

/-- **Members of a shifted family.** A member of `UV.compression {i} {j} 𝒜` is either a member
of `𝒜` whose shift `insert i (A'.erase j)` (when defined) is also in `𝒜`, or the shift of a
member `A ∋ j`, `i ∉ A`. -/
theorem mem_compression_single {α : Type*} [DecidableEq α] {i j : α} {𝒜 : Finset (Finset α)}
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

/-- **Shifting both sets keeps their intersection size.** If `i ∉ A, B` and `j ∈ A, B`, then
`#(insert i (A.erase j) ∩ insert i (B.erase j)) = #(A ∩ B)`. -/
theorem card_inter_shift_both {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (hjA : j ∈ A) (_hiB : i ∉ B) (hjB : j ∈ B) :
    #(insert i (A.erase j) ∩ insert i (B.erase j)) = #(A ∩ B) := by
  have : insert i (A.erase j) ∩ insert i (B.erase j) = insert i ((A ∩ B).erase j) := by
    ext x; simp only [mem_inter, mem_insert, mem_erase]; tauto
  rw [this, card_insert_of_notMem (by simp [hiA]), card_erase_of_mem (by simp [hjA, hjB])]
  have : 0 < #(A ∩ B) := card_pos.2 ⟨j, mem_inter.2 ⟨hjA, hjB⟩⟩
  omega

/-- **Shifting one set against another.** If `i ∉ A`, `j ∈ A`, and `B` does not contain `j`
without `i`, then shifting `A` (`j ↦ i`) does not shrink `#(A ∩ B)`. -/
theorem card_inter_shift_le {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (_hjA : j ∈ A) (hB : j ∉ B ∨ i ∈ B) :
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

/-- **Swapping which set is shifted.** If `i ∉ A` and `i ∉ B`, then
`insert i (A.erase j) ∩ B = A ∩ insert i (B.erase j)`. -/
theorem inter_shift_eq {α : Type*} [DecidableEq α] {i j : α} {A B : Finset α}
    (hiA : i ∉ A) (hiB : i ∉ B) :
    insert i (A.erase j) ∩ B = A ∩ insert i (B.erase j) := by
  ext x
  simp only [mem_inter, mem_insert, mem_erase]
  by_cases hx : x = i
  · subst hx; simp [hiA, hiB]
  · simp [hx]; tauto

/-- **A shifted member against a kept member.** In a `t`-intersecting family `𝒜`, if `A ∈ 𝒜`
with `i ∉ A`, `j ∈ A`, and `B ∈ 𝒜` is kept by the shift `j ↦ i` (its own shift, when defined, is
in `𝒜`), then `t ≤ #(insert i (A.erase j) ∩ B)`. -/
theorem tinter_shift_mixed {α : Type*} [DecidableEq α] {t : ℕ} {i j : α}
    {𝒜 : Finset (Finset α)} (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B))
    {A B : Finset α} (hA : A ∈ 𝒜) (hiA : i ∉ A) (hjA : j ∈ A) (hB : B ∈ 𝒜)
    (hB' : i ∉ B → j ∈ B → insert i (B.erase j) ∈ 𝒜) :
    t ≤ #(insert i (A.erase j) ∩ B) := by
  by_cases hc : i ∉ B ∧ j ∈ B
  · rw [inter_shift_eq hiA hc.1]; exact h _ hA _ (hB' hc.1 hc.2)
  · exact (h A hA B hB).trans (card_inter_shift_le hiA hjA (by tauto))

/-- **Shifting keeps a family `t`-intersecting.** If any two members of `𝒜` (possibly equal)
share at least `t` elements, so do any two members of `UV.compression {i} {j} 𝒜` (the shift
`j ↦ i`). With `Set.Sized.uvCompression` (size) and `UV.card_compression` (count) this is the
shifting step for the Erdős–Ko–Rado and Ahlswede–Khachatrian theorems. -/
theorem tinter_compression {α : Type*} [DecidableEq α] {t : ℕ} (i j : α)
    {𝒜 : Finset (Finset α)} (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B)) :
    ∀ A ∈ UV.compression {i} {j} 𝒜, ∀ B ∈ UV.compression {i} {j} 𝒜, t ≤ #(A ∩ B) := by
  intro A' hA' B' hB'
  rcases mem_compression_single hA' with ⟨hA1, hA2⟩ | ⟨A, hA, hiA, hjA, rfl⟩ <;>
    rcases mem_compression_single hB' with ⟨hB1, hB2⟩ | ⟨B, hB, hiB, hjB, rfl⟩
  · exact h _ hA1 _ hB1
  · rw [inter_comm]; exact tinter_shift_mixed h hB hiB hjB hA1 hA2
  · exact tinter_shift_mixed h hA hiA hjA hB1 hB2
  · rw [card_inter_shift_both hiA hjA hiB hjB]; exact h _ hA _ hB

/-- **Weight of a shifted set.** For a weight `w`, `i ∉ A` and `j ∈ A`:
`∑_{insert i (A.erase j)} w + w j = w i + ∑_A w`. -/
theorem sum_insert_erase_add {α : Type*} [DecidableEq α] (w : α → ℕ) {i j : α}
    {A : Finset α} (hiA : i ∉ A) (hjA : j ∈ A) :
    (∑ a ∈ insert i (A.erase j), w a) + w j = w i + ∑ a ∈ A, w a := by
  rw [sum_insert (by simp [hiA]), add_assoc, sum_erase_add _ _ hjA]

/-- **A nontrivial shift lowers the total weight.** For a weight `w : α → ℕ` with `w i < w j`,
if some member `A ∈ 𝒜` with `j ∈ A`, `i ∉ A` has its shift `insert i (A.erase j)` outside `𝒜`,
then `∑_{B ∈ UV.compression {i} {j} 𝒜} ∑_{a ∈ B} w a < ∑_{B ∈ 𝒜} ∑_{a ∈ B} w a`. So a family
of least weight (among families of a kind closed under shifting) is left-compressed. -/
theorem weight_compression_lt {α : Type*} [DecidableEq α] (w : α → ℕ) {i j : α}
    (hij : w i < w j) {𝒜 : Finset (Finset α)} {A : Finset α} (hA : A ∈ 𝒜) (hjA : j ∈ A)
    (hiA : i ∉ A) (hn : insert i (A.erase j) ∉ 𝒜) :
    ∑ B ∈ UV.compression {i} {j} 𝒜, ∑ a ∈ B, w a < ∑ B ∈ 𝒜, ∑ a ∈ B, w a := by
  rw [UV.compression, sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn]
  conv_rhs => rw [← filter_union_filter_not_eq (fun a => UV.compress {i} {j} a ∈ 𝒜) 𝒜,
    sum_union (disjoint_filter_filter_not _ _ _)]
  refine Nat.add_lt_add_left (sum_lt_sum ?_ ?_) _
  · intro B _
    rw [compress_single]
    split_ifs with hc
    · have := sum_insert_erase_add w hc.1 hc.2; omega
    · exact le_rfl
  · refine ⟨A, mem_filter.2 ⟨hA, by rwa [compress_single, if_pos ⟨hiA, hjA⟩]⟩, ?_⟩
    rw [compress_single, if_pos ⟨hiA, hjA⟩]
    have := sum_insert_erase_add w hiA hjA; omega

/-! ### Complement-reverse duality on `Fin n` -/

/-- **Membership in the complement-reverse.** `x ∈ (Aᶜ).map Fin.revPerm` iff `x.rev ∉ A`
(the dual set of `A ⊆ Fin n`: complement, then reverse the ground set). -/
theorem mem_dualSet {n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    x ∈ (Aᶜ).map Fin.revPerm.toEmbedding ↔ x.rev ∉ A := by
  simp [mem_map_equiv]

/-- **Complement-reverse is injective** on subsets of `Fin n`. -/
theorem dualSet_injective {n : ℕ} :
    Function.Injective fun A : Finset (Fin n) => (Aᶜ).map Fin.revPerm.toEmbedding := by
  intro A B h
  ext x
  have := congrArg (x.rev ∈ ·) h
  simp only [mem_dualSet, Fin.rev_rev, eq_iff_iff] at this
  tauto

/-- **Size of the complement-reverse.** `#((Aᶜ).map Fin.revPerm) = n - #A` for `A ⊆ Fin n`. -/
theorem card_dualSet {n : ℕ} (A : Finset (Fin n)) :
    #((Aᶜ).map Fin.revPerm.toEmbedding) = n - #A := by
  simp [card_compl]

/-- **Duality of `t`-intersection.** If `A, B ⊆ Fin n` are `k`-sets sharing `t` elements, their
complement-reverses share at least `n + t - 2k` elements. So the dual of a `k`-uniform
`t`-intersecting family is `(n - k)`-uniform and `(n - 2k + t)`-intersecting. -/
theorem le_card_dualSet_inter {n k t : ℕ} {A B : Finset (Fin n)} (hA : #A = k) (hB : #B = k)
    (h : t ≤ #(A ∩ B)) :
    n + t - 2 * k ≤
      #((Aᶜ).map Fin.revPerm.toEmbedding ∩ (Bᶜ).map Fin.revPerm.toEmbedding) := by
  have : (Aᶜ).map Fin.revPerm.toEmbedding ∩ (Bᶜ).map Fin.revPerm.toEmbedding =
      ((A ∪ B)ᶜ).map Fin.revPerm.toEmbedding := by
    ext x; simp only [mem_inter, mem_dualSet, mem_union]; tauto
  rw [this, card_dualSet]
  have h1 := card_union_add_card_inter A B
  have h2 : #(A ∪ B) ≤ n := (card_le_univ _).trans (by simp)
  rw [hA, hB] at h1
  omega

/-! ### Left-compressed families and their traces on an initial segment

`P` is an initial segment: `∀ x ∈ P, ∀ y ∉ P, x < y` (e.g. `{x : Fin n | x < L}`). -/

/-- **Extending a set while avoiding `Z`, or covering `Zᶜ`.** In a finite type, a set `S` with
`#S ≤ m ≤ card α` extends to an `m`-set `S' ⊇ S` whose new points avoid `Z`
(`S' ⊆ S ∪ Zᶜ`) or which contains all of `Zᶜ`. Use it to extend two traces to sets meeting as
little as possible. -/
theorem exists_extend_avoid {α : Type*} [Fintype α] [DecidableEq α] (S Z : Finset α) {m : ℕ}
    (hS : #S ≤ m) (hm : m ≤ Fintype.card α) :
    ∃ S', S ⊆ S' ∧ #S' = m ∧ (S' ⊆ S ∪ Zᶜ ∨ Zᶜ ⊆ S') := by
  by_cases h : m ≤ #(S ∪ Zᶜ)
  · obtain ⟨S', h1, h2, h3⟩ := exists_subsuperset_card_eq subset_union_left hS h
    exact ⟨S', h1, h3, Or.inl h2⟩
  · obtain ⟨S', h1, h2, h3⟩ := exists_subsuperset_card_eq (n := m) (subset_univ (S ∪ Zᶜ))
      (by omega) (by simpa using hm)
    exact ⟨S', subset_union_left.trans h1, h3, Or.inr (subset_union_right.trans h1)⟩

/-- **Pushing points into an initial segment (iterated left shifts).** In a left-compressed
family `𝒜` (replacing `j ∈ A` by a smaller `i ∉ A` stays in `𝒜`), let `P` be an initial
segment, `A ∈ 𝒜`, and `Z ⊆ P` disjoint from `A` with `#Z ≤ #(A \ P)`. Then some `A' ∈ 𝒜` with
`#A' = #A` has trace `A' ∩ P = (A ∩ P) ∪ Z` (points of `A` outside `P` are replaced by `Z`). -/
theorem leftComp_exists_push {α : Type*} [LinearOrder α] {P : Finset α}
    (hP : ∀ x ∈ P, ∀ y ∉ P, x < y) {𝒜 : Finset (Finset α)}
    (hlc : ∀ i j : α, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜)
    {A : Finset α} (hA : A ∈ 𝒜) {Z : Finset α} (hZ : Z ⊆ P) (hZA : Disjoint Z A)
    (hcard : #Z ≤ #(A \ P)) :
    ∃ A' ∈ 𝒜, A' ∩ P = (A ∩ P) ∪ Z ∧ #A' = #A := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨A, hA, by simp, rfl⟩
  | @insert z Z hz ih =>
    obtain ⟨A0, hA0, htr, hcA0⟩ := ih ((subset_insert _ _).trans hZ)
      (disjoint_of_subset_left (subset_insert _ _) hZA)
      ((card_le_card (subset_insert _ _)).trans hcard)
    have hzL : z ∈ P := hZ (mem_insert_self _ _)
    have hzA : z ∉ A := disjoint_left.1 hZA (mem_insert_self _ _)
    have hzA0 : z ∉ A0 := by
      intro h
      have : z ∈ A0 ∩ P := mem_inter.2 ⟨h, hzL⟩
      rw [htr] at this
      simp only [mem_union, mem_inter] at this
      tauto
    have hdisj : Disjoint (A ∩ P) Z := disjoint_left.2 fun x hx hxZ =>
      disjoint_left.1 hZA (mem_insert_of_mem hxZ) (mem_inter.1 hx).1
    have h1 := card_sdiff_add_card_inter A0 P
    have h2 := card_sdiff_add_card_inter A P
    rw [htr, card_union_of_disjoint hdisj] at h1
    rw [card_insert_of_notMem hz] at hcard
    obtain ⟨j, hj⟩ : (A0 \ P).Nonempty := by
      rw [← card_pos]; omega
    rw [mem_sdiff] at hj
    have hzj : z < j := hP z hzL j hj.2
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

/-- **Up-closure in the trace.** Let `𝒜` be `k`-uniform and left-compressed, and invariant on
an initial segment `P` (membership of a `k`-set depends only on its trace on `P`). If `B ∈ 𝒜`
and a `k`-set `B'` contains `B ∩ P`, then `B' ∈ 𝒜`. -/
theorem leftComp_mem_of_trace_subset {α : Type*} [LinearOrder α] {k : ℕ} {P : Finset α}
    (hP : ∀ x ∈ P, ∀ y ∉ P, x < y) {𝒜 : Finset (Finset α)} (hu : ∀ A ∈ 𝒜, #A = k)
    (hlc : ∀ i j : α, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜)
    (hinv : ∀ B C : Finset α, #B = k → #C = k → B ∩ P = C ∩ P → (B ∈ 𝒜 ↔ C ∈ 𝒜))
    {B B' : Finset α} (hB : B ∈ 𝒜) (hB' : #B' = k) (hsub : B ∩ P ⊆ B') : B' ∈ 𝒜 := by
  set Z := (B' ∩ P) \ B with hZdef
  have hZeq : (B ∩ P) ∪ Z = B' ∩ P := by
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
  have hdisj : Disjoint (B ∩ P) Z :=
    disjoint_left.2 fun x hx hxZ => (mem_sdiff.1 hxZ).2 (mem_inter.1 hx).1
  have h1 := card_union_of_disjoint hdisj
  rw [hZeq] at h1
  have h2 := card_sdiff_add_card_inter B P
  have h3 : #(B' ∩ P) ≤ #B' := card_le_card inter_subset_left
  have hBk := hu B hB
  obtain ⟨A', hA', htr, hc⟩ := leftComp_exists_push hP hlc hB (Z := Z)
    (sdiff_subset.trans inter_subset_right)
    (disjoint_left.2 fun x hxZ hxB => (mem_sdiff.1 hxZ).2 hxB) (by omega)
  rw [hZeq] at htr
  exact (hinv A' B' (hc.trans hBk) hB' htr).1 hA'

/-- **Traces of a left-compressed `t`-intersecting family stay `t`-intersecting** (Ahlswede–
Khachatrian Lemma 1, trace form). Let `𝒜` be a `k`-uniform, `t`-intersecting, left-compressed
family on a finite linear order `α` with `2k < card α + t`, invariant on an initial segment `P`.
Then the traces on `P` of any two members share `t` points: `t ≤ #(B ∩ C ∩ P)` (otherwise
extend the traces to members meeting in fewer than `t` points). -/
theorem leftComp_trace_tinter {α : Type*} [Fintype α] [LinearOrder α] {k t : ℕ}
    {P : Finset α} (hP : ∀ x ∈ P, ∀ y ∉ P, x < y) (hn : 2 * k < Fintype.card α + t)
    {𝒜 : Finset (Finset α)} (hu : ∀ A ∈ 𝒜, #A = k) (hti : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B))
    (hlc : ∀ i j : α, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜)
    (hinv : ∀ B C : Finset α, #B = k → #C = k → B ∩ P = C ∩ P → (B ∈ 𝒜 ↔ C ∈ 𝒜))
    {B C : Finset α} (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) : t ≤ #(B ∩ C ∩ P) := by
  by_contra hlt
  push Not at hlt
  set U := B ∩ P with hU
  set V := C ∩ P with hV
  have hUk : #U ≤ k := (card_le_card inter_subset_left).trans (hu B hB).le
  have hVk : #V ≤ k := (card_le_card inter_subset_left).trans (hu C hC).le
  have hkn : k ≤ Fintype.card α := (hu B hB) ▸ card_le_univ B
  obtain ⟨B', hUB', hB'k, hB'⟩ := exists_extend_avoid U V hUk hkn
  obtain ⟨C', hVC', hC'k, hC'⟩ := exists_extend_avoid V B' hVk hkn
  have key := hti B' (leftComp_mem_of_trace_subset hP hu hlc hinv hB hB'k hUB') C'
    (leftComp_mem_of_trace_subset hP hu hlc hinv hC hC'k hVC')
  have hI : U ∩ V = B ∩ C ∩ P := by ext; simp only [U, V, mem_inter]; tauto
  have hVn : #Vᶜ = Fintype.card α - #V := card_compl V
  have hVle : #V ≤ Fintype.card α := card_le_univ V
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
    · have h3 : #(Vᶜ ∩ B') + #(V ∩ B') = #B' := by
        rw [show Vᶜ ∩ B' = B' \ V by ext; simp [and_comm], inter_comm]
        exact card_sdiff_add_card_inter B' V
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
    rw [huniv, card_univ, hB'k, hC'k] at this
    omega

end AquiferMemo
