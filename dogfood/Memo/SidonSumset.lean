/-
Memo entries on Sidon sumsets and reflections (Aquifer dogfooding, 2026-12).
From the proof of Erdős 840 `variants.erdos_freud_lower` (dogfood/Erdos840Lower.lean).
Apache-2.0.
`IsSidon` is formal-conjectures' definition (FormalConjecturesForMathlib).
-/
import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

/-! Exact sumset cardinalities and reflection invariance for finite Sidon sets. -/

namespace AquiferMemo

open scoped Pointwise

/-- **Sumset cardinality of a finite Sidon set.** For a finite Sidon set `B` in an additive
commutative monoid, the sumset `B + B` has exact cardinality `(B.card + 1).choose 2`. Use this
whenever converting `IsSidon (B : Set α)` into the exact count of `B + B`. -/
theorem card_add_self_of_isSidon {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {B : Finset α} (hB : IsSidon (B : Set α)) :
    (B + B).card = (B.card + 1).choose 2 := by
  have h_eq : B.sym2.image Sym2.add = B + B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Sym2.ind with | _ a b =>
      rw [Finset.mk_mem_sym2_iff] at hz
      exact ⟨a, hz.1, b, hz.2, Sym2.add_mk a b⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, Sym2.add_mk a b⟩
  have hinj : Set.InjOn Sym2.add (B.sym2 : Set (Sym2 α)) := by
    intro z₁ hz₁ z₂ hz₂ hsum
    induction z₁ using Sym2.ind with | _ a₁ b₁ =>
    induction z₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Finset.mem_coe, Finset.mk_mem_sym2_iff] at hz₁ hz₂
    simp only [Sym2.add_mk] at hsum
    rcases hB a₁ hz₁.1 a₂ hz₂.1 b₁ hz₁.2 b₂ hz₂.2 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  rw [← h_eq, Finset.card_image_of_injOn hinj, Finset.card_sym2]

/-- **Reflecting a Sidon set in `[0, N]` preserves the Sidon property.** If `B : Finset ℕ` is
Sidon and `∀ b ∈ B, b ≤ N`, then `B.image (fun b => N - b)` is also Sidon. Use this alongside
`isSidon_image_add` and `isSidon_image_sub` when flipping a bounded Sidon set by `b ↦ N - b`. -/
theorem isSidon_image_const_sub {B : Finset ℕ} {N : ℕ}
    (hB : IsSidon (B : Set ℕ)) (hB_le : ∀ b ∈ B, b ≤ N) :
    IsSidon ((B.image (fun b => N - b) : Finset ℕ) : Set ℕ) := by
  rintro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ hsum
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨b₂, hb₂, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₃) with ⟨b₃, hb₃, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₄) with ⟨b₄, hb₄, rfl⟩
  have := hB_le b₁ hb₁
  have := hB_le b₂ hb₂
  have := hB_le b₃ hb₃
  have := hB_le b₄ hb₄
  have hsum' : b₁ + b₃ = b₂ + b₄ := by omega
  rcases hB b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Cross-sumset cardinality of a Sidon set and its reflection.** For a nonempty finite Sidon
set `B : Finset ℕ` bounded above by `N`, the sumset `B + B.image (fun b => N - b)` has exact
cardinality `B.card * (B.card - 1) + 1` (one repeated sum `N` from diagonal pairs `b + (N - b)`,
plus `B.card * (B.card - 1)` distinct off-diagonal sums). Use this when counting `B + (N - B)` in
reflected Sidon constructions such as Erdős–Freud. -/
theorem card_add_reflect_of_isSidon {B : Finset ℕ} {N : ℕ}
    (hB : IsSidon (B : Set ℕ)) (hB_ne : B.Nonempty) (hB_le : ∀ b ∈ B, b ≤ N) :
    (B + B.image (fun b => N - b)).card = B.card * (B.card - 1) + 1 := by
  let g : ℕ × ℕ → ℕ := fun p => p.1 + (N - p.2)
  have h_eq : B + B.image (fun b => N - b) = insert N (B.offDiag.image g) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_insert, Finset.mem_offDiag, g]
    constructor
    · rintro ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩
      by_cases hab : a = b
      · left; subst hab; exact Nat.add_sub_of_le (hB_le a ha)
      · right; exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
    · rintro (hx | ⟨⟨a, b⟩, ⟨ha, hb, _⟩, rfl⟩)
      · rw [hx]
        obtain ⟨b₀, hb₀⟩ := hB_ne
        exact ⟨b₀, hb₀, N - b₀, ⟨b₀, hb₀, rfl⟩, Nat.add_sub_of_le (hB_le b₀ hb₀)⟩
      · exact ⟨a, ha, N - b, ⟨b, hb, rfl⟩, rfl⟩
  have hN_not : N ∉ B.offDiag.image g := by
    simp only [Finset.mem_image, Finset.mem_offDiag, g]
    rintro ⟨⟨a, b⟩, ⟨_, hb, hab⟩, hsum⟩
    have := hB_le b hb
    omega
  have hinj : Set.InjOn g (B.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hsum
    simp only [Finset.mem_coe, Finset.mem_offDiag] at h₁ h₂
    have hb₁ := hB_le b₁ h₁.2.1
    have hb₂ := hB_le b₂ h₂.2.1
    have hsum' : a₁ + b₂ = a₂ + b₁ := by dsimp [g] at hsum; omega
    rcases hB a₁ h₁.1 a₂ h₂.1 b₂ h₂.2.1 b₁ h₁.2.1 hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h₁.2.2
  rw [h_eq, Finset.card_insert_of_notMem hN_not, Finset.card_image_of_injOn hinj,
    Finset.offDiag_card, Nat.mul_sub_one]

/-- **Subset and cardinality of a set unioned with its reflection.** For `B : Finset ℕ` with
`1 ≤ b` and `2 * b < N` for all `b ∈ B`, the reflected union `B ∪ B.image (fun b => N - b)` is a
subset of `Finset.Icc 1 N` of cardinality `2 * B.card`. Use this in Erdős–Freud-type reflected
constructions (such as `B ⊆ Finset.Icc 1 (N / 3)`) to get both the ambient bound and the doubled
size at once. -/
theorem union_reflect_subset_Icc_and_card {N : ℕ} {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ 2 * b < N) :
    B ∪ B.image (fun b => N - b) ⊆ Finset.Icc 1 N ∧
      (B ∪ B.image (fun b => N - b)).card = 2 * B.card := by
  have hsub : B ∪ B.image (fun b => N - b) ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · have hx' := hB x hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hb' := hB b hb
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint B (B.image (fun b => N - b)) := by
    rw [Finset.disjoint_left]
    intro x hxB hxIm
    rcases Finset.mem_image.mp hxIm with ⟨b, hb, hxb⟩
    have hx' := hB x hxB
    have hb' := hB b hb
    omega
  have himg_card : (B.image (fun b => N - b)).card = B.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hB x hx
    have hy' := hB y hy
    dsimp only at hxy
    omega
  refine ⟨hsub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, himg_card, two_mul]

/-- **Unique representations outside `N` for an Erdős–Freud reflected Sidon set.** If
`B : Finset ℕ` is a Sidon set with `1 ≤ b` and `3 * b ≤ N` for all `b ∈ B`, then the reflected
union `A = B ∪ B.image (fun b => N - b)` has at most one repeated sum (`N`): whenever
`a₁ + a₂ = b₁ + b₂` with `a₁, a₂, b₁, b₂ ∈ A`, either `a₁ + a₂ = N` or
`a₁ = b₁ ∧ a₂ = b₂ ∨ a₁ = b₂ ∧ a₂ = b₁`. Use this to prove uniqueness of sums `≠ N` (such as
`HasAtMostOneRepeatedSum`) for reflected Sidon constructions. -/
theorem sum_eq_const_or_eq_of_union_reflect_of_isSidon {N : ℕ} {B : Finset ℕ}
    (hB_bound : ∀ b ∈ B, 1 ≤ b ∧ 3 * b ≤ N) (hB_sid : IsSidon (B : Set ℕ))
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ ∈ B ∪ B.image (fun b => N - b)) (ha₂ : a₂ ∈ B ∪ B.image (fun b => N - b))
    (hb₁ : b₁ ∈ B ∪ B.image (fun b => N - b)) (hb₂ : b₂ ∈ B ∪ B.image (fun b => N - b))
    (hsum : a₁ + a₂ = b₁ + b₂) :
    a₁ + a₂ = N ∨ (a₁ = b₁ ∧ a₂ = b₂ ∨ a₁ = b₂ ∧ a₂ = b₁) := by
  have hB_le_N : ∀ b ∈ B, b ≤ N := fun b hb => by
    have := hB_bound b hb
    omega
  have hC_sid : IsSidon ((B.image (fun b => N - b) : Finset ℕ) : Set ℕ) :=
    isSidon_image_const_sub hB_sid hB_le_N
  have h_mixed : ∀ {x bx z bz : ℕ}, x ∈ B → bx ∈ B → z ∈ B → bz ∈ B →
      x + (N - bx) = z + (N - bz) →
      x + (N - bx) = N ∨ x = z ∧ N - bx = N - bz := by
    intro x bx z bz hx hbx hz hbz heq
    have hbx_le := hB_le_N bx hbx
    have hbz_le := hB_le_N bz hbz
    rcases hB_sid x hx z hz bz hbz bx hbx (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by rw [h2]⟩
    · left; omega
  rw [Finset.mem_union, Finset.mem_image] at ha₁ ha₂ hb₁ hb₂
  rcases ha₁ with ha₁B | ⟨ba₁, hba₁, rfl⟩ <;> rcases ha₂ with ha₂B | ⟨ba₂, hba₂, rfl⟩
  · have ha₁' := hB_bound a₁ ha₁B
    have ha₂' := hB_bound a₂ ha₂B
    rcases hb₁ with hb₁B | ⟨bb₁, hbb₁, rfl⟩ <;> rcases hb₂ with hb₂B | ⟨bb₂, hbb₂, rfl⟩
    · right
      exact hB_sid a₁ ha₁B b₁ hb₁B a₂ ha₂B b₂ hb₂B hsum
    · exfalso
      have hb₁' := hB_bound b₁ hb₁B
      have hbb₂' := hB_bound bb₂ hbb₂
      omega
    · exfalso
      have hbb₁' := hB_bound bb₁ hbb₁
      have hb₂' := hB_bound b₂ hb₂B
      omega
    · exfalso
      have hbb₁' := hB_bound bb₁ hbb₁
      have hbb₂' := hB_bound bb₂ hbb₂
      omega
  · have ha₁' := hB_bound a₁ ha₁B
    have hba₂' := hB_bound ba₂ hba₂
    rcases hb₁ with hb₁B | ⟨bb₁, hbb₁, rfl⟩ <;> rcases hb₂ with hb₂B | ⟨bb₂, hbb₂, rfl⟩
    · exfalso
      have hb₁' := hB_bound b₁ hb₁B
      have hb₂' := hB_bound b₂ hb₂B
      omega
    · rcases h_mixed ha₁B hba₂ hb₁B hbb₂ hsum with hN | ⟨h1, h2⟩
      · exact Or.inl hN
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · rcases h_mixed ha₁B hba₂ hb₂B hbb₁ (by omega) with hN | ⟨h1, h2⟩
      · exact Or.inl hN
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exfalso
      have hbb₁' := hB_bound bb₁ hbb₁
      have hbb₂' := hB_bound bb₂ hbb₂
      omega
  · have hba₁' := hB_bound ba₁ hba₁
    have ha₂' := hB_bound a₂ ha₂B
    rcases hb₁ with hb₁B | ⟨bb₁, hbb₁, rfl⟩ <;> rcases hb₂ with hb₂B | ⟨bb₂, hbb₂, rfl⟩
    · exfalso
      have hb₁' := hB_bound b₁ hb₁B
      have hb₂' := hB_bound b₂ hb₂B
      omega
    · rcases h_mixed ha₂B hba₁ hb₁B hbb₂ (by omega) with hN | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · rcases h_mixed ha₂B hba₁ hb₂B hbb₁ (by omega) with hN | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exfalso
      have hbb₁' := hB_bound bb₁ hbb₁
      have hbb₂' := hB_bound bb₂ hbb₂
      omega
  · have hba₁' := hB_bound ba₁ hba₁
    have hba₂' := hB_bound ba₂ hba₂
    rcases hb₁ with hb₁B | ⟨bb₁, hbb₁, rfl⟩ <;> rcases hb₂ with hb₂B | ⟨bb₂, hbb₂, rfl⟩
    · exfalso
      have hb₁' := hB_bound b₁ hb₁B
      have hb₂' := hB_bound b₂ hb₂B
      omega
    · exfalso
      have hb₁' := hB_bound b₁ hb₁B
      have hbb₂' := hB_bound bb₂ hbb₂
      omega
    · exfalso
      have hbb₁' := hB_bound bb₁ hbb₁
      have hb₂' := hB_bound b₂ hb₂B
      omega
    · right
      have ha₁C : N - ba₁ ∈ B.image (fun b => N - b) := Finset.mem_image.mpr ⟨ba₁, hba₁, rfl⟩
      have ha₂C : N - ba₂ ∈ B.image (fun b => N - b) := Finset.mem_image.mpr ⟨ba₂, hba₂, rfl⟩
      have hb₁C : N - bb₁ ∈ B.image (fun b => N - b) := Finset.mem_image.mpr ⟨bb₁, hbb₁, rfl⟩
      have hb₂C : N - bb₂ ∈ B.image (fun b => N - b) := Finset.mem_image.mpr ⟨bb₂, hbb₂, rfl⟩
      exact hC_sid (N - ba₁) ha₁C (N - bb₁) hb₁C (N - ba₂) ha₂C (N - bb₂) hb₂C hsum

end AquiferMemo
