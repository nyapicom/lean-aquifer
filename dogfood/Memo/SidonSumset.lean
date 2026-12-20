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

end AquiferMemo
