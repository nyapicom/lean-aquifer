/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/44.lean, Apache-2.0),
`Erdos44.erdos_44.variants.empty_start`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos44-empty-start.md).
-/
import FormalConjectures.ErdosProblems.«44»
import AquiferMemo.Sidon

/-
Proof sketch: the memo's `eventually_le_maxSidonSubsetCard_Icc` gives (1 - ε)√M ≤ h(M) for large M,
and h(M) is attained by some Sidon subset of {1, …, M} (memo
`exists_isSidon_card_eq_maxSidonSubsetCard`).
-/

namespace Erdos44EmptyStartDogfood

open Filter

theorem erdos_44_variants_empty_start : ∀ᵉ (ε > (0 : ℝ)), ∀ᶠ (M : ℕ) in Filter.atTop,
    ∃ᵉ (A ⊆ Finset.Icc 1 M), IsSidon (A : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ A.card := by
  intro ε hε
  filter_upwards [AquiferMemo.eventually_le_maxSidonSubsetCard_Icc hε] with M hM
  obtain ⟨A, hA, hS, hcard⟩ := AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 M)
  exact ⟨A, hA, hS, hcard ▸ hM⟩

end Erdos44EmptyStartDogfood
