/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/30.lean, Apache-2.0),
`Erdos30.erdos_30.variants.lindstrom`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12, from the Erdős–Turán window
inequality of `AquiferMemo.Sidon` with a sharper choice of constants.
-/
import FormalConjectures.ErdosProblems.«30»
import AquiferMemo.Sidon

/-
Proof sketch (Lindström's bound h(N) ≤ √N + N^{1/4} + 1, all N).
Let A ⊆ {1, …, N} be Sidon, k = |A|, N ≥ 1 (N = 0 is trivial).
1. Shift: A - 1 ⊆ {0, …, N - 1} is Sidon with k elements, so the window inequality
   (`AquiferMemo.sidon_window_bound` with N - 1) gives k² m ≤ (N + m)(k + m) for all m ≥ 1.
2. Let x = N^{1/4} ≥ 1, B = x² + x + 1, m = ⌈x³⌉ = x³ + d with 0 ≤ d < 1. Then
   m B² - (N + m)(B + m) = x⁵ + d (2x² + x) - d² ≥ 0.
3. If k > B, subtracting gives m (k² - B²) ≤ (N + m)(k - B), so m (k + B) ≤ N + m.
   But m (k + B) > 2 m B ≥ 2 x³ (x² + x + 1) > x⁴ + x³ + 1 > N + m. So k ≤ B.
Steps 1–3 are the memo entries `isSidon_image_sub`, `sidon_window_bound_Icc`,
`le_sqrt_add_rpow_add_one` and `sidon_card_le_sqrt_add_rpow_add_one` in `AquiferMemo.Sidon`.
-/

namespace Erdos30LindstromDogfood

open Erdos30

theorem lindstrom (N : ℕ) :
    (h N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have : Erdos30.h N = B.card := hBeq
  rw [this]
  exact AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one B N hB.2 hB.1

example : type_of% Erdos30.erdos_30.variants.lindstrom := lindstrom

end Erdos30LindstromDogfood
