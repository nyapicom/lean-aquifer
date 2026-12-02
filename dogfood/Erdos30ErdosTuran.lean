/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/30.lean, Apache-2.0),
`Erdos30.erdos_30.variants.erdos_turan`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12, by the Erdős–Turán window count.
-/
import FormalConjectures.ErdosProblems.«30»
import AquiferMemo.Sidon

/-
Proof sketch (Erdős–Turán 1941).
Let A ⊆ {0, …, N} be Sidon, k = |A|, m ≥ 1. For t < T := N + m + 1 let
W t = {a ∈ A | a < t ≤ a + m} (a window of length m) and c t = |W t|.
1. Σ_t c t = k m: each a lies in the m windows t = a + 1, …, a + m (all < T).
2. Σ_t c t (c t - 1) ≤ m (m - 1): the triples (t, a, b) with a ≠ b in W t map injectively to
   (t - a, t - b) ∈ offDiag {1, …, m}; injective because b - a determines (a, b) in a Sidon set.
3. Cauchy–Schwarz: (k m)² ≤ T Σ c t² ≤ T (k m + m (m - 1)), so k² m ≤ (N + m + 1)(k + m).
4. With x = N^{1/4} and m = ⌈x³⌉: k² ≤ (x + 2) k + (x + 2)(x³ + 1), so k ≤ x² + 5 x.
   Steps 1–4 are the memo entries in `AquiferMemo.Sidon`.
-/

namespace Erdos30ErdosTuranDogfood

open Erdos30 Filter

theorem erdos_turan :
    ∃ C : ℝ, ∀ᶠ N in atTop, (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + C * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine ⟨5, eventually_atTop.2 ⟨1, fun N hN => ?_⟩⟩
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have hBr : B ⊆ Finset.range (N + 1) := fun b hb => by
    have := Finset.mem_Icc.1 (hB.1 hb)
    exact Finset.mem_range.2 (by omega)
  have : Erdos30.h N = B.card := hBeq
  rw [this]
  exact AquiferMemo.sidon_card_le_sqrt_add B N hB.2 hBr hN

example : type_of% Erdos30.erdos_30.variants.erdos_turan := erdos_turan

end Erdos30ErdosTuranDogfood
