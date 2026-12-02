/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/30.lean, Apache-2.0),
`Erdos30.erdos_30.variants.obryant`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12. O'Bryant's constant 0.99703 (2022) is
reached by the same argument as Balogh–Füredi–Roy's 0.998 (dogfood/Erdos30BFR.lean) with tighter
constants in the real-number step (log: dogfood/log/2026-12-02-erdos30-obryant.md).
-/
import FormalConjectures.ErdosProblems.«30»
import AquiferMemo.Sidon

/-
Proof sketch. As in dogfood/Erdos30BFR.lean (window variance on the four end blocks, Lindström's
count with slack for long pairs), with k = x² + θx, θ > 0.99703, x = N^{1/4}:
- windows: U ≤ (2 - 2θ)·25 x² ≈ 0.1485 x² (bound 0.15 x²);
- long pairs: q₁² + q₂² ≥ (1.7 - 2√0.15)² x²/2 ≥ 0.42 x², gap m - 2s - ℓk ≥ 0.069 x³;
- Lindström: x⁴ℓ(ℓ+1) - D(D+1) ≈ λ(1 - 2λθ + λ²) x⁵ ≈ 0.0234 x⁵ (bound 0.024 x⁵);
- 0.42 · 0.069 = 0.029 > 0.024. (Leading order: 0.0302 vs 0.0234; the margin closes near θ = 0.9965.)
The steps are the memo entries of `AquiferMemo.Sidon` (section BFR), ending in `sidon_card_le_obryant`.
-/

namespace Erdos30OBryantDogfood

open Erdos30 Finset AquiferMemo Filter

theorem obryant :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99703 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  rw [eventually_atTop]
  refine ⟨10 ^ 40 + 1, fun N hN => ?_⟩
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have : Erdos30.h N = B.card := hBeq
  rw [this]
  have h1 : ∀ a ∈ B, 1 ≤ a := fun a ha => (mem_Icc.1 (hB.1 ha)).1
  have hC : B.image (· - 1) ⊆ range (N - 1 + 1) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    have := mem_Icc.1 (hB.1 hb)
    rw [mem_range]; omega
  have hcard : (B.image (· - 1)).card = B.card := by
    refine card_image_of_injOn fun a ha b hb e => ?_
    have := h1 a ha; have := h1 b hb; have e' : a - 1 = b - 1 := e; omega
  have key := sidon_card_le_obryant _ (N - 1) (isSidon_image_sub B 1 hB.2 h1) hC (by omega)
  rw [hcard] at key
  have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  refine key.trans (add_le_add (Real.sqrt_le_sqrt hle) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    (by norm_num)

example : type_of% Erdos30.erdos_30.variants.obryant := obryant

end Erdos30OBryantDogfood
