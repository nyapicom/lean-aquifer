/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/30.lean, Apache-2.0),
`Erdos30.erdos_30.variants.balogh_furedi_roy`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12, after Balogh–Füredi–Roy
(Amer. Math. Monthly 130 (2023), arXiv:2103.15850), with case (iii) of their §4 replaced by a
bound on each end block separately (see the log dogfood/log/2026-12-02-erdos30-bfr.md).
-/
import FormalConjectures.ErdosProblems.«30»
import AquiferMemo.Sidon

/-
Proof sketch (h(N) ≤ √N + 0.998 N^{1/4} for large N).
Let A ⊆ {0, …, N} be Sidon, k = |A|, x = N^{1/4}. Lindström (memo): k ≤ x² + x + 1.
Parameters: m = ⌈x³⌉ (window length), s = ⌊x³/25⌋ (end blocks), ℓ = ⌊17x/20⌋ (pair order),
c = x (reference window count).
1. Windows W t = {a ∈ A | a < t ≤ a + m}, t ≤ N + m. Σ|W t| = km, Σ|W t|² ≤ km + m(m - 1)
   (memo). Hence for every real c and every set T of windows
   Σ_{t∈T} (|W t| - c)² ≤ km + m² - 2ckm + c²(N + m + 1).
2. End blocks. r₁ = #{a < s}, R₁ = #{a < m - s}, r₂ = #{a ≥ N + 1 - s},
   R₂ = #{a ≥ N + s + 1 - m}. Windows t ∈ [1, s] have |W t| ≤ r₁, t ∈ [m - s, m) have
   |W t| ≥ R₁, t ∈ (N + m - s, N + m] have |W t| ≤ r₂, t ∈ (N, N + s] have |W t| ≥ R₂. So with
   u = (c - r)⁺, w = (R - c)⁺ and U = u₁² + w₁² + u₂² + w₂²: s U ≤ (right side of 1).
3. Lindström with slack. Sort A as f 0 < … < f (k - 1). The pairs (i, j), i < j ≤ i + ℓ, number
   D = ℓk - ℓ(ℓ+1)/2, have distinct differences (Sidon), whose sum is ≤ N ℓ(ℓ+1)/2
   (telescoping). A set of D distinct positive integers has sum ≥ D(D+1)/2 + Σ (d - D)⁺. So
   D(D + 1) + 2 Σ_pairs (f j - f i - ℓk)⁺ ≤ N ℓ(ℓ + 1).
4. Long pairs: f i < s, f j ≥ m - s (left) or f i < N + s + 1 - m, f j ≥ N + 1 - s (right) have
   f j - f i - ℓk ≥ m - 2s - ℓk. Left ones number ≥ q₁²/2 with q₁ = (min(r₁, ℓ + r₁ - R₁, k - R₁))⁺,
   right ones ≥ q₂²/2; a pair in both counts twice (its difference is ≥ N + 1 - 2s ≥ 2(m - 2s)).
   So D(D + 1) + (q₁² + q₂²)(m - 2s - ℓk) ≤ N ℓ(ℓ + 1).
5. Reals. Write k = x² + θx with θ > 0.998. Step 2 gives U ≤ (2(1 - θ)/β + o(1)) x² ≤ 0.1 x².
   q₁ ≥ ℓ - u₁ - w₁ etc., so q₁² + q₂² ≥ (2ℓ - 2√U)²/2 ≥ 2(0.85 - 0.317)² x². Step 4 at leading
   order: 0.0399 x⁵ ≤ (q₁² + q₂²)(m - 2s - ℓk) ≤ N ℓ(ℓ+1) - D(D+1) ≈ λ(1 - 2λθ + λ²) x⁵ ≤ 0.0221 x⁵.
   Contradiction for large x.
-/

-- The steps are the memo entries of `AquiferMemo.Sidon` (section BFR): `sidon_window_blocks` (1, 2),
-- `sidon_lindstrom_slack` (3, 4), `bfr_real` (5) and `sidon_card_le_bfr`.

namespace Erdos30BFRDogfood

open Erdos30 Finset AquiferMemo Filter

theorem balogh_furedi_roy :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.998 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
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
  have key := sidon_card_le_bfr _ (N - 1) (isSidon_image_sub B 1 hB.2 h1) hC (by omega)
  rw [hcard] at key
  have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  refine key.trans (add_le_add (Real.sqrt_le_sqrt hle) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    (by norm_num)

example : type_of% Erdos30.erdos_30.variants.balogh_furedi_roy := balogh_furedi_roy

end Erdos30BFRDogfood
