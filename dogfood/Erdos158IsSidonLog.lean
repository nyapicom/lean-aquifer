/-
Erdős Problem 158 (`variants.isSidon'`):
For every infinite Sidon set `A ⊆ ℕ`,
`liminf_{N → ∞} |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) < ∞`.

Proof sketch (Erdős / Erdős–Sárközy–Sós [ESS94], reusing `AquiferMemo.Sidon`):
Fix a large `J ≥ 100` with `4 ^ J ≥ N₀`, set `m = 4 ^ J` and geometric checkpoints
`x j = m * 4 ^ j = 4 ^ (J + j)` (`j = 0, …, J`), and let `B = A ∩ [0, 4 ^ (2 J)]`.
1. Window counting on the blocks `(x j, x (j + 1)]`, Abel summation, and Cauchy–Schwarz
   are packaged in `AquiferMemo.sidon_exists_small_ratio` (using
   `AquiferMemo.sidon_card_Ioo_le_three_sqrt` and `AquiferMemo.abel_sum_pow_two_inv`),
   giving `∃ N ≥ N₀, |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) ≤ 20`.
2. Hence `∃ᶠ N in atTop, ENNReal.ofReal (...) ≤ ENNReal.ofReal 20`, and
   `Filter.liminf_le_of_frequently_le'` gives `liminf ... ≤ ENNReal.ofReal 20 < ⊤`.
-/
import Mathlib
import FormalConjectures.ErdosProblems.«158»
import AquiferMemo.Sidon

open Filter Real
open scoped Topology ENNReal

namespace Erdos158IsSidonLog

/-- Erdős Problem 158 (`variants.isSidon'`): every infinite Sidon set `A ⊆ ℕ` satisfies
`liminf_{N → ∞} |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) < ∞`. -/
theorem erdos_158_isSidon' {A : Set ℕ} (_hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N : ℕ =>
      ENNReal.ofReal ((A ∩ Set.Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ) * log (N : ℝ) ^ (1 / 2 : ℝ)))
      atTop < ⊤ := by
  have hfreq : ∃ᶠ N : ℕ in atTop,
      ENNReal.ofReal ((A ∩ Set.Iio N).ncard * (N : ℝ) ^ (-1 / 2 : ℝ) * log (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal 20 := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hle⟩ := AquiferMemo.sidon_exists_small_ratio A hAsid N₀
    exact ⟨N, hN, ENNReal.ofReal_le_ofReal hle⟩
  exact lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' hfreq) ENNReal.ofReal_lt_top

-- Confirm exact statement compatibility with `Erdos158.erdos_158.variants.isSidon'`.
example : @erdos_158_isSidon' = @Erdos158.erdos_158.variants.isSidon' := by
  funext A hAinf hAsid
  exact proof_irrel _ _

end Erdos158IsSidonLog
