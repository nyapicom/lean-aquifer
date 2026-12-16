/-
Erdős 329 `variants.lower_bound`: there is a Sidon set `A ⊆ ℕ` with
`limsup |A ∩ [1, N]| / √N ≥ 1/2`.

次: Work 節 1（subagent）で `card_close_le`・`card_filter_lt_add_le`・`isSidon_union_far`・`sqrt_two_mul_le`、
節 2 で `extend`・`sqrtPartialDensity_le`（メモ `sidon_card_le_sqrt_add`）・`exists_sidon_frequently`（`Nat.rec` で列を作る）。

Proof sketch (blocks at growing scales, from the memo `AquiferMemo.Sidon`):
1. Step. Given a finite Sidon set `A ⊆ [1, M]`, take a prime `p ≥ 7M + 7` and the Bose–Chowla set
   `S ⊆ [0, m)`, `m = p² - 1`, `|S| = p` (`exists_sidon_card_prime`). Shift it to `B = S + m ⊆ [m, 2m)`
   (`isSidon_image_add`). Drop the elements below `m + M` and every `b` with some `b' ∈ B`,
   `b < b' ≤ b + M`: at most `M` of each (an interval of length `M`; distinct differences in a Sidon
   set). The rest `B'` has `≥ p - 2M` elements and `A ∪ B'` is Sidon:
   two `B'`-elements against two `A`-elements differ by `< M` (dropped) or are too large; one or
   three `B'`-elements are impossible by size (`b ≥ m > 2M`, `b₁ + b₂ ≥ 2m + 2M > b₃ + a`).
   With `M' = 2m`: `√M' / 2 ≤ p - 2M ≤ |A ∪ B'|` since `(p² - 1)/2 ≤ (p - 2M)²` for `p ≥ 7M`.
2. Iterate the step: `A₀ = ∅ ⊆ A₁ ⊆ …`, `Aₖ ⊆ [1, Mₖ]`, `Mₖ` strictly increasing, `√Mₖ / 2 ≤ |Aₖ|`.
3. `A = ⋃ Aₖ` is Sidon (any four elements lie in one `Aₖ`), and `|A ∩ [1, Mₖ]| ≥ |Aₖ|`.
4. The ratios are bounded by `1 + 5 = 6` (`sidon_card_le_sqrt_add`), so the limsup is a real
   limsup and is `≥ 1/2` since the ratio is `≥ 1/2` at every `Mₖ` (`k ≥ 1`).
-/
import FormalConjectures.ErdosProblems.«329»
import AquiferMemo.Sidon

open Filter

namespace Erdos329Lower

/-- In a Sidon set of naturals, the elements `b` that have another element `b'` with
`b < b' ≤ b + M` are at most `M` (each gives a different difference `b' - b ∈ [1, M]`). -/
lemma card_close_le (B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) (M : ℕ) :
    (B.filter fun b => ∃ b' ∈ B, b < b' ∧ b' ≤ b + M).card ≤ M := by
  sorry

/-- A finite set of naturals inside `[c, c + M)` has at most `M` elements. -/
lemma card_filter_lt_add_le (B : Finset ℕ) (c M : ℕ) (hB : ∀ b ∈ B, c ≤ b) :
    (B.filter fun b => b < c + M).card ≤ M := by
  sorry

/-- The union of a Sidon set `A ⊆ [1, M]` with a Sidon set `B'` whose elements are at least
`m + M` (`m > 2M`), below `2m`, and pairwise more than `M` apart, is Sidon. -/
lemma isSidon_union_far (A B : Finset ℕ) (M m : ℕ) (hA : IsSidon (A : Set ℕ))
    (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) (hB : IsSidon (B : Set ℕ)) (hm : 2 * M < m)
    (hBlo : ∀ b ∈ B, m + M ≤ b) (hBhi : ∀ b ∈ B, b < 2 * m)
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b < b' → b + M < b') :
    IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) := by
  sorry

/-- The arithmetic of the step: for `p ≥ 7M`, `√(2(p² - 1)) / 2 ≤ p - 2M`. -/
lemma sqrt_two_mul_le (p M : ℕ) (hp : 7 * M ≤ p) :
    √((2 * (p ^ 2 - 1) : ℕ) : ℝ) / 2 ≤ ((p - 2 * M : ℕ) : ℝ) := by
  sorry

/-- **The step.** A finite Sidon set `A ⊆ [1, M]` extends to a Sidon set `A' ⊆ [1, M']`,
`M < M'`, with `√M' / 2 ≤ |A'|`. -/
lemma extend (A : Finset ℕ) (M : ℕ) (hA : IsSidon (A : Set ℕ)) (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ A' : Finset ℕ, ∃ M' : ℕ, A ⊆ A' ∧ M < M' ∧ IsSidon (A' : Set ℕ) ∧
      (∀ a ∈ A', 1 ≤ a ∧ a ≤ M') ∧ √(M' : ℝ) / 2 ≤ A'.card := by
  sorry

/-- The ratios `|A ∩ [1, N]| / √N` of a Sidon set are at most `6`. -/
lemma sqrtPartialDensity_le (A : Set ℕ) (hA : IsSidon A) (N : ℕ) :
    Erdos329.sqrtPartialDensity A N ≤ 6 := by
  sorry

/-- **Iterating the step**: a Sidon set `A ⊆ ℕ` and arbitrarily large `N` with
`|A ∩ [1, N]| ≥ √N / 2`. -/
lemma exists_sidon_frequently :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / 2 ≤ Erdos329.sqrtPartialDensity A N := by
  sorry

theorem erdos_329_lower_bound :
    ∃ (A : Set ℕ), IsSidon A ∧ Erdos329.sidonUpperDensity A ≥ 1 / 2 := by
  obtain ⟨A, hA, hfreq⟩ := exists_sidon_frequently
  refine ⟨A, hA, ?_⟩
  unfold Erdos329.sidonUpperDensity
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    exact hfreq
  · exact Filter.isBoundedUnder_of ⟨6, fun N => sqrtPartialDensity_le A hA N⟩

/-- Same statement as upstream. -/
example : type_of% @Erdos329.erdos_329.variants.lower_bound := erdos_329_lower_bound

end Erdos329Lower
