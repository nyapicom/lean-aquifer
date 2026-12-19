import FormalConjectures.ErdosProblems.«329»
import AquiferMemo.Sidon

/-!
次: `dogfood/Erdos329Kruckeberg.lean` の 2 節（Section 1: `sidon_card_Ioc_le`・`ratio_upper_case1`・
`ratio_upper_case2`・`ratio_lower`、Section 2: `extend_kruckeberg`・`exists_sidon_kruckeberg_bounds`）を
`lean-worker` (`Model="flash"`) で埋めて Finish へ進める。

Erdős 329 `variants.kruckeberg_1961` (Krückeberg 1961): there exists an infinite Sidon set
`A ⊆ ℕ` with `sidonUpperDensity A = limsup |A ∩ [1, N]| / √N = 1 / √2`.

Proof sketch (iterated sparse-scale Bose–Chowla blocks + Lindström upper bound on each block,
reusing `AquiferMemo.Sidon`):
1. Shifted Lindström bound (`sidon_card_Ioc_le`): for any Sidon set `A ⊆ ℕ` and `m, x : ℕ`,
   shifting `A ∩ (m, m + x]` down by `m` gives a Sidon subset of `[1, x]`
   (`AquiferMemo.isSidon_image_sub`, `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`), so
   `|A ∩ (m, m + x]| ≤ √x + x^(1/4) + 1`.
2. Step (`extend_kruckeberg`): given a finite Sidon set `A ⊆ [1, M]` (`1 ≤ M`) and scale index `k`,
   choose a prime `p ≥ (k + 8)^2 + (k + 8) * (M + 1) + 1`, set `m = p^2 - 1` and `M' = 2m`.
   Take a Bose–Chowla set `S ⊆ [0, m)` of size `p` (`AquiferMemo.exists_sidon_card_prime`),
   shift to `B = S + m ⊆ [m, 2m)` (`AquiferMemo.isSidon_image_add`), and drop elements `< m + M`
   (at most `M`) and elements with a neighbor within `M` above (`AquiferMemo.sidon_card_close_le`,
   at most `M`). The remaining `B'` has `p - 2M ≤ |B'| ≤ p`, and `A' = A ∪ B'` is Sidon
   (`AquiferMemo.isSidon_union_far`) with no elements in `(M, m + M)` and `p - 2M ≤ |A'| ≤ M + p`.
3. Iteration (`exists_sidon_kruckeberg_bounds`): start from `A₀ = ∅, M₀ = 1` and iterate step `k`
   to get `(A_k, M_k)` with `A = ⋃ k, A_k` Sidon (`AquiferMemo.isSidon_iUnion`) and
   `A ∩ [1, M_k] = A_k`. For `M_k < N ≤ M_{k+1} = 2m`:
   - If `N ≤ m`, `A ∩ [1, N] ⊆ A_k`, so `|A ∩ [1, N]| / √N ≤ (M_{k-1} + p_{k-1}) / √(2(p_{k-1}^2 - 1)) ≤ 1/√2 + 1/(k+7)`.
   - If `m < N = m + x` (`x ≤ m`), splitting at `m` and applying `sidon_card_Ioc_le` gives
     `|A ∩ [1, N]| / √N ≤ (M_k + √x + x^(1/4) + 1) / √(m + x) ≤ 1/√2 + 3/(k+8)`.
   - At `N = M_{k+1}`, `|A ∩ [1, M_{k+1}]| / √M_{k+1} ≥ (p_k - 2M_k) / √(2(p_k^2 - 1)) ≥ 1/√2 - 2/(k+8)`.
4. Conclude `sidonUpperDensity A = 1 / √2` by `Filter.limsup_le_of_le` and
   `Filter.le_limsup_of_frequently_le` (bounded above by `3` via
   `AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three`).
-/

open Filter

namespace Erdos329Kruckeberg

/- ### Section 1: Shifted Lindström bound and asymptotic ratio inequalities -/

/-- Shifted Lindström bound on `(m, m + x]`: any Sidon set `A ⊆ ℕ` satisfies
`|A ∩ (m, m + x]| ≤ √x + x^(1/4) + 1`. -/
lemma sidon_card_Ioc_le {A : Set ℕ} (hA : IsSidon A) (m x : ℕ) :
    ((A ∩ Set.Ioc m (m + x)).ncard : ℝ) ≤ √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  sorry

/-- Upper ratio bound for the gap phase (`M_k < N ≤ m_{k+1}`):
`(M + p) / √(2(p^2 - 1)) ≤ 1/√2 + 1/(k + 8)`. -/
lemma ratio_upper_case1 {k M p : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) :
    ((M + p : ℕ) : ℝ) / √((2 * (p ^ 2 - 1) : ℕ) : ℝ) ≤ 1 / √2 + 1 / (k + 8 : ℝ) := by
  sorry

/-- Upper ratio bound inside the new block (`m < N = m + x ≤ 2m`):
`(M + √x + x^(1/4) + 1) / √(m + x) ≤ 1/√2 + 3/(k + 8)`. -/
lemma ratio_upper_case2 {k M p x : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) (hx : x ≤ p ^ 2 - 1) :
    ((M : ℝ) + √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1) / √(((p ^ 2 - 1) + x : ℕ) : ℝ) ≤
      1 / √2 + 3 / (k + 8 : ℝ) := by
  sorry

/-- Lower ratio bound at the end of a block (`N = 2(p^2 - 1)`):
`1/√2 - 2/(k + 8) ≤ (p - 2M) / √(2(p^2 - 1))`. -/
lemma ratio_lower {k M p : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) :
    1 / √2 - 2 / (k + 8 : ℝ) ≤ ((p - 2 * M : ℕ) : ℝ) / √((2 * (p ^ 2 - 1) : ℕ) : ℝ) := by
  sorry

/- ### Section 2: Inductive block construction and density bounds -/

/-- One block-extension step: a finite Sidon set `A ⊆ [1, M]` (`1 ≤ M`) extends to a Sidon set
`A' ⊆ [1, 2(p^2 - 1)]` with prime `p ≥ (k + 8)^2 + (k + 8) * (M + 1) + 1`, no elements in
`(M, p^2 - 1 + M)`, and `p - 2M ≤ |A'| ≤ M + p`. -/
lemma extend_kruckeberg (k : ℕ) (A : Finset ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hA : IsSidon (A : Set ℕ)) (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ (A' : Finset ℕ) (p : ℕ),
      (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p ∧
      A ⊆ A' ∧
      IsSidon (A' : Set ℕ) ∧
      (∀ a ∈ A', 1 ≤ a ∧ a ≤ 2 * (p ^ 2 - 1)) ∧
      (∀ a ∈ A', a ≤ M → a ∈ A) ∧
      (∀ a ∈ A', a ≤ M ∨ p ^ 2 - 1 + M ≤ a) ∧
      A'.card ≤ M + p ∧
      p - 2 * M ≤ A'.card := by
  sorry

/-- Iterating `extend_kruckeberg` yields an infinite Sidon set `A ⊆ ℕ` whose partial ratios
`|A ∩ [1, N]| / √N` are eventually `≤ 1/√2 + ε` and frequently `≥ 1/√2 - ε` for every `ε > 0`. -/
lemma exists_sidon_kruckeberg_bounds :
    ∃ A : Set ℕ, IsSidon A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Erdos329.sqrtPartialDensity A N ≤ 1 / √2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / √2 - ε ≤ Erdos329.sqrtPartialDensity A N) := by
  sorry

/- ### Main theorem -/

theorem erdos_329_kruckeberg_1961 :
    ∃ (A : Set ℕ), IsSidon A ∧ Erdos329.sidonUpperDensity A = 1 / Real.sqrt 2 := by
  obtain ⟨A, hA, hup, hlo⟩ := exists_sidon_kruckeberg_bounds
  refine ⟨A, hA, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    unfold Erdos329.sidonUpperDensity
    refine Filter.limsup_le_of_le ?_ (hup ε hε)
    refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun N => ?_
    unfold Erdos329.sqrtPartialDensity
    positivity
  · refine le_of_forall_pos_sub_le fun ε hε => ?_
    unfold Erdos329.sidonUpperDensity
    refine Filter.le_limsup_of_frequently_le ?_ ?_
    · rw [Filter.frequently_atTop]
      exact hlo ε hε
    · refine Filter.isBoundedUnder_of ⟨3, fun N => ?_⟩
      unfold Erdos329.sqrtPartialDensity
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three A hA N hN

/-- Same statement as upstream. -/
example : type_of% @Erdos329.erdos_329.variants.kruckeberg_1961 := erdos_329_kruckeberg_1961

end Erdos329Kruckeberg
