import FormalConjectures.ErdosProblems.«864»
import AquiferMemo.Sidon
import AquiferMemo.SidonSumset

/-!
次: Section 1 の 3 補題（`erdosFreud_subset_and_card`, `erdosFreud_hasAtMostOneRepeatedSum`,
`eventually_erdosFreud_card_lower_bound`）を証明し、Finish（`memo-mover` + `memo_sync.py` + `verify L1`）を完了する。

Erdős 864 `variants.lower_bound`: Erdős–Freud [ErFr91] [Er92c] lower bound
`|A| ≥ (1 - ε) * (2 / √3) * √N` for `A ⊆ {1, …, N}` with at most one repeated sum.

Proof sketch (using `AquiferMemo.Sidon` and `AquiferMemo.SidonSumset`):
1. For each `N`, pick a maximum-cardinality Sidon subset `B ⊆ Finset.Icc 1 (N / 3)` via
   `AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard`, and set
   `A := B ∪ B.image (fun b => N - b)`.
2. Since `1 ≤ b ≤ N / 3 < N - N / 3 ≤ N - b'` for `b, b' ∈ B`, the sets `B` and
   `C := B.image (fun b => N - b)` are disjoint subsets of `Finset.Icc 1 N` of equal
   cardinality, so `A ⊆ Finset.Icc 1 N` and `A.card = 2 * B.card`.
3. Writing `N = 3 * q + r` (`0 ≤ r ≤ 2`), the three sum regions satisfy
   `B + B ≤ 2 * q`, `2 * q < B + C < 2 * (N - q)`, and `2 * (N - q) ≤ C + C`.
   Hence any two distinct ordered pairs `(x₁, y₁), (x₂, y₂)` in `sumRepresentations A n`
   must fall in the same region. Both `B` and `C` (by `AquiferMemo.isSidon_image_const_sub`)
   are Sidon, ruling out `(B, B)` and `(C, C)`. In `(B, C)`, `x₁ + (N - b₁) = x₂ + (N - b₂)`
   gives `x₁ + b₂ = x₂ + b₁`, so Sidonness of `B` forces `x₁ = b₁`, hence `n = N`.
   Thus at most one sum (`N`) has more than one representation: `HasAtMostOneRepeatedSum A`.
4. By `AquiferMemo.eventually_le_maxSidonSubsetCard_Icc` applied to `M = N / 3` with
   `δ = ε / 2` (for `ε < 1`; trivial for `ε ≥ 1`), eventually
   `(1 - ε) * (2 / √3) * √N ≤ 2 * (1 - δ) * √(N / 3) ≤ 2 * h(N / 3) = A.card`.
-/

open Filter

namespace Erdos864Lower

/- ### Section 1: Erdős–Freud reflected Sidon construction and lower bound -/

/-- For `B ⊆ Finset.Icc 1 (N / 3)`, the Erdős–Freud union `A = B ∪ (N - B)` satisfies
`A ⊆ Finset.Icc 1 N` and `A.card = 2 * B.card`. -/
lemma erdosFreud_subset_and_card {N : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.Icc 1 (N / 3)) :
    let A := B ∪ B.image (fun b => N - b)
    A ⊆ Finset.Icc 1 N ∧ A.card = 2 * B.card := by
  sorry

/-- For a Sidon set `B ⊆ Finset.Icc 1 (N / 3)`, the Erdős–Freud union `B ∪ (N - B)` has at most
one repeated sum (only `N` can have more than one representation `a + b` with `a ≤ b`). -/
lemma erdosFreud_hasAtMostOneRepeatedSum {N : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.Icc 1 (N / 3)) (hB_sid : IsSidon (B : Set ℕ)) :
    Erdos864.HasAtMostOneRepeatedSum (B ∪ B.image (fun b => N - b)) := by
  sorry

/-- Asymptotic cardinality bound: for any `ε > 0`, eventually
`(1 - ε) * (2 / √3) * √N ≤ 2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard`. -/
lemma eventually_erdosFreud_card_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤
        2 * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) := by
  sorry

/-- Erdős–Freud lower bound for Erdős Problem 864: for every `ε > 0` and all sufficiently large
`N`, there exists `A ⊆ {1, …, N}` with at most one repeated sum and
`|A| ≥ (1 - ε) * (2 / √3) * √N`. -/
theorem erdos_864_variants_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ A ⊆ Finset.Icc 1 N, Erdos864.HasAtMostOneRepeatedSum A ∧
        (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤ (A.card : ℝ) := by
  intro ε hε
  filter_upwards [eventually_erdosFreud_card_lower_bound hε] with N hN
  obtain ⟨B, hB_sub, hB_sid, hB_card⟩ :=
    AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N / 3))
  obtain ⟨hA_sub, hA_card⟩ := erdosFreud_subset_and_card hB_sub
  refine ⟨B ∪ B.image (fun b => N - b), hA_sub,
    erdosFreud_hasAtMostOneRepeatedSum hB_sub hB_sid, ?_⟩
  have hcard : ((B ∪ B.image (fun b => N - b)).card : ℝ) =
      2 * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) := by
    rw [hA_card, hB_card]
    push_cast
    rfl
  linarith

end Erdos864Lower
