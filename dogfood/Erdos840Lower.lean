/-
次: Work 節 1（`dogfood/Erdos840Lower.lean` の 5 つの `sorry` 補題を証明 → Finish メモ移動・verify L1）。
-/
import FormalConjectures.ErdosProblems.«840»
import AquiferMemo.Sidon

/-!
Erdős 840 `variants.erdos_freud_lower`: Erdős–Freud [ErFr91] lower bound
`IsQuasiSidonConstant (2 / Real.sqrt 3)`.

Proof sketch (using `AquiferMemo.Sidon`):
1. For each `N`, pick a maximum-cardinality Sidon subset `B N ⊆ Finset.Icc 1 (N / 3)` via
   `AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard`, and set
   `A N := B N ∪ (B N).image (fun b => N - b)`.
2. Since `b ≤ N / 3 < N - N / 3 ≤ N - b'` for `b, b' ∈ B N`, `B N` and its reflection `C N`
   are disjoint subsets of `Finset.Icc 1 N` of equal cardinality, so `A N ⊆ Finset.Icc 1 N`
   and `#(A N) = 2 * #(B N)`.
3. Moreover, the three sumsets `B + B ⊆ [2, 2M]`, `B + C ⊆ [N - M + 1, N + M - 1]`, and
   `C + C ⊆ [2N - 2M, 2N - 2]` (with `M = N / 3`, `3M ≤ N`) are pairwise disjoint. Because `B`
   is Sidon, `#(B + B) = #(C + C) = (#B + 1).choose 2` and `#(B + C) = #B * (#B - 1) + 1`
   (when `B.Nonempty`), giving `#(A N + A N) = 2 * (#(B N)) ^ 2 + 1`.
4. By `AquiferMemo.maxSidonSubsetCard_Icc_isEquivalent_sqrt` composed with `N ↦ N / 3`,
   `#(B N) ~ √(N / 3) ~ (1 / √3) * √N`, hence `#(A N) = 2 * #(B N) ~ (2 / √3) * √N` and
   `#(B N) → ∞`.
5. Finally, as `k → ∞`, `(2 * k ^ 2 + 1 : ℝ) ~ ((2 * k).choose 2 : ℝ)` since
   `(2 * k).choose 2 = 2 * k ^ 2 - k`, yielding `#(A N + A N) ~ (#(A N)).choose 2`.
-/

open Filter Asymptotics
open scoped Pointwise

namespace Erdos840Lower

/- ### Section 1: Sumset counts for the reflected Sidon construction and asymptotics -/

/-- For a finite Sidon set `B : Finset ℕ`, the sumset `B + B` has exact cardinality
`(B.card + 1).choose 2`. -/
lemma card_add_self_of_isSidon {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) :
    (B + B).card = (B.card + 1).choose 2 := by
  sorry

/-- For a nonempty finite Sidon set `B : Finset ℕ` bounded above by `N`, the sumset of `B`
with its reflection `C = B.image (fun b => N - b)` has exact cardinality
`B.card * (B.card - 1) + 1` (one repeated sum `N` from diagonal pairs `b + (N - b)`, plus
`B.card * (B.card - 1)` distinct off-diagonal sums). -/
lemma card_add_reflect_of_isSidon {B : Finset ℕ} {N : ℕ}
    (hB : IsSidon (B : Set ℕ)) (hB_ne : B.Nonempty) (hB_le : ∀ b ∈ B, b ≤ N) :
    (B + B.image (fun b => N - b)).card = B.card * (B.card - 1) + 1 := by
  sorry

/-- Combinatorial properties of the Erdős–Freud reflected Sidon set `A = B ∪ (N - B)` when
`B ⊆ Finset.Icc 1 (N / 3)` is a Sidon set: `A ⊆ Finset.Icc 1 N`, `A.card = 2 * B.card`, and
(when `B` is nonempty) `(A + A).card = 2 * B.card ^ 2 + 1`. -/
lemma erdosFreud_union_props {N : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.Icc 1 (N / 3)) (hB_sid : IsSidon (B : Set ℕ)) :
    let A := B ∪ B.image (fun b => N - b)
    A ⊆ Finset.Icc 1 N ∧ A.card = 2 * B.card ∧ (B.Nonempty → (A + A).card = 2 * B.card ^ 2 + 1) := by
  sorry

/-- Asymptotic equivalence `2 * h(⌊N/3⌋) ~ (2 / √3) * √N`, deduced from
`AquiferMemo.maxSidonSubsetCard_Icc_isEquivalent_sqrt`. -/
lemma two_mul_maxSidonSubsetCard_div_three_isEquivalent :
    (fun N : ℕ => ((2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) := by
  sorry

/-- For any sequence `k : ℕ → ℕ` diverging to `∞`, `2 * k(N)² + 1 ~ (2 * k(N)).choose 2`. -/
lemma two_sq_add_one_isEquivalent_choose_two {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    (fun N : ℕ => ((2 * (k N) ^ 2 + 1 : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (((2 * k N).choose 2 : ℕ) : ℝ)) := by
  sorry

/-- **Erdős–Freud lower bound** (Erdős Problem 840 `variants.erdos_freud_lower`):
`2 / √3` is a quasi-Sidon constant. -/
theorem erdos_840_erdos_freud_lower : Erdos840.IsQuasiSidonConstant (2 / Real.sqrt 3) := by
  choose B hB_sub hB_sid hB_card using fun N : ℕ =>
    AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N / 3))
  let A : ℕ → Finset ℕ := fun N => B N ∪ (B N).image (fun b => N - b)
  have hprops : ∀ N, A N ⊆ Finset.Icc 1 N ∧ (A N).card = 2 * (B N).card ∧
      ((B N).Nonempty → (A N + A N).card = 2 * (B N).card ^ 2 + 1) :=
    fun N => erdosFreud_union_props (hB_sub N) (hB_sid N)
  refine ⟨A, fun N => (hprops N).1, ?_, ?_⟩
  · have hA_eq : (fun N : ℕ => ((A N).card : ℝ)) =
        fun N : ℕ => ((2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℕ) : ℝ) := by
      funext N
      rw [(hprops N).2.1, hB_card N]
    rw [hA_eq]
    exact two_mul_maxSidonSubsetCard_div_three_isEquivalent
  · have hk_tendsto : Tendsto (fun N : ℕ => (B N).card) atTop atTop := by
      have h2B_equiv : (fun N : ℕ => ((2 * (B N).card : ℕ) : ℝ)) ~[atTop]
          (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) := by
        simpa only [hB_card] using two_mul_maxSidonSubsetCard_div_three_isEquivalent
      have h_rhs : Tendsto (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) atTop atTop := by
        have hpos : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
        exact Filter.Tendsto.const_mul_atTop hpos
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2B_nat : Tendsto (fun N : ℕ => 2 * (B N).card) atTop atTop :=
        tendsto_natCast_atTop_iff.mp (h2B_equiv.tendsto_atTop_iff.mpr h_rhs)
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [h2B_nat.eventually_ge_atTop (2 * b)] with N hN
      omega
    have h_ev : (fun N : ℕ => ((A N + A N).card : ℝ)) =ᶠ[atTop]
        (fun N : ℕ => ((2 * (B N).card ^ 2 + 1 : ℕ) : ℝ)) := by
      filter_upwards [hk_tendsto.eventually_ge_atTop 1] with N hN
      have hne : (B N).Nonempty := Finset.card_pos.mp (by omega)
      rw [(hprops N).2.2 hne]
    have h_choose : (fun N : ℕ => (((A N).card).choose 2 : ℝ)) =
        (fun N : ℕ => (((2 * (B N).card).choose 2 : ℕ) : ℝ)) := by
      funext N
      rw [(hprops N).2.1]
    rw [h_choose]
    exact (two_sq_add_one_isEquivalent_choose_two hk_tendsto).congr_left h_ev.symm

end Erdos840Lower
