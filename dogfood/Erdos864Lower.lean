import FormalConjectures.ErdosProblems.«864»
import AquiferMemo.Sidon
import AquiferMemo.SidonSumset

/-!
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

/-- For a Sidon set `B ⊆ Finset.Icc 1 (N / 3)`, the Erdős–Freud union `B ∪ (N - B)` has at most
one repeated sum (only `N` can have more than one representation `a + b` with `a ≤ b`). -/
lemma erdosFreud_hasAtMostOneRepeatedSum {N : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.Icc 1 (N / 3)) (hB_sid : IsSidon (B : Set ℕ)) :
    Erdos864.HasAtMostOneRepeatedSum (B ∪ B.image (fun b => N - b)) := by
  have hq : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
  have hB_bound : ∀ b ∈ B, 1 ≤ b ∧ 3 * b ≤ N := fun b hb => by
    have hb' := Finset.mem_Icc.mp (hB_sub hb)
    omega
  have h_eq_N : ∀ n : ℕ,
      1 < (Erdos864.sumRepresentations (B ∪ B.image (fun b => N - b)) n).card → n = N := by
    intro n hn
    obtain ⟨p, hp, q, hq_mem, hpq⟩ := Finset.one_lt_card.1 hn
    simp only [Erdos864.sumRepresentations, Finset.mem_filter, Finset.mem_product] at hp hq_mem
    obtain ⟨⟨hp1, hp2⟩, hp_le, hp_sum⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hq_le, hq_sum⟩ := hq_mem
    rcases AquiferMemo.sum_eq_const_or_eq_of_union_reflect_of_isSidon hB_bound hB_sid
        hp1 hp2 hq1 hq2 (by omega) with hN | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · exact False.elim (hpq (Prod.ext h1 h2))
    · exact False.elim (hpq (Prod.ext (by omega) (by omega)))
  intro n m hn hm
  rw [h_eq_N n hn, h_eq_N m hm]

/-- Asymptotic cardinality bound: for any `ε > 0`, eventually
`(1 - ε) * (2 / √3) * √N ≤ 2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard`. -/
lemma eventually_erdosFreud_card_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤
        2 * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun N => ?_
    have h_lhs : (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) (by positivity))
        (Real.sqrt_nonneg _)
    have h_rhs : 0 ≤ 2 * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) := by positivity
    linarith
  · have hε1 : ε < 1 := lt_of_not_ge hε1
    have h_tendsto : Filter.Tendsto (fun N : ℕ => N / 3) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨3 * b, fun n hn => by omega⟩
    have h_sidon : ∀ᶠ N : ℕ in atTop,
        (1 - ε / 2) * Real.sqrt ((N / 3 : ℕ) : ℝ) ≤
          ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) :=
      h_tendsto.eventually (AquiferMemo.eventually_le_maxSidonSubsetCard_Icc (by linarith))
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (8 / ε)
    have h_large : ∀ᶠ N : ℕ in atTop, N₀ ≤ N := eventually_ge_atTop N₀
    filter_upwards [h_sidon, h_large] with N hN_sid hN_ge
    have hN_real : 8 / ε ≤ (N : ℝ) := le_trans hN₀ (Nat.cast_le.mpr hN_ge)
    have hεN : 8 ≤ ε * (N : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp hN_real
    have hdiv_nat : N ≤ 3 * (N / 3) + 2 := by
      have h1 := Nat.div_add_mod N 3
      have h2 := Nat.mod_lt N (by decide : 0 < 3)
      omega
    have hdiv : (N : ℝ) ≤ ((3 * (N / 3) : ℕ) : ℝ) + 2 := by exact_mod_cast hdiv_nat
    have h_prod : 2 ≤ ε * (1 - 3 * ε / 4) * (N : ℝ) := by nlinarith
    have h_sq_ineq : (1 - ε) ^ 2 * (N : ℝ) ≤
        (1 - ε / 2) ^ 2 * ((3 * (N / 3) : ℕ) : ℝ) := by
      have h1 : (1 - ε / 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (1 - ε / 2)]
    have h_sqrt_ineq : (1 - ε) * Real.sqrt (N : ℝ) ≤
        (1 - ε / 2) * Real.sqrt ((3 * (N / 3) : ℕ) : ℝ) := by
      have h12 : 0 ≤ 1 - ε / 2 := by linarith
      rw [← Real.sqrt_sq h12, ← Real.sqrt_mul (sq_nonneg _)]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact h_sq_ineq
    have h_mul : (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤
        2 * ((1 - ε / 2) * Real.sqrt ((N / 3 : ℕ) : ℝ)) := by
      rw [show (1 - ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) =
          2 * ((1 - ε) * Real.sqrt (N : ℝ)) / Real.sqrt 3 by ring]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h_sq_eq : 2 * ((1 - ε / 2) * Real.sqrt ((N / 3 : ℕ) : ℝ)) * Real.sqrt 3 =
          2 * ((1 - ε / 2) * Real.sqrt ((3 * (N / 3) : ℕ) : ℝ)) := by
        push_cast
        rw [Real.sqrt_mul (by norm_num) ((N / 3 : ℕ) : ℝ)]
        ring
      rw [h_sq_eq]
      linarith
    linarith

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
  have hq : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
  obtain ⟨hA_sub, hA_card⟩ := AquiferMemo.union_reflect_subset_Icc_and_card (N := N) fun b hb => by
    have hb' := Finset.mem_Icc.mp (hB_sub hb)
    omega
  refine ⟨B ∪ B.image (fun b => N - b), hA_sub,
    erdosFreud_hasAtMostOneRepeatedSum hB_sub hB_sid, ?_⟩
  have hcard : ((B ∪ B.image (fun b => N - b)).card : ℝ) =
      2 * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ) := by
    rw [hA_card, hB_card]
    push_cast
    rfl
  linarith

end Erdos864Lower
