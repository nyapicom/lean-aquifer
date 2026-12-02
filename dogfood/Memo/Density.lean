/-
Memo entries on natural density (Aquifer dogfooding, 2026-12).
From the proof of Erdős 50 `erdos_50_schoenberg` (dogfood/Erdos50Schoenberg.lean). Apache-2.0.
`Set.HasDensity` is formal-conjectures' definition (FormalConjecturesForMathlib).
-/
import Mathlib
import FormalConjecturesForMathlib.Data.Set.Density

open Filter Topology Finset

namespace AquiferMemo

/-- Natural density in terms of the counts `#{n < N : n ∈ S}`. -/
theorem ncard_inter_Iio (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    (S ∩ Set.Iio N).ncard = #{n ∈ range N | n ∈ S} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- `S.HasDensity α` unfolded: the proportion `(S ∩ [0, N)).ncard / N` tends to `α`. -/
theorem hasDensity_iff_tendsto {S : Set ℕ} {α : ℝ} :
    S.HasDensity α ↔ Tendsto (fun N : ℕ => ((S ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 α) := by
  simp [Set.HasDensity, Set.partialDensity]

/-- **Density of a periodic set.** A set of naturals that is periodic with period `M > 0` has
natural density equal to the proportion of `0, …, M - 1` that it contains. -/
theorem hasDensity_of_periodic {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hS : ∀ n, n ∈ S ↔ n + M ∈ S) :
    S.HasDensity ((S ∩ Set.Iio M).ncard / M) := by
  classical
  rw [hasDensity_iff_tendsto]
  simp only [ncard_inter_Iio]
  set c := #{n ∈ range M | n ∈ S} with hc
  have hadd : ∀ N, #{n ∈ range (M + N) | n ∈ S} = c + #{n ∈ range N | n ∈ S} := by
    intro N
    simp only [hc, card_filter]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [add_comm M x, ← hS x]
  have hqr : ∀ q r, #{n ∈ range (q * M + r) | n ∈ S} = q * c + #{n ∈ range r | n ∈ S} := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * M + r = M + (q * M + r) by ring, hadd, ih]; ring
  have hcM : c ≤ M := by simpa using card_filter_le (range M) (· ∈ S)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ N : ℕ, 0 < N →
      |(#{n ∈ range N | n ∈ S} : ℝ) / N - c / M| ≤ M / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < M ∧ N = q * M + r :=
      ⟨N / M, N % M, Nat.mod_lt _ hM, (Nat.div_add_mod' N M).symm⟩
    rw [hqr]
    set x := #{n ∈ range r | n ∈ S}
    have hxr : x ≤ r := by simpa using card_filter_le (range r) (· ∈ S)
    have h1 : (x : ℝ) ≤ r := by exact_mod_cast hxr
    have h2 : (r : ℝ) < M := by exact_mod_cast hr
    have h3 : (c : ℝ) ≤ M := by exact_mod_cast hcM
    have h4 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have heq : ((q * c + x : ℕ) : ℝ) / ((q * M + r : ℕ) : ℝ) - c / M =
        ((x : ℝ) * M - r * c) / (((q * M + r : ℕ) : ℝ) * M) := by
      rw [div_sub_div _ _ hN'.ne' hM'.ne']
      congr 1
      push_cast
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hN' hM'), div_le_div_iff₀ (mul_pos hN' hM') hN']
    have : |(x : ℝ) * M - r * c| ≤ M * M := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact key N hN

/-- **Density by approximation.** If for every `ε > 0` a set `A` of naturals differs, in the count
up to `N`, by at most `ε N` (for large `N`) from a set that has a natural density, then `A` has a
natural density. Use it to get a density from approximations by periodic (sieved) sets. -/
theorem hasDensity_of_forall_approx {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (B : Set ℕ) (β : ℝ), B.HasDensity β ∧ ∀ᶠ N : ℕ in atTop,
      |((A ∩ Set.Iio N).ncard : ℝ) - (B ∩ Set.Iio N).ncard| ≤ ε * N) :
    ∃ α, A.HasDensity α := by
  simp only [hasDensity_iff_tendsto] at h ⊢
  set a : ℕ → ℝ := fun N => ((A ∩ Set.Iio N).ncard : ℝ) / N with ha
  suffices hc : CauchySeq a from ⟨_, (cauchySeq_tendsto_of_complete hc).choose_spec⟩
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨B, β, hB, hAB⟩ := h (ε / 4) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hB (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hAB
  set N0 := max (max N1 N2) 1
  have close : ∀ n ≥ N0, |a n - β| < ε / 2 := by
    intro n hn
    have hn1 := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hn2 := hN2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hpos : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at hn1
    have hab : |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| ≤ ε / 4 := by
      simp only [ha]
      rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hn2
    calc |a n - β| ≤ |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| +
          |((B ∩ Set.Iio n).ncard : ℝ) / n - β| := abs_sub_le _ _ _
      _ < ε / 2 := by linarith
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := close n hn
  have h2 := close N0 le_rfl
  calc |a n - a N0| ≤ |a n - β| + |β - a N0| := abs_sub_le _ _ _
    _ = |a n - β| + |a N0 - β| := by rw [abs_sub_comm β]
    _ < ε := by linarith

/-! From the proof of Erdős 50 `erdos_50_singular` (dogfood/Erdos50Singular.lean). -/

/-- A natural density is unique. -/
theorem hasDensity_unique {S : Set ℕ} {α β : ℝ} (hα : S.HasDensity α) (hβ : S.HasDensity β) :
    α = β := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hα hβ
  exact tendsto_nhds_unique hα hβ

/-- **Dilation of a density.** If `S` has density `α` then `{p n : n ∈ S}` has density `α / p`. -/
theorem hasDensity_image_mul {S : Set ℕ} {α : ℝ} (hS : S.HasDensity α) {p : ℕ} (hp : 0 < p) :
    ((p * ·) '' S).HasDensity (α / p) := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS ⊢
  set M : ℕ → ℕ := fun N => (N + p - 1) / p with hM
  have hiff : ∀ N n, p * n < N ↔ n < M N := by
    intro N n
    show p * n < N ↔ n + 1 ≤ (N + p - 1) / p
    rw [Nat.le_div_iff_mul_le hp, add_mul, one_mul, mul_comm]
    omega
  have hcard : ∀ N, ((p * ·) '' S ∩ Set.Iio N).ncard = (S ∩ Set.Iio (M N)).ncard := by
    intro N
    have : (p * ·) '' S ∩ Set.Iio N = (p * ·) '' (S ∩ Set.Iio (M N)) := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, h⟩
        exact ⟨n, ⟨hn, (hiff N n).1 h⟩, rfl⟩
      · rintro ⟨n, ⟨hn, h⟩, rfl⟩
        exact ⟨⟨n, hn, rfl⟩, (hiff N n).2 h⟩
    rw [this, Set.ncard_image_of_injective _ (mul_right_injective₀ hp.ne')]
  have hMt : Tendsto M atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (Nat.tendsto_div_const_atTop hp.ne')
    exact Nat.div_le_div_right (by omega)
  have hratio : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 (1 / p)) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hA : ∀ N, p * M N ≤ N + p - 1 := fun N => Nat.mul_div_le _ _
    have hB : ∀ N, N + p - 1 < p * (M N + 1) := fun N => by
      have := Nat.lt_mul_div_succ (N + p - 1) hp
      simpa [hM] using this
    have hlo : ∀ N : ℕ, 0 < N → 1 / (p : ℝ) - 1 / N ≤ (M N : ℝ) / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : N ≤ p * M N := by have := hB N; rw [mul_add, mul_one] at this; omega
      have h1' : (N : ℝ) ≤ p * M N := by exact_mod_cast h1
      rw [div_sub_div _ _ hp'.ne' hN'.ne', div_le_div_iff₀ (by positivity) hN']
      nlinarith
    have hhi : ∀ N : ℕ, 0 < N → (M N : ℝ) / N ≤ 1 / (p : ℝ) + 1 / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : p * M N ≤ N + p := by have := hA N; omega
      have h1' : (p : ℝ) * M N ≤ N + p := by exact_mod_cast h1
      rw [div_add_div _ _ hp'.ne' hN'.ne', div_le_div_iff₀ hN' (by positivity)]
      nlinarith
    have h0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.const_sub (1 / (p : ℝ)))
      (by simpa using h0.const_add (1 / (p : ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN using by simpa [one_div] using hlo N hN
    · filter_upwards [eventually_gt_atTop 0] with N hN using by simpa [one_div] using hhi N hN
  have := (hS.comp hMt).mul hratio
  rw [mul_one_div] at this
  refine this.congr' ?_
  filter_upwards [hMt.eventually_gt_atTop 0, eventually_gt_atTop 0] with N hN hN'
  simp only [Function.comp, hcard]
  have : (M N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- Natural densities add over disjoint unions. -/
theorem hasDensity_union {S T : Set ℕ} {α β : ℝ} (hS : S.HasDensity α) (hT : T.HasDensity β)
    (hST : Disjoint S T) : (S ∪ T).HasDensity (α + β) := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS hT ⊢
  refine (hS.add hT).congr fun N => ?_
  rw [Set.union_inter_distrib_right, Set.ncard_union_eq
    (hST.mono Set.inter_subset_left Set.inter_subset_left)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
    ((Set.finite_Iio N).subset Set.inter_subset_right)]
  push_cast
  ring

/-- Natural densities add over finite disjoint unions. -/
theorem hasDensity_biUnion {ι : Type*} (I : Finset ι) {S : ι → Set ℕ} {α : ι → ℝ}
    (h : ∀ i ∈ I, (S i).HasDensity (α i)) (hd : (I : Set ι).PairwiseDisjoint S) :
    (⋃ i ∈ I, S i).HasDensity (∑ i ∈ I, α i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Set.HasDensity.empty
  | insert j I hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    refine hasDensity_union (h j (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)) (hd.subset (by simp))) ?_
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun e => hj (e ▸ hi))

end AquiferMemo
