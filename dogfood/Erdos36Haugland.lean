/-
Statements from formal-conjectures (FormalConjectures/ErdosProblems/36.lean, Apache-2.0):
`minimum_overlap.variants.upper.haugland_1996`, `haugland_2022` and `erdos_36.variants.exists`.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12 (log: dogfood/log/2026-12-02-erdos36-haugland.md).
-/
import FormalConjectures.ErdosProblems.«36»
import AquiferMemo.Overlap

/-
Proof sketch. A rational step function: heights a_i / D (0 ≤ a_i ≤ D, 2 Σ a = N D) on N cells.
T_s = Σ_i a_i (D - a_{i-s}); V = max_{|s| < N} T_s. Claim: limsup M(n)/n ≤ 2V/(N D²).
1. Bernoulli layer (finite sums): independent coordinates z_i ∈ {0,1} with P(z_i = 1) = p_i.
   E[Π g_i(z_i)] = Π E g_i; functions of disjoint coordinate sets are independent; some z has
   f z ≤ E f; a sum of k independent centred terms bounded by 1 has E (Σ)^4 ≤ 3k².
2. Rounding: for p : Fin m → [0,1] and a lag d ≠ 0, err_d(z) = Σ_j (z_j (1 - z_{j-d}) - p_j (1 - p_{j-d})).
   Splitting j by the parity of ⌊j/|d|⌋ gives two independent sums: E err_d^4 ≤ 8·2·3m² ≤ 48 m².
   Also E (Σ z - Σ p)^4 ≤ 3m². Summing over the < 2m lags: some z has every error ≤ (100 m³)^{1/4}.
3. Balance |A| = n by moving ≤ (100 m³)^{1/4} points (each move changes each overlap by ≤ 1).
4. Cells of size k (n = N k / 2): the fractional overlap at d = k s + r is ((k - r) T_s + r T_{s+1}) / D² ≤ k V / D².
5. So M(n)/n ≤ 2V/(ND²) + O(n^{-1/4}) along n = N k / 2, and limsup ≤ inf (memo) gives the claim.
6. Certificate: 95 cells, D = 10⁶ (AlphaEvolve's step function rounded): 2V/(ND²) = 0.3809230872…
-/

namespace Erdos36HauglandDogfood

open Finset AquiferMemo



/-! ### The certificate and the three statements

The general steps (Bernoulli layer, rounding, balancing, step functions, the limsup bound,
list computation of `T s`) are memo entries: `AquiferMemo.Bernoulli` and `AquiferMemo.Overlap`. -/

section Certificate

open Erdos36 AquiferMemo Filter
open scoped Topology

/-- AlphaEvolve's 95-step function for the minimum overlap problem (google-deepmind/
alphaevolve_results, B.5), with heights rounded to multiples of `10⁻⁶` keeping the total. -/
def certList : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 506074, 632047, 679333, 888194, 889215, 678231, 0, 94764, 14393, 423932, 598073, 803910, 683099, 314749, 404059, 858444, 796503, 590433, 410562, 270933, 613384, 709502, 580574, 803538, 715264, 822611, 808434, 683534, 645719, 889418, 943390, 841537, 794505, 941943, 962223, 961271, 992409, 961271, 962223, 941943, 794505, 841537, 943390, 889418, 645719, 683534, 808434, 822611, 715264, 803538, 580574, 709502, 613384, 270933, 410562, 590433, 796503, 858444, 404059, 314749, 683099, 803910, 598074, 423932, 14393, 94764, 0, 678231, 889215, 888194, 679333, 632047, 506074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma certList_length : certList.length = 95 := by decide +kernel

lemma certList_le : ∀ x ∈ certList, x ≤ 1000000 := by decide +kernel

lemma certList_sum : 2 * certList.sum = 95 * 1000000 := by decide +kernel

/-- Every cell-shift overlap of the certificate is at most `V = 18093846644769`. -/
lemma certList_zip : ∀ s : Fin 95,
    (List.zipWith (fun x y => x * (1000000 - y)) (certList.drop s) certList).sum ≤ 18093846644769 ∧
    (List.zipWith (fun x y => x * (1000000 - y)) certList (certList.drop s)).sum ≤ 18093846644769 := by
  decide +kernel

lemma sum_fin_getD (L : List ℕ) : ∑ i : Fin L.length, L.getD i 0 = L.sum := by
  have : ∀ i : Fin L.length, L.getD i 0 = L.get i := fun i => by
    simp [List.getD_eq_getElem?_getD]
  simp only [this]
  rw [← List.sum_ofFn, List.ofFn_get]

lemma certT (s : ℤ) :
    stepT 1000000 (fun i : Fin certList.length => certList.getD i 0) s ≤ 18093846644769 := by
  have hL := certList_le
  by_cases hbig : (certList.length : ℤ) ≤ |s|
  · simp [stepT, lagPairs_eq_empty hbig]
  · push_neg at hbig
    rw [certList_length] at hbig
    rcases le_or_gt 0 s with hs | hs
    · lift s to ℕ using hs
      have ht : s < 95 := by rw [abs_of_nonneg (by positivity)] at hbig; exact_mod_cast hbig
      rw [stepT_natCast certList 1000000 hL s]
      exact_mod_cast (certList_zip ⟨s, ht⟩).1
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = -(t : ℤ) := ⟨s.natAbs, by omega⟩
      have ht : t < 95 := by
        rw [abs_neg, abs_of_nonneg (by positivity)] at hbig; exact_mod_cast hbig
      rw [stepT_neg_natCast certList 1000000 hL t]
      exact_mod_cast (certList_zip ⟨t, ht⟩).2

/-- **`limsup M(n)/n ≤ 0.38092308726…`** from AlphaEvolve's step function (rounded). -/
theorem limsup_le_cert :
    atTop.limsup MinOverlapQuotient ≤ 2 * 18093846644769 / (95 * (1000000 : ℝ) ^ 2) := by
  have h := limsup_minOverlapQuotient_le_step (N := certList.length) (D := 1000000)
    (by rw [certList_length]; norm_num) (by norm_num) (fun i => certList.getD i 0)
    (fun i => list_getD_le certList 1000000 certList_le i)
    (by rw [sum_fin_getD, certList_sum, certList_length]) (V := 18093846644769) certT (by norm_num)
  rwa [certList_length] at h

theorem haugland_1996 : atTop.limsup MinOverlapQuotient ≤ 0.38200298812318988 :=
  limsup_le_cert.trans (by norm_num)

theorem haugland_2022 : atTop.limsup MinOverlapQuotient ≤ 0.3809268534330870 :=
  limsup_le_cert.trans (by norm_num)

/-- `M(n)/n` is bounded: `0 ≤ M(n)/n ≤ M 0 + 2`. -/
lemma minOverlapQuotient_mem (n : ℕ) : 0 ≤ MinOverlapQuotient n ∧ MinOverlapQuotient n ≤ M 0 + 2 := by
  refine ⟨by unfold MinOverlapQuotient; positivity, ?_⟩
  unfold MinOverlapQuotient
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  · have h := minOverlap_add_le 0 n
    rw [zero_add] at h
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have : (M n : ℝ) ≤ M 0 + 2 * n := by exact_mod_cast h
    nlinarith [(Nat.cast_nonneg (M 0) : (0 : ℝ) ≤ M 0)]

theorem exists_lim : ∃ c, atTop.Tendsto MinOverlapQuotient (𝓝 c) ∧ c < 0.385694 := by
  have hb : IsBoundedUnder (· ≤ ·) atTop MinOverlapQuotient :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (minOverlapQuotient_mem n).2)
  have hb' : IsBoundedUnder (· ≥ ·) atTop MinOverlapQuotient :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (minOverlapQuotient_mem n).1)
  have hle : atTop.limsup MinOverlapQuotient ≤ atTop.liminf MinOverlapQuotient :=
    le_liminf_of_le hb.isCoboundedUnder_ge (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact limsup_minOverlapQuotient_le hn)
  have hge : atTop.liminf MinOverlapQuotient ≤ atTop.limsup MinOverlapQuotient :=
    liminf_le_limsup hb hb'
  refine ⟨atTop.limsup MinOverlapQuotient,
    tendsto_of_liminf_eq_limsup (le_antisymm hge hle) rfl hb hb', ?_⟩
  exact lt_of_le_of_lt limsup_le_cert (by norm_num)

example : type_of% @Erdos36.minimum_overlap.variants.upper.haugland_1996 := haugland_1996
example : type_of% @Erdos36.minimum_overlap.variants.upper.haugland_2022 := haugland_2022
example : type_of% @Erdos36.erdos_36.variants.exists := exists_lim

end Certificate

end Erdos36HauglandDogfood
