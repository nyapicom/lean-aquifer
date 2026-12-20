import Mathlib
import FormalConjectures.ErdosProblems.«124»
import AquiferMemo.CompleteSeq

/-!
# Erdős Problem 124 (`erdos124.zero`)

Let $D$ be a finite set of integers $d \ge 3$ with $\sum_{d \in D} \frac{1}{d - 1} \ge 1$.
Every natural number $n$ (in particular all sufficiently large $n$) lies in
$\sum_{d \in D} \mathrm{sumsOfDistinctPowers}\ d\ 0$.

Proof sketch (Brown's criterion for complete sequences):
1. Single-element interval extension (`subsetSum_insert_covers`): if subset sums of `s` cover
   `[0, S]` and `w a ≤ S + 1`, then subset sums of `insert a s` cover `[0, S + w a]`.
2. Finite Brown's criterion (`exists_subset_sum_of_brown_condition`): if every `x ∈ U` satisfies
   `w x ≤ 1 + ∑_{y ∈ U, w y < w x} w y`, then removing a `w`-maximal element preserves the
   hypothesis on `U.erase x`, so induction on `U.card` covers `[0, ∑_{x ∈ U} w x]`.
3. For each base `d ≥ 2` and `X ≥ 1`, the exponents with `d^i < X` are `Finset.range (Nat.clog d X)`
   and `X ≤ d ^ Nat.clog d X`, so geometric summation gives
   `((X : ℚ) - 1) * ((d : ℚ) - 1)⁻¹ ≤ ∑ i ∈ range (clog d X), d^i`.
4. Summing over `d ∈ D` with `1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹` shows that for
   `U = powerPairs D M = {(d, i) ∈ D × range M | d^i < M}` and every `1 ≤ X ≤ M`,
   `X - 1 ≤ ∑_{(d, i) ∈ U, d^i < X} d^i`.
5. Applying step 4 to each `X = d^i < M` verifies Brown's criterion for `U`, and applying it to
   `X = M = n + 1` gives `n ≤ ∑_{p ∈ U} p.1 ^ p.2`. Extracting `T ⊆ U` summing to `n` and
   grouping `T` by base `d ∈ D` expresses `n` in `∑ d ∈ D, sumsOfDistinctPowers d 0`.
-/

open Filter Finset
open scoped Pointwise Classical

namespace Erdos124Zero

/- ### Section 1: Base-`d` power-sum lower bound -/

/-- All pairs `(d, i)` with base `d ∈ D`, exponent `i < M`, and `d ^ i < M`. -/
def powerPairs (D : Finset ℕ) (M : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range M).filter (fun p => p.1 ^ p.2 < M)

/-- Lower bound on the sum of powers strictly below `X` across a family of bases `D` with
`∑_{d ∈ D} 1 / (d - 1) ≥ 1`: for any `1 ≤ X ≤ M`, the powers `d ^ i < X` in `powerPairs D M`
sum to at least `X - 1`. -/
lemma pred_le_sum_powerPairs_filter_lt {D : Finset ℕ}
    (hD : ∀ d ∈ D, 2 ≤ d) (hsum : 1 ≤ ∑ d ∈ D, ((d : ℚ) - 1)⁻¹)
    {M X : ℕ} (hX1 : 1 ≤ X) (hXM : X ≤ M) :
    X - 1 ≤ ∑ p ∈ (powerPairs D M).filter (fun p => p.1 ^ p.2 < X), p.1 ^ p.2 := by
  have hsum_eq :
      ∑ p ∈ (powerPairs D M).filter (fun p => p.1 ^ p.2 < X), p.1 ^ p.2 =
        ∑ d ∈ D, ∑ i ∈ Finset.range (Nat.clog d X), d ^ i := by
    have hfilt_eq :
        (powerPairs D M).filter (fun p => p.1 ^ p.2 < X) =
          (D ×ˢ Finset.range M).filter (fun p => p.1 ^ p.2 < X) := by
      ext p
      simp only [powerPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨hp, _⟩, hpX⟩
        exact ⟨hp, hpX⟩
      · rintro ⟨hp, hpX⟩
        exact ⟨⟨hp, lt_of_lt_of_le hpX hXM⟩, hpX⟩
    rw [hfilt_eq, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hd1 : 1 < d := by have := hD d hd; omega
    constructor
    · rintro ⟨_, hlt⟩
      exact (Nat.lt_clog_iff_pow_lt hd1).mpr hlt
    · intro hlog
      have hlt : d ^ i < X := (Nat.lt_clog_iff_pow_lt hd1).mp hlog
      have hi : i < d ^ i := Nat.lt_pow_self hd1
      exact ⟨by omega, hlt⟩
  rw [hsum_eq]
  have hq :
      ((X - 1 : ℕ) : ℚ) ≤ ((∑ d ∈ D, ∑ i ∈ Finset.range (Nat.clog d X), d ^ i : ℕ) : ℚ) := by
    calc
      ((X - 1 : ℕ) : ℚ)
          = (X : ℚ) - 1 := by rw [Nat.cast_sub hX1, Nat.cast_one]
      _ = ((X : ℚ) - 1) * 1 := (mul_one _).symm
      _ ≤ ((X : ℚ) - 1) * ∑ d ∈ D, ((d : ℚ) - 1)⁻¹ := by
          gcongr
          have : (1 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX1
          linarith
      _ = ∑ d ∈ D, ((X : ℚ) - 1) * ((d : ℚ) - 1)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ D, ∑ i ∈ Finset.range (Nat.clog d X), ((d ^ i : ℕ) : ℚ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact AquiferMemo.sub_one_mul_inv_le_sum_pow_range_clog (hD d hd) hX1
      _ = ((∑ d ∈ D, ∑ i ∈ Finset.range (Nat.clog d X), d ^ i : ℕ) : ℚ) := by
          push_cast
          rfl
  exact_mod_cast hq

/-- Every natural number `n` lies in `∑ d ∈ D, sumsOfDistinctPowers d 0` whenever
`∀ d ∈ D, 2 ≤ d` and `1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹`. -/
theorem erdos124_zero_all (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d)
    (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (n : ℕ) :
    n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d 0 := by
  let M : ℕ := n + 1
  let U : Finset (ℕ × ℕ) := powerPairs D M
  let w : ℕ × ℕ → ℕ := fun p => p.1 ^ p.2
  have hbrown : ∀ p ∈ U, w p ≤ (∑ q ∈ U.filter (fun q => w q < w p), w q) + 1 := by
    intro p hp
    have hp_mem : p ∈ D ×ˢ Finset.range M := (Finset.mem_filter.mp hp).1
    have hp_lt : w p < M := (Finset.mem_filter.mp hp).2
    have hd : 2 ≤ p.1 := hD p.1 (Finset.mem_product.mp hp_mem).1
    have hwp1 : 1 ≤ w p := Nat.one_le_pow p.2 p.1 (by omega)
    have hpred : w p - 1 ≤ ∑ q ∈ U.filter (fun q => w q < w p), w q :=
      pred_le_sum_powerPairs_filter_lt hD hsum hwp1 (le_of_lt hp_lt)
    omega
  have htotal : n ≤ ∑ p ∈ U, w p := by
    have hpred := pred_le_sum_powerPairs_filter_lt hD hsum (show 1 ≤ M by omega) le_rfl
    have hfilt : U.filter (fun p => p.1 ^ p.2 < M) = U :=
      Finset.filter_true_of_mem fun p hp => (Finset.mem_filter.mp hp).2
    rw [hfilt] at hpred
    simpa [M, w] using hpred
  obtain ⟨T, hT, hTsum⟩ := AquiferMemo.exists_subset_sum_of_brown_condition U w hbrown n htotal
  let s : ℕ → Finset ℕ := fun d => (Finset.range M).filter (fun i => (d, i) ∈ T)
  let g : ℕ → ℕ := fun d => ∑ i ∈ s d, d ^ i
  have hg : ∀ d ∈ D, g d ∈ Erdos124.sumsOfDistinctPowers d 0 := fun d _ =>
    ⟨s d, fun _ _ => Nat.zero_le _, rfl⟩
  have hsum_eq : ∑ d ∈ D, g d = n := by
    calc
      ∑ d ∈ D, g d
          = ∑ d ∈ D, ∑ i ∈ Finset.range M, if (d, i) ∈ T then d ^ i else 0 := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp [g, s, Finset.sum_filter]
      _ = ∑ p ∈ D ×ˢ Finset.range M, if p ∈ T then p.1 ^ p.2 else 0 := by
              rw [Finset.sum_product]
      _ = ∑ p ∈ (D ×ˢ Finset.range M).filter (· ∈ T), p.1 ^ p.2 := by
              rw [Finset.sum_filter]
      _ = ∑ p ∈ T, p.1 ^ p.2 := by
              congr 1
              ext p
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              intro hp
              exact (Finset.mem_filter.mp (hT hp)).1
      _ = n := hTsum
  rw [← hsum_eq]
  exact Set.finsetSum_mem_finsetSum D (fun d => Erdos124.sumsOfDistinctPowers d 0) g hg

/-- Erdős Problem 124 (`erdos124.zero`): if `D` is a finite set of bases `d ≥ 3` with
`∑_{d ∈ D} 1 / (d - 1) ≥ 1`, then every sufficiently large natural number lies in
`∑ d ∈ D, sumsOfDistinctPowers d 0`. -/
theorem erdos124_zero :
    ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
      1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
        ∀ᶠ n in Filter.atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d 0 :=
  fun D hD₃ hsum =>
    Filter.Eventually.of_forall (erdos124_zero_all D (fun d hd => by have := hD₃ d hd; omega) hsum)

end Erdos124Zero
