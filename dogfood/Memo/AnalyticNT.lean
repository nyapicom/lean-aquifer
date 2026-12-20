/-
Memo entries on analytic number theory: dyadic shells, Mertens prime sums, and divisor bounds
(ADR 0033 Layer 2 seed, 2026-12-19).

External provenance (Apache-2.0):
- Dyadic & positive-log estimates: adapted from `AlexKontorovich/PrimeNumberTheoremAnd`
  commit `471f10c8164d59ed782680c5cd5d884e632e43c9` (Apache-2.0, Copyright (c) 2026 Matteo Cipollina):
  `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Dyadic.lean` and `PosLog.lean`.
- Chebyshev–Mertens prime sums, harmonic/divisor moments, and explicit sub-polynomial divisor bound:
  adapted from `google-deepmind/formal-papers`
  commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` (Apache-2.0, Copyright (c) 2026 The PaperLib contributors):
  `PaperLib/NumberTheory/SmoothNumbers/DivisorTotient.lean`.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Analytic number theory workhorses: dyadic shell bounds, Mertens prime reciprocal and
logarithmic sum upper bounds, squarefree Euler product expansion, harmonic and divisor moment
bounds, and the explicit sub-polynomial divisor bound `τ(n) ≤ C_ε n^ε`. -/

namespace AquiferMemo.AnalyticNT

open scoped BigOperators

/-! ### Dyadic Shells and Positive-Log Estimates -/

/-- The dyadic lower endpoint `2 ^ ⌊log₂ x⌋` is at most `x`, for `1 ≤ x`. Use when decomposing
a range `[r₀, X]` into dyadic intervals `[r₀ 2^k, r₀ 2^(k+1)]`. -/
theorem two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le

/-- `x` lies strictly below the next dyadic endpoint `2 ^ (⌊log₂ x⌋ + 1)`, for `1 ≤ x`. -/
theorem lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt

/-- If `k = ⌊log₂ (x / r₀)⌋` with `0 < r₀ ≤ x`, then `r₀ * 2^k ≤ x` (dyadic shell lower endpoint). -/
theorem dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this

/-- If `k = ⌊log₂ (x / r₀)⌋` with `0 < r₀ ≤ x`, then `x ≤ r₀ * 2^(k + 1)` (dyadic shell upper endpoint). -/
theorem dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)

/-- For `0 ≤ x`, `log (1 + exp x) ≤ x + log 2`. Useful for bounding logarithmic heights and
converting `log (1 + y)` estimates. -/
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + Real.exp x) ≤ x + Real.log 2 := by
  have hexp_one : (1 : ℝ) ≤ Real.exp x := by simpa using (Real.one_le_exp_iff.2 hx)
  have hadd : 1 + Real.exp x ≤ 2 * Real.exp x := by linarith
  have hlog : Real.log (1 + Real.exp x) ≤ Real.log (2 * Real.exp x) :=
    Real.log_le_log (by positivity) hadd
  calc
    Real.log (1 + Real.exp x) ≤ Real.log (2 * Real.exp x) := hlog
    _ = Real.log 2 + x := by simp [Real.log_mul, add_comm]
    _ = x + Real.log 2 := by ring

/-- If `0 ≤ y ≤ exp x` and `0 ≤ x`, then `log (1 + y) ≤ x + log 2`. -/
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ Real.exp x) :
    Real.log (1 + y) ≤ x + Real.log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + Real.exp x := by linarith
  exact (Real.log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)

/-- Convert a bound `log (1 + y) ≤ x` with `0 ≤ y` into `y ≤ exp x`. -/
theorem le_exp_of_log_one_add_le {x y : ℝ} (hy : 0 ≤ y) (hxy : Real.log (1 + y) ≤ x) :
    y ≤ Real.exp x := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hone : 1 + y ≤ Real.exp x := (Real.log_le_iff_le_exp hpos).1 hxy
  linarith

/-! ### Telescoping 3/2-Power Sums and Chebyshev–Mertens Prime Bounds -/

/-- Telescoping upper bound on the partial `3/2`-power reciprocal series from `2` to `M`:
`∑ m ∈ Icc 2 M, 1 / (m * √m) ≤ 2`. -/
theorem sum_Icc_two_inv_mul_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt m) ≤ 2 := by
  have hsub : Finset.Icc 2 M ⊆ (Finset.range M).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkM⟩
    exact Finset.mem_map.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_map _ _ (fun m : ℕ ↦ 1 / ((m : ℝ) * Real.sqrt m)))
  have h2 : ∑ j ∈ Finset.range M, 1 / (((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ≤
      2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_sub' (fun j ↦ 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) M]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a := Real.sqrt ((j + 1 : ℕ) : ℝ)
    set b := Real.sqrt ((j + 2 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (j + 1))
    have hb2 : b * b = ((j + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hdiff : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
      field_simp [ha.ne', hb.ne', (by positivity : 0 < b + a).ne']
      nlinarith
    have hj : j + 1 + 1 = j + 2 := by omega
    rw [hj, hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
  simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one] at h2
  have hnonneg : (0 : ℝ) ≤ 2 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
  linarith [h1.trans h2, hnonneg]

/-- Telescoping upper bound on the partial `3/2`-power reciprocal series from `1` to `M`:
`∑ m ∈ Icc 1 M, 1 / (m * √m) ≤ 3`. -/
theorem sum_Icc_one_inv_mul_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, 1 / ((m : ℝ) * Real.sqrt m) ≤ 3 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    linarith [sum_Icc_two_inv_mul_sqrt_le M]

private lemma filter_dvd_Icc_eq_image_mul {a : ℕ} (ha : 0 < a) (M : ℕ) :
    (Finset.Icc 1 M).filter (a ∣ ·) = (Finset.Icc 1 (M / a)).image (a * ·) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk1, hkM⟩, ⟨j, rfl⟩⟩
    have hj1 : 1 ≤ j := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp at hk1
      · omega
    exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le ha).mpr (mul_comm a j ▸ hkM)⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos ha hj1, mul_comm a j ▸ (Nat.le_div_iff_mul_le ha).mp hjM⟩,
      dvd_mul_right a j⟩

/-- Elementary Chebyshev–Mertens first upper bound on the logarithmically weighted prime sum:
for every integer `M ≥ 1`, `∑ p ∈ Nat.primesLE M, log p / p ≤ log M + 2`. -/
theorem sum_primesLE_log_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (M : ℝ) + 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h_double : ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (M : ℝ) * Real.log (M : ℝ) := by
    have h_card : ∀ p ∈ Nat.primesLE M,
        (∑ k ∈ Finset.Icc 1 M, if p ∣ k then Real.log (p : ℝ) else 0) =
          ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [filter_dvd_Icc_eq_image_mul hp_pos M,
        Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne'),
        Nat.card_Icc, Nat.add_sub_cancel]
    rw [← Finset.sum_congr rfl h_card, Finset.sum_comm]
    calc
      ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ Nat.primesLE M, (if p ∣ k then Real.log (p : ℝ) else 0)
        ≤ ∑ _k ∈ Finset.Icc 1 M, Real.log (M : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
          rw [← Finset.sum_filter]
          have hpf : (Nat.primesLE M).filter (· ∣ k) = k.primeFactors := by
            ext p
            rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors_of_ne_zero (by omega)]
            exact ⟨fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd⟩,
              fun ⟨hp, hd⟩ ↦ ⟨⟨(Nat.le_of_dvd hk1 hd).trans hkM, hp⟩, hd⟩⟩
          rw [hpf, ← Real.log_prod (fun p hp ↦
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
          have hprod_pos : (0 : ℝ) < ∏ p ∈ k.primeFactors, (p : ℝ) :=
            Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          have hprod_le : ∏ p ∈ k.primeFactors, (p : ℝ) ≤ (M : ℝ) := by
            rw [← Nat.cast_prod]
            exact_mod_cast (Nat.le_of_dvd hk1 (Nat.prod_primeFactors_dvd k)).trans hkM
          exact Real.log_le_log hprod_pos hprod_le
      _ = (M : ℝ) * Real.log (M : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have h_lower : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) -
        Chebyshev.theta (M : ℝ) ≤
      ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hdiv_ge : (M : ℝ) / (p : ℝ) - 1 ≤ ((M / p : ℕ) : ℝ) := by
      have hmod : (M : ℝ) = (p : ℝ) * ((M / p : ℕ) : ℝ) + ((M % p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M p).symm
      have hlt : ((M % p : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast Nat.mod_lt M hp_prime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc
      (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((M : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_ge (Real.log_natCast_nonneg p)
  have htheta_le : Chebyshev.theta (M : ℝ) ≤ 2 * (M : ℝ) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos two_pos]
    exact (Chebyshev.theta_le_log4_mul_x hM_pos.le).trans
      (mul_le_mul_of_nonneg_right hlog4 hM_pos.le)
  have hmul_le : (M : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hmul_le hM_pos

/-- Elementary Mertens second upper bound on the prime reciprocal sum up to `M ≥ 2`:
`∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ ≤ log (log M) + 6`. -/
theorem sum_primesLE_inv_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ ≤ Real.log (Real.log (M : ℝ)) + 6 := by
  let a : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 2 n, a k
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
    intro n
    dsimp [S, a]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hpn⟩, hp⟩ ↦ ⟨hpn, hp⟩, fun ⟨hpn, hp⟩ ↦ ⟨⟨hp.two_le, hpn⟩, hp⟩⟩
  have h_sum_eq : ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 2 M, a k / Real.log (k : ℝ) := by
    have hflt : Nat.primesLE M = (Finset.Icc 2 M).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hpM, hp⟩ ↦ ⟨⟨hp.two_le, hpM⟩, hp⟩, fun ⟨⟨_, hpM⟩, hp⟩ ↦ ⟨hpM, hp⟩⟩
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [a]
    split_ifs with hp
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlog_ne]
    · simp
  have h_abel : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, a k / Real.log (k : ℝ) =
        S N / Real.log (N : ℝ) +
          ∑ n ∈ Finset.Ico 2 N,
            S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [S]
    | succ N hN ih =>
      have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hS_succ : S (N + 1) = S N + a (N + 1) := by
        dsimp [S]
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hS_succ]
      ring
  rw [h_sum_eq, h_abel M hM]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    hlog2_pos.trans_le (Real.log_le_log two_pos (by exact_mod_cast hM))
  have h_head : S M / Real.log (M : ℝ) ≤ 1 + 2 / Real.log (M : ℝ) := by
    rw [hS_eq M]
    calc
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / (p : ℝ)) / Real.log (M : ℝ)
        ≤ (Real.log (M : ℝ) + 2) / Real.log (M : ℝ) :=
          div_le_div_of_nonneg_right (sum_primesLE_log_div_le (by omega)) hlogM_pos.le
      _ = 1 + 2 / Real.log (M : ℝ) := by rw [add_div, div_self hlogM_pos.ne']
  let g : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ)) - 2 / Real.log (n : ℝ)
  have h_step : ∀ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g (n + 1) - g n := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog_n : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le (Real.log_le_log two_pos hn_real)
    have hlog_n1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      hlog_n.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlog_n
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)))
    have hSn_le : S n ≤ Real.log (n : ℝ) + 2 := by
      rw [hS_eq n]
      exact sum_primesLE_log_div_le (by omega)
    have h_alg : (Real.log (n : ℝ) + 2) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
          (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hlog_n.ne', hlog_n1.ne']
    have h_loglog :
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_n hlog_n1)
      rw [Real.log_div hlog_n.ne' hlog_n1.ne'] at h1
      rw [sub_div, div_self hlog_n1.ne']
      linarith
    calc
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (Real.log (n : ℝ) + 2) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hSn_le hdiff_nn
      _ = (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
            (2 / Real.log (n : ℝ) - 2 / Real.log ((n + 1 : ℕ) : ℝ)) := h_alg
      _ ≤ g (n + 1) - g n := by dsimp [g]; linarith
  have h_tele : ∀ N : ℕ, 2 ≤ N → ∑ n ∈ Finset.Ico 2 N, (g (n + 1) - g n) = g N - g 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring
  have h_sum_le : ∑ n ∈ Finset.Ico 2 M,
      S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ g M - g 2 :=
    (Finset.sum_le_sum h_step).trans_eq (h_tele M hM)
  have h_neg_loglog2 : -Real.log (Real.log 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    rw [Real.log_inv] at h
    have hinv : (Real.log 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' hlog2_pos).mpr (by linarith)
    linarith
  have h_two_log2 : 2 / Real.log 2 ≤ 4 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
  have hgM : g M = Real.log (Real.log (M : ℝ)) - 2 / Real.log (M : ℝ) := rfl
  have hg2 : g 2 = Real.log (Real.log 2) - 2 / Real.log 2 := by simp [g]
  rw [hgM, hg2] at h_sum_le
  linarith

/-- Real-threshold Mertens upper bound: for every real `z ≥ 2`,
`∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ ≤ log (log z) + 6`. -/
theorem sum_primesLE_floor_inv_le {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ ≤ Real.log (Real.log z) + 6 := by
  have hfz2 : 2 ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hz)
  have hlog_fz_pos : 0 < Real.log (⌊z⌋₊ : ℝ) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hfz2))
  have hlog_le : Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z :=
    Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
  linarith [sum_primesLE_inv_le hfz2, Real.log_le_log hlog_fz_pos hlog_le]

/-! ### Euler Products, Harmonic Sum, Divisor Moments, and Sub-Polynomial Divisor Bound -/

/-- Finite Euler product expansion over squarefree divisors: for every `c : ℝ` and `d ≠ 0`,
`∏ p ∈ d.primeFactors, (1 + c / p) = ∑ a ∈ d.divisors.filter Squarefree, c ^ ω(a) / a`. -/
theorem prod_primeFactors_one_add_div_eq_sum_filter_squarefree (c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (1 + c / (p : ℝ)) =
      ∑ a ∈ d.divisors.filter Squarefree, c ^ a.primeFactors.card / (a : ℝ) := by
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors d).toFinset = d.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hd, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powerset] at hs
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
  rw [s.prod_val, Function.id_def, Nat.primeFactors_prod hs_prime]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]

/-- Dirichlet hyperbola divisor-sum reindexing on `[1, M]`:
`∑ d ∈ Icc 1 M, ∑ a ∈ d.divisors, F a (d / a) = ∑ a ∈ Icc 1 M, ∑ q ∈ Icc 1 (M / a), F a q`. -/
theorem sum_Icc_sum_divisors {β : Type*} [AddCommMonoid β] (M : ℕ) (F : ℕ → ℕ → β) :
    ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors, F a (d / a) =
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a), F a q := by
  have h1 : ∀ d ∈ Finset.Icc 1 M,
      ∑ a ∈ d.divisors, F a (d / a) =
        ∑ a ∈ Finset.Icc 1 M, if a ∣ d then F a (d / a) else 0 := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdM⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨had, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos had hd1, (Nat.le_of_dvd hd1 had).trans hdM⟩, had⟩,
      fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul ha_pos M,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha_pos.ne' h)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.mul_div_cancel_left q ha_pos]

open scoped Pointwise in
/-- Unconditional submultiplicativity of the divisor-counting function: `τ(a * b) ≤ τ(a) * τ(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- Elementary logarithmic upper bound on the harmonic sum: for `M ≥ 1`,
`∑ m ∈ Icc 1 M, (m : ℝ)⁻¹ ≤ log M + 1`. -/
theorem sum_Icc_inv_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Logarithmic upper bound on the `k`-th divisor moment with harmonic weight: for `M ≥ 1`,
`∑ n ∈ Icc 1 M, τ(n)^k / n ≤ (log M + 1) ^ (2^k)`. -/
theorem sum_Icc_card_divisors_pow_div_le {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ k / (n : ℝ) ≤
      (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
  induction k generalizing M with
  | zero => simpa [one_div] using sum_Icc_inv_le_log_add_one hM
  | succ k ih =>
    have hlog_nn : 0 ≤ Real.log (M : ℝ) + 1 :=
      add_nonneg (Real.log_natCast_nonneg M) zero_le_one
    have h1 : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ n.divisors,
          ((a * (n / a)).divisors.card : ℝ) ^ k / ((a * (n / a) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc
        (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ)
          = (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by ring
        _ = ∑ _a ∈ n.divisors, ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a ∈ n.divisors,
              ((a * (n / a)).divisors.card : ℝ) ^ k / ((a * (n / a) : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
    rw [h1, sum_Icc_sum_divisors M (fun a q ↦
      ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ))]
    calc
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
          ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a),
            ((a.divisors.card : ℝ) ^ k / (a : ℝ)) * ((q.divisors.card : ℝ) ^ k / (q : ℝ)) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have hsub : ((a * q).divisors.card : ℝ) ^ k ≤
              (a.divisors.card : ℝ) ^ k * (q.divisors.card : ℝ) ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast card_divisors_mul_le a q) k
          calc
            ((a * q).divisors.card : ℝ) ^ k / ((a * q : ℕ) : ℝ)
              ≤ ((a.divisors.card : ℝ) ^ k * (q.divisors.card : ℝ) ^ k) /
                  ((a * q : ℕ) : ℝ) := by gcongr
            _ = ((a.divisors.card : ℝ) ^ k / (a : ℝ)) *
                  ((q.divisors.card : ℝ) ^ k / (q : ℝ)) := by push_cast; ring
      _ ≤ (∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) ^ k / (a : ℝ)) *
            (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ k / (q : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self M a))
              fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (Real.log (M : ℝ) + 1) ^ (2 ^ k) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) :=
          mul_le_mul (ih hM) (ih hM) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (Real.log (M : ℝ) + 1) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

/-- Explicit constant `C_ε := (2^ε / (2^ε - 1)) ^ (⌊2^(1/ε)⌋₊ + 1)` in the sub-polynomial
divisor bound `τ(n) ≤ C_ε n^ε`. -/
noncomputable def divisorRpowBoundConst (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Positivity of the explicit constant `divisorRpowBoundConst ε` for `ε > 0`. -/
theorem divisorRpowBoundConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < divisorRpowBoundConst ε := by
  unfold divisorRpowBoundConst
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hsub : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hb
  positivity

private lemma prime_factor_divisor_count_le_explicit {ε : ℝ} (hε : 0 < ε) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p + 1 : ℝ) ≤
      (if p < P then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1) *
        ((p : ℝ) ^ ε) ^ n.factorization p := by
  let b : ℝ := (2 : ℝ) ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b - 1) (by linarith : -2 ≤ b - 1) (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow : 1 ≤ b ^ n.factorization p := one_le_pow₀ hb.le
    have hmul : (n.factorization p + 1 : ℝ) * (b - 1) ≤ b * b ^ n.factorization p := by nlinarith
    calc
      (n.factorization p + 1 : ℝ) ≤ b / (b - 1) * b ^ n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
      (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

/-- Explicit sub-polynomial divisor bound: for every `ε > 0` and every `n : ℕ`,
`τ(n) ≤ divisorRpowBoundConst ε * n ^ ε`. Use whenever bounding `#(n.divisors)` by `O_ε(n^ε)`. -/
theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (n.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (n : ℝ) ^ ε := by
  let P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε := by
    intro p hp
    have hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp)
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hgt.le hε.le
  let A : ℝ := (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ n.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp
  unfold divisorRpowBoundConst
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le_explicit hε hP hp)
    _ = (∏ p ∈ n.primeFactors, (if p < P then A else 1)) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A ^ P * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

/-! ### Prime Reciprocal Divergence, Turán's Second Moment, and Mertens–Log Decay -/

/-- The sum of reciprocals of primes `≤ N` diverges to `+∞`:
`Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) atTop atTop`.
Use when an asymptotic argument needs `∑_{p ≤ N} 1/p` to exceed an arbitrary threshold. -/
theorem tendsto_sum_primesLE_inv_atTop :
    Filter.Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) Filter.atTop Filter.atTop := by
  let f : ℕ → ℝ := {p : ℕ | Nat.Prime p}.indicator (fun n => (1 : ℝ) / n)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) n
  have hnot : ¬ Summable f := not_summable_one_div_on_primes
  have htend : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nonneg).mp hnot
  have h_eq : ∀ N : ℕ, ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ = ∑ i ∈ Finset.range (N + 1), f i := by
    intro N
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Nat.Prime i
    · simp [f, hi, one_div]
    · simp [f, hi]
  have h_fn : (fun N : ℕ => ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) =
      fun N : ℕ => ∑ i ∈ Finset.range (N + 1), f i := funext h_eq
  rw [h_fn]
  exact htend.comp (Filter.tendsto_add_atTop_nat 1)

/-- First moment of the distinct prime-factor count `ω(n)` over `1 ≤ n ≤ N`:
`∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) = ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ)`.
Use when swapping the sum over integers `1 ≤ n ≤ N` with the sum over primes `p ≤ N`. -/
theorem sum_Icc_card_primeFactors_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) =
      ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (n.primeFactors.card : ℝ) =
        ∑ p ∈ N.primesLE, (if p ∣ n then (1 : ℝ) else 0) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hflt : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2, h.2, hn0⟩,
        fun h => ⟨⟨(Nat.le_of_dvd hn0.bot_lt h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
    rw [← hflt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsum : (∑ n ∈ Finset.Icc 1 N, (if p ∣ n then (1 : ℝ) else 0)) =
      (((Finset.Ioc 0 N).filter (fun n => p ∣ n)).card : ℝ) := by
    rw [hIcc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [hsum, Nat.Ioc_filter_dvd_card_eq_div]

/-- Turán's second-moment variance bound for `ω(n)`:
`∑ n ∈ Icc 1 N, (ω(n) - ∑_{p ≤ N} 1/p)^2 ≤ 3 N ∑_{p ≤ N} 1/p`.
Use together with Chebyshev's inequality to bound the number of integers `n ∈ [1, N]`
whose `ω(n)` deviates from `∑_{p ≤ N} 1/p`. -/
theorem turan_variance_bound (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ^ 2 ≤
      3 * (N : ℝ) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ := by
  classical
  let S : ℝ := ∑ p ∈ N.primesLE, (p : ℝ)⁻¹
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun p _ => by positivity
  have h_first : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) =
      ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := sum_Icc_card_primeFactors_eq N
  have h_first_upper : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ≤ (N : ℝ) * S := by
    rw [h_first, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    linarith [show (N : ℝ) / (p : ℝ) = (N : ℝ) * (p : ℝ)⁻¹ by ring]
  have h_primes_card : (N.primesLE.card : ℝ) ≤ (N : ℝ) := by
    have hsub : N.primesLE ⊆ Finset.Icc 1 N := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.one_lt.le, hp.1⟩
    have hc : N.primesLE.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact_mod_cast (by omega : N.primesLE.card ≤ N)
  have h_first_lower : (N : ℝ) * S - (N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) := by
    rw [h_first]
    have hterm : ∀ p ∈ N.primesLE, (N : ℝ) * (p : ℝ)⁻¹ - 1 ≤ ((N / p : ℕ) : ℝ) := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hlt : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hp_prime.pos
      have hltR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add]
      have hdiv : (N : ℝ) * (p : ℝ)⁻¹ < ((N / p : ℕ) : ℝ) + 1 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hp_pos]
        linarith
      exact hdiv.le
    calc
      (N : ℝ) * S - (N : ℝ)
        ≤ (N : ℝ) * S - (N.primesLE.card : ℝ) := by linarith
      _ = ∑ p ∈ N.primesLE, ((N : ℝ) * (p : ℝ)⁻¹ - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum]
      _ ≤ ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have h_second : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 ≤
      (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
    have hsq_term : ∀ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 =
        ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      have hn0 : n ≠ 0 := by omega
      have hcard : (n.primeFactors.card : ℝ) =
          ∑ p ∈ N.primesLE, (if p ∣ n then (1 : ℝ) else 0) := by
        have hsub : n.primeFactors ⊆ N.primesLE := by
          intro p hp
          rw [Nat.mem_primeFactors] at hp
          exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn0.bot_lt hp.2.1).trans hnN, hp.1⟩
        have hflt : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hn0⟩,
            fun h => ⟨⟨(Nat.le_of_dvd hn0.bot_lt h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
        rw [← hflt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hcard, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
    rw [Finset.sum_congr rfl hsq_term, Finset.sum_comm]
    have hswap : (∑ p ∈ N.primesLE, ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ N.primesLE,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)) =
        ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    have h_pair : ∀ p ∈ N.primesLE, ∀ q ∈ N.primesLE,
        ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
          (if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
            (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
      intro p hp q hq
      have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
          (((Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) := by
        rw [hIcc, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      rw [hsum_eq]
      by_cases hpq : p = q
      · subst hpq
        have hflt : (Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ p ∣ n) =
            (Finset.Ioc 0 N).filter (fun n => p ∣ n) := by
          ext n; simp [and_self]
        rw [hflt, Nat.Ioc_filter_dvd_card_eq_div]
        simp only [↓reduceIte]
        have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) * (p : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact Nat.cast_div_le
        have hnn : 0 ≤ (N : ℝ) * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by positivity
        linarith
      · have hcop : p.Coprime q :=
          (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq
        have hflt : (Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n) =
            (Finset.Ioc 0 N).filter (fun n => p * q ∣ n) := by
          ext n
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hn, hp1, hq1⟩ => ⟨hn, hcop.mul_dvd_of_dvd_of_dvd hp1 hq1⟩,
            fun ⟨hn, hpq1⟩ => ⟨hn, (dvd_mul_right p q).trans hpq1, (dvd_mul_left q p).trans hpq1⟩⟩
        rw [hflt, Nat.Ioc_filter_dvd_card_eq_div]
        simp only [hpq, ↓reduceIte, zero_add]
        have hle : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
        calc
          ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := hle
          _ = (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by push_cast; ring
    calc
      ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
            ((if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
              (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => h_pair p hp q hq
      _ = (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE, if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
            (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE, (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ = (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
          have hdiag : (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
              if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) = (N : ℝ) * S := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_ite_eq]
            simp only [hp, ↓reduceIte]
          have hoff : (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
              (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) = (N : ℝ) * S ^ 2 := by
            dsimp only [S]
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [hdiag, hoff]
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2 =
        (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) -
          2 * S * (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) +
          (N : ℝ) * S ^ 2 := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        ((n.primeFactors.card : ℝ) - S) ^ 2 =
          (n.primeFactors.card : ℝ) ^ 2 - 2 * S * (n.primeFactors.card : ℝ) + S ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hN : N + 1 - 1 = N := by omega
    rw [hN]
  change ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2 ≤ 3 * (N : ℝ) * S
  rw [h_expand]
  have hmul : 2 * S * ((N : ℝ) * S - (N : ℝ)) ≤
      2 * S * ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) :=
    mul_le_mul_of_nonneg_left h_first_lower (by positivity)
  linarith

section
open scoped Classical

/-- Chebyshev–Turán upper tail bound on `ω(n)`: for any `δ > 0`, at most
`3 N / (δ^2 * ∑_{p ≤ N} 1/p)` integers `n ∈ [1, N]` satisfy `ω(n) > (1 + δ) ∑_{p ≤ N} 1/p`.
Use to discard integers with unusually many distinct prime factors. -/
theorem card_filter_card_primeFactors_gt_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hS : 0 < ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) :
    (((Finset.Icc 1 N).filter
      (fun n => (1 + δ) * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ < (n.primeFactors.card : ℝ))).card : ℝ) ≤
      3 * (N : ℝ) / (δ ^ 2 * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) := by
  let S : ℝ := ∑ p ∈ N.primesLE, (p : ℝ)⁻¹
  let F := (Finset.Icc 1 N).filter (fun n => (1 + δ) * S < (n.primeFactors.card : ℝ))
  have hF_le : (F.card : ℝ) * (δ * S) ^ 2 ≤
      ∑ n ∈ F, ((n.primeFactors.card : ℝ) - S) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : (1 + δ) * S < (n.primeFactors.card : ℝ) := (Finset.mem_filter.mp hn).2
    have hdiff : δ * S < (n.primeFactors.card : ℝ) - S := by linarith
    have hnn : 0 ≤ δ * S := mul_nonneg hδ.le hS.le
    exact pow_le_pow_left₀ hnn hdiff.le 2
  have hF_sum : ∑ n ∈ F, ((n.primeFactors.card : ℝ) - S) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - S) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h_tot : (F.card : ℝ) * (δ * S) ^ 2 ≤ 3 * (N : ℝ) * S :=
    hF_le.trans (hF_sum.trans (turan_variance_bound N))
  have hden : 0 < δ ^ 2 * S := mul_pos (sq_pos_of_pos hδ) hS
  change (F.card : ℝ) ≤ 3 * (N : ℝ) / (δ ^ 2 * S)
  rw [le_div_iff₀ hden]
  have h1 : (F.card : ℝ) * (δ ^ 2 * S) * S ≤ 3 * (N : ℝ) * S := by
    calc (F.card : ℝ) * (δ ^ 2 * S) * S = (F.card : ℝ) * (δ * S) ^ 2 := by ring
      _ ≤ 3 * (N : ℝ) * S := h_tot
  exact le_of_mul_le_mul_right h1 hS

end

/-- Mertens exponential vs. logarithmic power decay: if `0 ≤ E < k`, then
`exp(E * ∑_{p ≤ N} 1/p) / (log N)^k → 0` as `N → ∞`.
Use after combining Mertens' second bound (`sum_primesLE_inv_le`) with a `(log N)^(-k)` factor. -/
theorem tendsto_exp_mul_sum_primesLE_inv_div_rpow_log {E k : ℝ} (hE0 : 0 ≤ E) (hEk : E < k) :
    Filter.Tendsto
      (fun N : ℕ => Real.exp (E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) / (Real.log (N : ℝ)) ^ k)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp (E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) / (Real.log (N : ℝ)) ^ k ≤
        Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - k) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN2 : 2 ≤ N := by omega
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      have h3 : (1 : ℝ) < Real.log 3 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      exact h3.trans_le (Real.log_le_log (by norm_num) hN_real)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hmertens : ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤ Real.log (Real.log (N : ℝ)) + 6 :=
      sum_primesLE_inv_le hN2
    have hexp_le : Real.exp (E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤
        Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E := by
      have h1 : E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤ 6 * E + E * Real.log (Real.log (N : ℝ)) := by
        calc E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹
            ≤ E * (Real.log (Real.log (N : ℝ)) + 6) :=
              mul_le_mul_of_nonneg_left hmertens hE0
          _ = 6 * E + E * Real.log (Real.log (N : ℝ)) := by ring
      calc Real.exp (E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹)
          ≤ Real.exp (6 * E + E * Real.log (Real.log (N : ℝ))) := Real.exp_le_exp.mpr h1
        _ = Real.exp (6 * E) * Real.exp (Real.log (Real.log (N : ℝ)) * E) := by
            rw [Real.exp_add, mul_comm E]
        _ = Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E := by
            rw [Real.rpow_def_of_pos hlogN_pos]
    calc Real.exp (E * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) / (Real.log (N : ℝ)) ^ k
        ≤ (Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E) / (Real.log (N : ℝ)) ^ k :=
          div_le_div_of_nonneg_right hexp_le (Real.rpow_nonneg hlogN_pos.le _)
      _ = Real.exp (6 * E) * ((Real.log (N : ℝ)) ^ E / (Real.log (N : ℝ)) ^ k) := by ring
      _ = Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - k) := by
          rw [← Real.rpow_sub hlogN_pos]
  have hzero : Filter.Tendsto (fun N : ℕ => Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - k))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(k - E))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h1' : Filter.Tendsto (fun x : ℝ => x ^ (E - k)) Filter.atTop (nhds 0) := by
      simpa [show -(k - E) = E - k by ring] using h1
    have h2 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (E - k)) Filter.atTop (nhds 0) :=
      h1'.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := Real.exp (6 * E))).mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hbound
  filter_upwards with N
  positivity

end AquiferMemo.AnalyticNT
