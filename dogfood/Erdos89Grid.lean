/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/89.lean (Apache-2.0):
`Erdos89.erdos_89.variants.grid_upper_bound`, the Erdős–Moser grid: some `n` points in the plane
determine `O(n / √(log n))` distinct distances (Erdős, Amer. Math. Monthly 53 (1946) 248–250).

Proof plan. `S` = positive sums of two squares, `B x = #(S ∩ [1, x])`.
1. Grid (geometry): for `n ≤ k²`, `n` points of the `k × k` grid have all their distances in
   `√(S ∩ [1, 2k²])`, so `minimalDistinctDistances ℝ² n ≤ B (2k²)` (`minimal_le_B`).
2. Landau's upper bound `B x ≤ C x / √(log x)` (`landau_upper`), elementary:
   a. `f = 1_S` is multiplicative (`Nat.eq_sq_add_sq_iff`) and `f * f = (ζ * χ₄) * h`, where
      `h` is the indicator of `2^a b²` with all primes of `b` ≡ 3 mod 4 (`f_mul_f`; compare
      Euler factors at `p = 2`, `p ≡ 1`, `p ≡ 3`). `ζ * χ₄ ≥ 0` (it is `r₂ / 4`).
   b. Partial sums of `χ₄(d)/d` (Leibniz series) lie in `[0, 1]`, so
      `∑_{n ≤ y} (ζ * χ₄)(n)/n = ∑_{e ≤ y} (1/e) ∑_{d ≤ y/e} χ₄(d)/d ≤ log y + 1`;
      `∑ h(n)/n ≤ 2 ζ(2) ≤ 4`. Hence `(∑_{m ≤ x} f(m)/m)² ≤ ∑_{n ≤ x²} (f*f)(n)/n
      ≤ 4 (2 log x + 1)` (`sum_f_div_sq_le`).
   c. `log n = ∑_{p^k ∥ n} log p^k` and `n/p^k ∈ S` for `n ∈ S`, with Chebyshev
      (`Chebyshev.psi_le_const_mul_self`): `∑_{n ≤ x} f(n) log n ≤ C x ∑_{m ≤ x} f(m)/m`
      (`sum_f_log_le`).
   d. `B x ≤ √x + (2 / log x) ∑_{n ≤ x} f(n) log n ≤ C x / √(log x)`.
3. `2k² ≤ 8n` for `k = ⌈√n⌉`, and `8n / √(log 8n) ≤ C n / √(log n)` (`erdos_89_grid`).
No paper reading: Erdős 1946 only cites Landau for step 2; the route above is ours.

次: Work 節 1 (number theory: `f_isMultiplicative`, `f_mul_f`, `zeta_mul_chi_nonneg`).
-/
import FormalConjectures.ErdosProblems.«89»

open Finset Filter Asymptotics ArithmeticFunction

namespace Erdos89Grid

/-! #### Section 1: the arithmetic functions -/

/-- Indicator of the positive integers that are sums of two squares. -/
noncomputable def f : ArithmeticFunction ℤ :=
  ⟨fun n => by classical exact if 0 < n ∧ ∃ a b, n = a ^ 2 + b ^ 2 then 1 else 0, by simp⟩

/-- The non-principal Dirichlet character mod 4, as an arithmetic function. -/
def chi : ArithmeticFunction ℤ :=
  ⟨fun n => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0, by decide⟩

/-- Indicator of `2^a * b^2` with `b > 0` and every prime factor of `b` congruent to 3 mod 4. -/
noncomputable def h : ArithmeticFunction ℤ :=
  ⟨fun n => by
    classical
    exact if 0 < n ∧ ∃ a b, n = 2 ^ a * b ^ 2 ∧ ∀ p ∈ b.primeFactors, p % 4 = 3 then 1 else 0,
    by simp⟩

lemma f_apply {n : ℕ} : f n = if 0 < n ∧ ∃ a b, n = a ^ 2 + b ^ 2 then 1 else 0 := by
  classical
  sorry

/-- The indicator of sums of two squares is multiplicative. -/
lemma f_isMultiplicative : f.IsMultiplicative := by
  sorry

/-- `1_S * 1_S = (ζ * χ₄) * h`: compare the Euler factors at `2`, `p ≡ 1` and `p ≡ 3` mod 4. -/
lemma f_mul_f : f * f = ((ζ : ArithmeticFunction ℤ) * chi) * h := by
  sorry

/-- `ζ * χ₄` (a quarter of the number of representations as a sum of two squares) is `≥ 0`. -/
lemma zeta_mul_chi_nonneg (n : ℕ) : 0 ≤ ((ζ : ArithmeticFunction ℤ) * chi) n := by
  sorry

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  sorry

lemma h_nonneg (n : ℕ) : 0 ≤ h n := by
  sorry

/-! #### Section 2: Landau's upper bound -/

/-- The partial sums of the Leibniz series `∑ χ₄(d)/d` lie in `[0, 1]`. -/
lemma sum_chi_div_mem (y : ℕ) :
    0 ≤ ∑ d ∈ Icc 1 y, (chi d : ℝ) / d ∧ ∑ d ∈ Icc 1 y, (chi d : ℝ) / d ≤ 1 := by
  sorry

/-- `∑_{n ≤ y} (ζ * χ₄)(n)/n ≤ log y + 1`. -/
lemma sum_zeta_mul_chi_div_le (y : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Icc 1 y, ((((ζ : ArithmeticFunction ℤ) * chi) n : ℤ) : ℝ) / n ≤ Real.log y + 1 := by
  sorry

/-- `∑_{n ≤ y} h(n)/n ≤ 4` (at most `2 ζ(2)`). -/
lemma sum_h_div_le (y : ℕ) : ∑ n ∈ Icc 1 y, (h n : ℝ) / n ≤ 4 := by
  sorry

/-- `(∑_{m ≤ x} f(m)/m)² ≤ 4 (2 log x + 1)`. -/
lemma sum_f_div_sq_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ m ∈ Icc 1 x, (f m : ℝ) / m) ^ 2 ≤ 4 * (2 * Real.log x + 1) := by
  sorry

/-- `∑_{n ≤ x} f(n) log n ≤ C x ∑_{m ≤ x} f(m)/m`, from `log n = ∑_{p^k ∥ n} log p^k`. -/
lemma sum_f_log_le : ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ∑ n ∈ Icc 1 x, (f n : ℝ) * Real.log n ≤ C * x * ∑ m ∈ Icc 1 x, (f m : ℝ) / m := by
  sorry

/-- The number of sums of two squares in `[1, x]`. -/
noncomputable def B (x : ℕ) : ℕ := by
  classical exact #{m ∈ Icc 1 x | ∃ a b, m = a ^ 2 + b ^ 2}

/-- **Landau's upper bound**: `B x ≤ C x / √(log x)`. -/
theorem landau_upper : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → (B x : ℝ) ≤ C * x / √(Real.log x) := by
  sorry

/-! #### Section 3: the grid -/

/-- `n ≤ k²` points of the `k × k` grid: at most `B (2k²)` distinct distances. -/
theorem minimal_le_B (n k : ℕ) (hn : n ≤ k ^ 2) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n ≤ B (2 * k ^ 2) := by
  sorry

theorem erdos_89_grid : (fun n => (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)) =O[atTop]
    (fun (n : ℕ) => n / (n : ℝ).log.sqrt) := by
  sorry

example : type_of% @erdos_89_grid = type_of% @Erdos89.erdos_89.variants.grid_upper_bound := rfl

end Erdos89Grid
