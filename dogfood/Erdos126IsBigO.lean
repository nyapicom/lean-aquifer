import Mathlib
import FormalConjectures.ErdosProblems.«126»
import AquiferMemo.Smooth

/-!
# Erdős Problem 126 (`erdos_126.variants.IsBigO`)

Erdős and Turán (1934) proved that if $f(n)$ is the largest integer such that for every
$A \subseteq \mathbb{N}$ of size $n$ the product $\prod_{a \neq b \in A} (a + b)$ has at least
$f(n)$ distinct prime factors, then
$$
  \log n \ll f(n) \ll \frac{n}{\log n}.
$$

Proof sketch:
1. **Lower bound** (`|A| ≤ 2^|P| + 1`):
   - Every off-diagonal pair `(a, b) ∈ A.offDiag` has `a ≠ b`, so `a + b > 0` and
     `∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) ≠ 0`. Thus every `a + b` has all prime factors in `P`.
   - For each odd prime `p` and any `S ⊆ ℕ \ {0}`, splitting `S` by whether
     `(a / p ^ v_p(a)) % p ≤ p / 2` gives `T ⊆ S` with `|S| ≤ 2 |T|` and
     `v_p(a + b) ≤ min(v_p(a), v_p(b))` for all `a, b ∈ T`.
   - For `p = 2`, splitting `S` by `(a / 2 ^ v_2(a)) % 4 = 1` vs `3` gives `T ⊆ S` with
     `|S| ≤ 2 |T|` and `v_2(a + b) ≤ min(v_2(a), v_2(b)) + 1` for all `a, b ∈ T`.
   - Inducting over `p ∈ P` starting from `S = A.erase 0` yields `T ⊆ A.erase 0` with
     `|A| - 1 ≤ |S| ≤ 2^|P| |T|`. If `a < b` in `T`, then
     `a + b = ∏ p ∈ P, p ^ v_p(a + b) ≤ 2 * ∏ p ∈ P, p ^ v_p(a) ≤ 2 * a < a + b`, contradiction.
     Hence `|T| ≤ 1` and `|A| ≤ 2^|P| + 1`.
   - By maximality of `f n`, `Nat.clog 2 (n - 1) ≤ f n`, so `n - 1 ≤ 2 ^ f n`, giving
     `Real.log n ≤ (2 * Real.log 2) * f n` for `n ≥ 4`.
2. **Upper bound** (`f(n) = O(n / log n)`):
   - Taking `A = Finset.range n`, every off-diagonal pair has `0 < a + b ≤ 2 * n`, so every prime
     factor of the product lies in `(2 * n).primesLE`, yielding `f n ≤ (2 * n).primeCounting`.
   - Applying `Chebyshev.eventually_primeCounting_le` (with `ε = 1` at `x = 2 * n`) gives
     `f n ≤ 2 * (Real.log 4 + 1) * (n / Real.log n)` eventually.
-/

open Filter Finset Asymptotics
open scoped Classical

namespace Erdos126IsBigO

/- ### Section 1: Asymptotic bounds and main theorem -/

/-- For every `n`, the maximal guaranteed number of distinct prime factors `f n` satisfies
`Nat.clog 2 (n - 1) ≤ f n`. -/
lemma clog_pred_le_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ f n := by
  refine (hf n).2 fun A hA => ?_
  rw [Nat.clog_le_iff_le_pow (by norm_num), ← hA]
  convert Nat.sub_le_of_le_add (AquiferMemo.card_le_two_pow_primeFactors_offDiag_sum_add_one A)

/-- Lower bound: `Real.log n =O[atTop] (f n : ℝ)`. -/
lemma log_isBigO_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.log 2, Filter.eventually_atTop.2 ⟨4, fun n hn => ?_⟩⟩
  have hclog : Nat.clog 2 (n - 1) ≤ f n := clog_pred_le_of_isMaximalAddFactorsCard hf n
  have hpow : n - 1 ≤ 2 ^ f n := (Nat.clog_le_iff_le_pow (by norm_num)).1 hclog
  have hf_pos : 1 ≤ f n := by
    by_contra! hf0
    have hfz : f n = 0 := by omega
    rw [hfz, pow_zero] at hpow
    omega
  have hn_le : n ≤ 2 ^ (f n + 1) := by
    rw [pow_succ']
    omega
  have hn_le_real : (n : ℝ) ≤ (2 : ℝ) ^ (f n + 1) := by exact_mod_cast hn_le
  have hlog_le : Real.log n ≤ Real.log ((2 : ℝ) ^ (f n + 1)) :=
    Real.log_le_log (by positivity) hn_le_real
  rw [Real.log_pow] at hlog_le
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfn_ge : (1 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hf_pos
  have hbound : Real.log n ≤ 2 * Real.log 2 * (f n : ℝ) := by
    calc
      Real.log n ≤ ((f n + 1 : ℕ) : ℝ) * Real.log 2 := hlog_le
      _ = ((f n : ℝ) + 1) * Real.log 2 := by push_cast; rfl
      _ ≤ ((f n : ℝ) + (f n : ℝ)) * Real.log 2 := by gcongr
      _ = 2 * Real.log 2 * (f n : ℝ) := by ring
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by norm_cast; omega)
  rw [Real.norm_of_nonneg hlogn_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hbound

/-- Upper bound via `Finset.range n`: `f n ≤ (2 * n).primeCounting`. -/
lemma le_primeCounting_two_mul_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    f n ≤ (2 * n).primeCounting := by
  have hle : f n ≤ (∏ ⟨a, b⟩ ∈ (Finset.range n).offDiag, (a + b)).primeFactors.card :=
    (hf n).1 (Finset.range n) (Finset.card_range n)
  refine hle.trans ?_
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ z ∈ (Finset.range n).offDiag, (z.1 + z.2) :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨⟨a, b⟩, hab, hpdvd⟩ := (hp_prime.prime.dvd_finsetProd_iff _).1 hp_dvd
  rcases Finset.mem_offDiag.1 hab with ⟨ha, hb, hab_ne⟩
  rw [Finset.mem_range] at ha hb
  dsimp only at hpdvd
  have hle_2n : p ≤ 2 * n := (Nat.le_of_dvd (by omega) hpdvd).trans (by omega)
  exact Nat.mem_primesLE.2 ⟨hle_2n, hp_prime⟩

/-- Upper bound: `(f n : ℝ) =O[atTop] (n : ℝ) / Real.log n`. -/
lemma isBigO_div_log_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => (n : ℝ) / Real.log n := by
  rw [Asymptotics.isBigO_iff]
  have hcheb : ∀ᶠ x : ℝ in atTop,
      (⌊x⌋₊.primeCounting : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil B, fun n hn => ?_⟩
    have hB : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hcheb_nat : ∀ᶠ n : ℕ in atTop,
      (⌊(2 * n : ℝ)⌋₊.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (2 * n : ℝ) / Real.log (2 * n : ℝ) :=
    htend.eventually hcheb
  refine ⟨2 * (Real.log 4 + 1), ?_⟩
  filter_upwards [hcheb_nat, Filter.eventually_ge_atTop 2] with n hn_cheb hn2
  rw [show (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast] at hn_cheb
  have hf_le : (f n : ℝ) ≤ ((2 * n).primeCounting : ℝ) := by
    exact_mod_cast le_primeCounting_two_mul_of_isMaximalAddFactorsCard hf n
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * n : ℝ) :=
    Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hdiv_le : (2 * (n : ℝ)) / Real.log (2 * n : ℝ) ≤ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlogn_pos hlog_le) (by norm_num)
  have hlog4_pos : 0 ≤ Real.log 4 + 1 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hbound : (f n : ℝ) ≤ 2 * (Real.log 4 + 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
    calc
      (f n : ℝ) ≤ ((2 * n).primeCounting : ℝ) := hf_le
      _ ≤ (Real.log 4 + 1) * ((2 * n : ℕ) : ℝ) / Real.log ((2 * n : ℕ) : ℝ) := hn_cheb
      _ = (Real.log 4 + 1) * ((2 * (n : ℝ)) / Real.log (2 * n : ℝ)) := by
        push_cast; rw [mul_div_assoc]
      _ ≤ (Real.log 4 + 1) * (2 * ((n : ℝ) / Real.log (n : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hdiv_le hlog4_pos
      _ = 2 * (Real.log 4 + 1) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogn_pos.le)]
  exact hbound

/-- Erdős Problem 126 (`erdos_126.variants.IsBigO`, Erdős–Turán 1934):
`log n ≪ f(n) ≪ n / log n`. -/
theorem erdos_126_variants_IsBigO (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n :=
  ⟨log_isBigO_of_isMaximalAddFactorsCard hf, isBigO_div_log_of_isMaximalAddFactorsCard hf⟩

end Erdos126IsBigO
