/-
次: Work 節 1（`lean-worker`, `Model="flash"`）と Work 節 2（`lean-worker`, `Model="flash"`）を順に証明し、
Finish（`memo-mover` → `memo_sync.py` → `verify` → 記録・計画更新・commit）を行う。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«126»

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

/- ### Section 1: Prime-valuation halving filter and `|A| ≤ 2^|P| + 1` -/

/-- For any finite set `A : Finset ℕ`, the product of `a + b` over `A.offDiag` is nonzero
because distinct natural numbers have positive sum. -/
lemma offDiag_sum_prod_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  sorry

/-- For an odd prime `p` and any finite set `S` of positive natural numbers, there is a subset
`T ⊆ S` of size at least `|S| / 2` on which no pairwise sum gains extra `p`-adic valuation:
`v_p(a + b) ≤ min (v_p(a)) (v_p(b))` for all `a, b ∈ T`. -/
lemma exists_subset_factorization_add_le_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization p ≤ min (a.factorization p) (b.factorization p) := by
  sorry

/-- For `p = 2` and any finite set `S` of positive natural numbers, there is a subset
`T ⊆ S` of size at least `|S| / 2` on which every pairwise sum gains at most one factor of `2`:
`v_2(a + b) ≤ min (v_2(a)) (v_2(b)) + 1` for all `a, b ∈ T`. -/
lemma exists_subset_factorization_add_le_two
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization 2 ≤ min (a.factorization 2) (b.factorization 2) + 1 := by
  sorry

/-- Iterated prime-valuation halving filter: for any finite set `P` of primes and any finite set
`S` of positive natural numbers, there is `T ⊆ S` with `|S| ≤ 2^|P| * |T|` such that for all
`a, b ∈ T` and `p ∈ P`, `v_p(a + b) ≤ min (v_p(a)) (v_p(b)) + (if p = 2 then 1 else 0)`. -/
lemma exists_subset_factorization_add_le_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 ^ P.card * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ P,
        (a + b).factorization p ≤
          min (a.factorization p) (b.factorization p) + if p = 2 then 1 else 0 := by
  sorry

/-- Erdős–Turán (1934) exponential bound on the size of a set of natural numbers whose pairwise
sums have prime factors in `P`: `A.card ≤ 2 ^ ω(∏_{a ≠ b ∈ A} (a + b)) + 1`. -/
lemma card_le_two_pow_primeFactors_offDiag_sum_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  sorry

/- ### Section 2: Asymptotic bounds and main theorem -/

/-- For every `n`, the maximal guaranteed number of distinct prime factors `f n` satisfies
`Nat.clog 2 (n - 1) ≤ f n`. -/
lemma clog_pred_le_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ f n := by
  sorry

/-- Lower bound: `Real.log n =O[atTop] (f n : ℝ)`. -/
lemma log_isBigO_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ) := by
  sorry

/-- Upper bound via `Finset.range n`: `f n ≤ (2 * n).primeCounting`. -/
lemma le_primeCounting_two_mul_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    f n ≤ (2 * n).primeCounting := by
  sorry

/-- Upper bound: `(f n : ℝ) =O[atTop] (n : ℝ) / Real.log n`. -/
lemma isBigO_div_log_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => (n : ℝ) / Real.log n := by
  sorry

/-- Erdős Problem 126 (`erdos_126.variants.IsBigO`, Erdős–Turán 1934):
`log n ≪ f(n) ≪ n / log n`. -/
theorem erdos_126_variants_IsBigO (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n :=
  ⟨log_isBigO_of_isMaximalAddFactorsCard hf, isBigO_div_log_of_isMaximalAddFactorsCard hf⟩

end Erdos126IsBigO
