/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/50.lean, Apache-2.0),
`Erdos50.erdos_50_schoenberg`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos50-schoenberg.md).
-/
import FormalConjectures.ErdosProblems.«50»
import AquiferMemo.Totient

/-
Proof sketch (Schoenberg 1936; the no-atom step is the Erdős–Wintner style argument).
Fix c ∈ (0, 1] and A = {n : φ(n) < c n}; for n ≥ 1, φ(n)/n = ∏_{p ∣ n} (1 - 1/p).
For a finite set Q of primes let g_Q(n) = ∏_{p ∈ Q, p ∣ n} (1 - 1/p). It is periodic modulo ∏ Q,
so B = {n : g_Q(n) < c} has a density, and B ⊆ A ∪ {0} because φ(n)/n ≤ g_Q(n).
If n ∈ A \ B then c ≤ g_Q(n), so either
  (U) c ≤ g_Q(n) < ρ c, or
  (E) the product over the prime factors of n outside Q is < 1/ρ,
      so Σ_{p ∣ n, p ∉ Q} 1/p > τ := 1 - 1/ρ.
(E) Markov: Σ_{n < N} Σ_{p ∣ n, p ≥ y} 1/p ≤ N Σ_{p ≥ y} 1/p² ≤ 2N/y, so #E ∩ [0, N) ≤ 2N/(τ y)
    when Q contains all primes below y.
(U) Split Q = P ∪ R (P = primes below z). S ↦ ∏_{p ∈ S} (1 - 1/p) is injective on sets of primes,
    so for ρ close to 1 (depending on P only) the intervals [c/π_S, ρc/π_S), S ⊆ P, are disjoint:
    given the residue mod ∏ R, at most one pattern S of divisibility by P works. By CRT the
    density of U is ≤ max_S #{a mod ∏P : pattern S}/∏P ≤ φ(∏P)/∏P = ∏_{p ∈ P}(1 - 1/p).
Choose z with ∏_{p < z}(1 - 1/p) ≤ ε (Σ 1/p diverges), then ρ, then y with 2/(τ y) ≤ ε:
A is within 3εN of a set with a density, for every ε, so A has a density.
-/

namespace Erdos50SchoenbergDogfood

/-- Schoenberg's theorem from the memo (`AquiferMemo.hasDensity_totient_lt`): for every `c` the set
`{n : φ(n) < c n}` has a natural density; that density is the distribution function. -/
theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f :=
  ⟨fun c => (AquiferMemo.hasDensity_totient_lt c).choose,
    fun c _ => (AquiferMemo.hasDensity_totient_lt c).choose_spec⟩

end Erdos50SchoenbergDogfood
