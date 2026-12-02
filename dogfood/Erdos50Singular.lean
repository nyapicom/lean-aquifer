/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/50.lean, Apache-2.0),
`Erdos50.erdos_50_singular`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos50-singular.md).
-/
import FormalConjectures.ErdosProblems.«50»
import AquiferMemo.Totient

/-
Proof sketch (Erdős 1939; the cover argument as in ChironTheCentaur/rh-lab-erdos50, rung R4b,
with Mertens' theorems replaced by the elementary upper bound Σ_{p<x} log p / p ≤ log x + 2).
Φ(c) = density of {n : φ(n) < c n} (Schoenberg, memo); f = Φ on [0, 1].
(1) Self-similarity. Fix a finite set P of primes and for T ⊆ P let Z_T(c) = {n : the primes of P
    dividing n are T, φ(n) < c n}; it has a density D_T(c) (Schoenberg inside a periodic set).
    For p ∈ T, Z_T(c) = p · (Z_T(c) ∪ Z_{T∖p}(c/(1 - 1/p))), so D_T(c) (p - 1) = D_{T∖p}(c/(1-1/p))
    and D_T(c) = G(c/h_T)/w_T with G = D_∅, h_T = ∏_T (1 - 1/p), w_T = ∏_T (p - 1).
    Summing over T: Φ(c) = Σ_{T ⊆ P} G(c/h_T)/w_T. As measures (Stieltjes, right limits):
    μ = Σ_T (1/w_T) · (scaling by h_T)_* λ, where λ is G's measure, λ(ℝ) = h_P, λ(1, ∞) = 0.
(2) Continuity. For c > 0 the points c/h_T are distinct (memo: S ↦ h_S injective), so
    μ{c} = Σ_T λ{c/h_T}/w_T ≤ λ(ℝ) = h_P → 0 (memo: Σ 1/p diverges). At 0: Φ(c) ≤ 2/log(1/c).
(3) Singularity. If μ = Σ_i a_i (s_i ·)_* λ with λ(1, ∞) = 0, indices G with Σ_G a ≥ κ Σ a,
    windows J_i = (s_i(1 - η_i), s_i] of total length ≤ ε and Σ_G a_i λ(-∞, 1 - η_i] ≤ ε, then the
    absolutely continuous part ν of μ is Σ a_i (s_i ·)_* λ_ac, so ν(∪ J_i) ≥ κ ν(ℝ) - ε; since
    ν ≪ Lebesgue, ν(ℝ) = 0 (κ fixed, ε → 0).
(4) Numbers. P = primes < N = y^8, G = {T ⊆ primes < y : ∏ T ≤ y^4}, η_T = 1/(y² ∏ T).
    Tail: G(1 - η) ≤ 2/(N η) (Markov on Σ_{p ∣ n, p ≥ N} 1/p, memo). Lengths: Σ_{T} 1/∏T ≤ y.
    Weight: Σ_{T ⊆ P_y} (1/w_T) Σ_{p∈T} log p = (1/h_{P_y}) Σ_{p<y} log p / p ≤ (1/h_{P_y})(log y + 2),
    so by Markov the good T carry half of 1/h_{P_y} ≥ e^{-18}/h_P (Σ_{y ≤ p < y^8} 1/p ≤ 9).
(5) Monotone Φ has derivative = Radon–Nikodym derivative a.e. (Mathlib), which is 0 a.e. by (3).
-/

namespace Erdos50SingularDogfood

/-- Erdős's theorem from the memo (`AquiferMemo.totientDist_purelySingular`): the distribution
function of `φ(n)/n` is continuous on `[0, 1]` and its derivative vanishes almost everywhere. -/
theorem erdos_50_singular (f : ℝ → ℝ) (hf : Erdos50.IsDistributionOfPhiRatio f) :
    Erdos50.IsPurelySingularOn f (Set.Icc 0 1) :=
  AquiferMemo.totientDist_purelySingular f hf

end Erdos50SingularDogfood
