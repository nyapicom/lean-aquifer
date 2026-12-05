/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/61.lean (Apache-2.0).
Proof plan following Chudnovsky–Scott–Seymour–Spirkl, arXiv:2102.04994, §§2–4.
Public prior proof: https://laxarchive.org/lax-54/.

Write κ(S) for the product of the independence and clique numbers on S.
Choose a least counterexample to κ(S) ≥ |S|^τ. Its proper subsets obey the bound.
Apply the fixed-density Rödl reduction, then pass to the complement if needed:
C₅ is self-complementary and κ is invariant under complementation.
Use the bipartite comb lemma and criticality (3.1) to find a stable set of teeth
with a common neighbor v and disjoint private blocks avoiding N(v).
An edge between two blocks closes an induced cycle through their teeth and v.
Sum the independence numbers over the anticomplete blocks, and bound each
block's κ below by criticality. Choose τ small enough for the sum to contradict
the original counterexample (4.4). The square root of the product gives the exponent τ/2.

次: §4.1–4.3 の低次数化を独立した補題として切り出す。
BNSS の固定密度での線形サイズの疎化と、P5 の次数による間引きの補題を確認する。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity
import AquiferMemo.InducedPath5

/-! The five-cycle case of the Erdős–Hajnal conjecture. -/

open SimpleGraph Filter Real

namespace Erdos61C5Dogfood

/-- The product form of the Erdős–Hajnal bound for induced-five-cycle-free graphs. -/
lemma c5_product :
    ∃ τ > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g) →
      (n : ℝ) ^ τ ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
  sorry

/-- The Erdős–Hajnal conjecture for the five-cycle. -/
theorem c5 : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (cycleGraph 5)
    (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨τ, hτ, hprod⟩ := c5_product
  refine ⟨τ / 2, by positivity, Filter.Eventually.of_forall ?_⟩
  intro n G hG
  have h := hprod n G hG
  have hs : ((n : ℝ) ^ (τ / 2)) ^ 2 = (n : ℝ) ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  by_contra! hfail
  obtain ⟨hi, hc⟩ := hfail
  have hgi : 0 ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
  have hgc : 0 ≤ (G.cliqueNum : ℝ) := Nat.cast_nonneg _
  have hq := mul_lt_mul_of_pos_left hc (hgi.trans_lt hi)
  have hh := (mul_le_mul_of_nonneg_right hi.le hgc).trans_lt hq
  rw [← pow_two, hs] at hh
  exact (not_lt_of_ge h) hh

end Erdos61C5Dogfood
