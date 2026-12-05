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

次: P₅ の comb 補題を任意の幅の分子 Γ に一般化し、§3.1 の comb に使う。
Rödl の集合 X では δ' := |X|/|G| ≥ δ とし、指数の選択は下限 δ で一様に行う。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity
import AquiferMemo.InducedPath5

/-! The five-cycle case of the Erdős–Hajnal conjecture. -/

open SimpleGraph Filter Real Finset
open AquiferMemo AquiferMemo.Path5
open scoped Classical

namespace Erdos61C5Dogfood

/-- Doubling the labels identifies the five-cycle with its complement. -/
lemma cycleGraph_five_comap_compl :
    ∃ f : Fin 5 ↪ Fin 5, cycleGraph 5 = (cycleGraph 5)ᶜ.comap f := by
  let f : Fin 5 ↪ Fin 5 := ⟨fun i => 2 * i, by decide⟩
  refine ⟨f, ?_⟩
  have h : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
      2 * i ≠ 2 * j ∧ ¬ (cycleGraph 5).Adj (2 * i) (2 * j) := by decide
  ext i j
  simpa [f] using h i j

/-- Taking the complement preserves induced five-cycle freeness. -/
lemma c5_free_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ ∃ g : Fin 5 ↪ V, cycleGraph 5 = G.comap g) :
    ¬ ∃ g : Fin 5 ↪ V, cycleGraph 5 = Gᶜ.comap g := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := cycleGraph_five_comap_compl
  refine hG ⟨f.trans g, ?_⟩
  calc
    cycleGraph 5 = (cycleGraph 5)ᶜ.comap f := hf
    _ = (Gᶜ.comap g)ᶜ.comap f := by rw [hg]
    _ = G.comap (f.trans g) := by
      (rw [comap_compl_embedding G g, compl_compl]; rfl)

/-- Complementation preserves the product of the independence and clique numbers. -/
lemma indepNum_mul_cliqueNum_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Gᶜ.indepNum : ℝ) * (Gᶜ.cliqueNum : ℝ) =
      (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
  rw [indepNum_compl, cliqueNum_compl, mul_comm]

/-- Fixed-density Rödl reduction for five-cycle-free graphs, in maximum degree form.
The induced set has linear size, and the ambient graph can be complemented. -/
lemma c5_low_degree {ε : ℝ} (hε : 0 < ε) (hε₂ : ε < 1 / 2) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g) →
      ∃ X : Finset (Fin n), δ * n ≤ X.card ∧ (MaxSparse G ε X ∨ MaxSparse Gᶜ ε X) := by
  obtain ⟨δ, hδ, h⟩ := rodl (cycleGraph 5) ε hε hε₂
  refine ⟨δ, hδ, ?_⟩
  intro n G hG
  have hF : FreeOn (cycleGraph 5) G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  obtain ⟨X, -, hX, hGX⟩ := h G univ hF
  exact ⟨X, by simpa using hX, hGX⟩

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
