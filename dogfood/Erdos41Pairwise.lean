/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/41.lean, Apache-2.0),
`Erdos41.erdos_41.variants.pairwise`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos41-pairwise.md).
-/
import FormalConjectures.ErdosProblems.«41»
import AquiferMemo.Sidon

/-
Proof sketch (Erdős). For an infinite Sidon set A ⊆ ℕ, liminf A(N)/√N = 0, A(N) = |A ∩ [1, N]|.
Suppose A(n) ≥ c√n for all n ≥ n₀. Fix K ≥ 2 with c²K ≥ 32, J = 4K + 1, a window length
m ≥ max(n₀, K^J) and N = m K^J (so √N ≤ m). Let B = A ∩ [1, N] and g(t) = |B ∩ [t - m, t)|.
- Sidon: Σ_t g(t)² ≤ |B| m + m² (memo), and |B| ≤ 3√N ≤ 3m (Lindström, memo): Σ g² ≤ 4m².
- Blocks x_j = m K^j (j < J), T_j = (x_j, K x_j], disjoint, inside [0, N].
  B has n_j ≥ c√(K x_j - m) - 3√x_j ≥ 4√x_j - 3√x_j = √x_j elements a with x_j < a, a + m ≤ K x_j,
  each in m windows t ∈ T_j: Σ_{T_j} g ≥ m n_j. Cauchy–Schwarz: m² x_j ≤ (m n_j)² ≤ K x_j Σ_{T_j} g²,
  so Σ_{T_j} g² ≥ m² / K.
- Summing: J m² ≤ K Σ g² ≤ 4K m² < J m². Contradiction.
So A(N) < c√N for arbitrarily large N; with 0 ≤ A(N)/√N ≤ 3 this gives liminf = 0.
-/

namespace Erdos41PairwiseDogfood

open Erdos41 AquiferMemo

/-- The pair condition of Erdős 41 (`NtupleCondition A 2`) is the Sidon property. -/
lemma isSidon_of_ntupleCondition_two {A : Set ℕ} (h : NtupleCondition A 2) : IsSidon A := by
  intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ he
  have hIJ := h {i₁, i₂} {j₁, j₂}
    (by intro i hi; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
    (by intro i hi; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
    (by simp) (by simp) (by simpa using he)
  have hm : i₁ ∈ ({j₁, j₂} : Multiset ℕ) := hIJ ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · left; exact ⟨rfl, by omega⟩
  · right; exact ⟨rfl, by omega⟩

theorem pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ).sqrt) = 0 :=
  sidon_liminf_ncard_div_sqrt_eq_zero A (isSidon_of_ntupleCondition_two hA₂)

example : type_of% @Erdos41.erdos_41.variants.pairwise := pairwise

end Erdos41PairwiseDogfood
