/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/36.lean, Apache-2.0),
`Erdos36.minimum_overlap.variants.upper.MRS_1956`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12 (log: dogfood/log/2026-12-02-erdos36-mrs.md).
-/
import FormalConjectures.ErdosProblems.«36»
import AquiferMemo.Overlap

/-
Proof sketch.
- Witness (found by local search): A = {1,2,3,4,6,7,10,17,19,24,25,27,28,29,30}, B = the rest of
  [1, 30]; every overlap is ≤ 6, so M 15 ≤ 6 (Motzkin–Ralston–Selfridge found n = 15, max 6).
- Inflation: A' = {k a - i : a ∈ A, 0 ≤ i < k} (same for B) splits [1, 2nk]. For a pair
  (x, y) ∈ A' × B' with x - y = d, the offset i of x determines a - b = ⌊(d + i) / k⌋, so
  Overlap A' B' d ≤ ∑_{i<k} Overlap A B ⌊(d+i)/k⌋ ≤ k · MaxOverlap A B. Hence M (n k) ≤ k M n.
- Extension: A ∪ {2n+1}, B ∪ {2n+2} splits [1, 2n+2]; at a fixed shift the new pairs are at most
  one with x = 2n+1 and one with y = 2n+2. Hence M (n+1) ≤ M n + 2.
- So M (n₀ q + r) ≤ q M n₀ + 2 r, M N / N ≤ M n₀ / n₀ + 2 n₀ / N, and
  limsup M N / N ≤ M n₀ / n₀ for every n₀ ≥ 1. With n₀ = 15: ≤ 6/15 = 2/5.
-/

namespace Erdos36MRSDogfood

open Erdos36 Finset Filter AquiferMemo

/-- `M 15 ≤ 6` (Motzkin–Ralston–Selfridge's value, our own witness). -/
lemma M_fifteen_le : M 15 ≤ 6 := by
  let A : Finset ℤ := {1, 2, 3, 4, 6, 7, 10, 17, 19, 24, 25, 27, 28, 29, 30}
  have hAs : A ⊆ Icc (1 : ℤ) 30 := by decide
  have hu : A ∪ (Icc (1 : ℤ) 30 \ A) = Icc (1 : ℤ) (2 * (15 : ℕ)) := by
    rw [union_sdiff_of_subset hAs]; rfl
  refine (minOverlap_le_maxOverlap disjoint_sdiff hu (by decide)).trans (maxOverlap_le_of_forall ?_)
  have hwin : ∀ k ∈ Icc (-29 : ℤ) 29, Overlap A (Icc (1 : ℤ) 30 \ A) k ≤ 6 := by decide
  intro k
  by_cases hk : k ∈ Icc (-29 : ℤ) 29
  · exact hwin k hk
  · have h30 : Icc (1 : ℤ) (2 * ((15 : ℕ) : ℤ)) = Icc 1 30 := by norm_num
    rw [overlap_eq_zero_of_le_abs (n := 15) (h30 ▸ hAs) (h30 ▸ sdiff_subset)]
    · omega
    · rw [mem_Icc] at hk; rw [le_abs']; push_cast; omega

theorem MRS_1956 : atTop.limsup MinOverlapQuotient ≤ (2 : ℝ) / 5 := by
  refine (limsup_minOverlapQuotient_le (n₀ := 15) (by norm_num)).trans ?_
  have : (M 15 : ℝ) ≤ 6 := by exact_mod_cast M_fifteen_le
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  push_cast
  linarith

example : type_of% @Erdos36.minimum_overlap.variants.upper.MRS_1956 := MRS_1956

end Erdos36MRSDogfood
