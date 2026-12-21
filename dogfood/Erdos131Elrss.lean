import Mathlib
import FormalConjectures.ErdosProblems.«131»
import AquiferMemo.ZeroSumFree

/-!
# Erdős Problem 131 (`erdos_131.variants.elrss`): $F(N) < 3\sqrt{N} + 1$

We prove the Erdős–Lev–Rauzy–Sándor–Sárközy (1999) bound `F N < 3 * Real.sqrt N + 1` for
non-dividing subsets `A ⊆ {1, ..., N}` by reducing to Olson's (1975) theorem on zero-sum-free
subsets of finite abelian groups (`AquiferMemo.card_lt_three_mul_sqrt_of_zeroSumFree`):

For nonempty non-dividing `A ⊆ {1, ..., N}`, let `a = max A ≤ N` and `B = A \ {a} ⊆ {1, ..., a - 1}`.
The canonical map `ℕ → ZMod a` injects `B` onto a zero-sum-free subset `S ⊆ ZMod a` of size
`|A| - 1`, so `|A| = |S| + 1 < 3√a + 1 ≤ 3√N + 1`.
-/

namespace Erdos131Elrss

open Finset AquiferMemo

/-- Every non-dividing subset `A ⊆ {1, ..., N}` satisfies `|A| < 3 * √N + 1`. -/
lemma card_lt_three_mul_sqrt_add_one_of_nonDividing (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hnd : Erdos131.NonDividing A) :
    (A.card : ℝ) < 3 * Real.sqrt N + 1 := by
  by_cases hAne : A.Nonempty
  · let a := A.max' hAne
    have haA : a ∈ A := Finset.max'_mem A hAne
    have haIcc := Finset.mem_Icc.mp (hA haA)
    have ha1 : 1 ≤ a := haIcc.1
    have haN : a ≤ N := haIcc.2
    have _ : NeZero a := ⟨by omega⟩
    let B : Finset ℕ := A.erase a
    have hB_lt : ∀ b ∈ B, b < a := by
      intro b hb
      rcases Finset.mem_erase.mp hb with ⟨hbne, hbA⟩
      exact lt_of_le_of_ne (Finset.le_max' A b hbA) hbne
    let S : Finset (ZMod a) := B.image (Nat.cast : ℕ → ZMod a)
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod a) B := by
      intro x hx y hy hxy
      have hxv : ((x : ZMod a).val) = ((y : ZMod a).val) := congrArg ZMod.val hxy
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hB_lt x hx),
        Nat.mod_eq_of_lt (hB_lt y hy)] at hxv
      exact hxv
    have hS_card : S.card = B.card := Finset.card_image_of_injOn hinj
    have hA_card : A.card = B.card + 1 := (Finset.card_erase_add_one haA).symm
    have hzsf : IsZeroSumFree S := by
      intro T hTS hTne hTsum
      let U : Finset ℕ := B.filter (fun b => (b : ZMod a) ∈ T)
      have hU_sub : U ⊆ A.erase a := Finset.filter_subset _ _
      have hUT_img : U.image (Nat.cast : ℕ → ZMod a) = T := by
        ext z
        simp only [Finset.mem_image, U, Finset.mem_filter]
        constructor
        · rintro ⟨b, ⟨_, hbT⟩, rfl⟩
          exact hbT
        · intro hzT
          rcases Finset.mem_image.mp (hTS hzT) with ⟨b, hbB, rfl⟩
          exact ⟨b, ⟨hbB, hzT⟩, rfl⟩
      have hU_ne : U.Nonempty := by
        obtain ⟨z, hzT⟩ := hTne
        rw [← hUT_img] at hzT
        rcases Finset.mem_image.mp hzT with ⟨b, hbU, _⟩
        exact ⟨b, hbU⟩
      have hU_sum_cast : ((∑ b ∈ U, b : ℕ) : ZMod a) = 0 := by
        push_cast
        have hsum_eq : ∑ b ∈ U, (b : ZMod a) = ∑ x ∈ T, x := by
          conv_rhs => rw [← hUT_img]
          symm
          rw [Finset.sum_image]
          intro x hx y hy h
          exact hinj (Finset.filter_subset _ _ hx) (Finset.filter_subset _ _ hy) h
        rw [hsum_eq]
        exact hTsum
      have hdvd : a ∣ ∑ b ∈ U, b := (ZMod.natCast_eq_zero_iff (∑ b ∈ U, b) a).mp hU_sum_cast
      exact hnd a haA U hU_sub hU_ne hdvd
    have hS_lt := card_lt_three_mul_sqrt_of_zeroSumFree hzsf
    rw [ZMod.card a, hS_card] at hS_lt
    have hsqrt_le : Real.sqrt a ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast haN)
    have hA_cast : (A.card : ℝ) = (B.card : ℝ) + 1 := by exact_mod_cast hA_card
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    rw [hAne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Erdős Problem 131 (`elrss`)**: Erdős, Lev, Rauzy, Sándor, and Sárközy (1999) proved
`F(N) < 3 * √N + 1` for all `N : ℕ`. -/
theorem erdos_131_variants_elrss (N : ℕ) : (Erdos131.F N : ℝ) < 3 * Real.sqrt N + 1 := by
  obtain ⟨A, hA, hnd, hcard⟩ := Erdos131.exists_card_eq_F N
  rw [← hcard]
  exact card_lt_three_mul_sqrt_add_one_of_nonDividing N A hA hnd

end Erdos131Elrss
