/-
Memo entries on complete sequences, finite Brown's criterion, and base-`d` power-sum bounds
(Aquifer dogfooding, 2026-12).
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.Rat
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Complete sequences, finite Brown's criterion for subset sums, and geometric-sum lower bounds via `Nat.clog`. -/

namespace AquiferMemo

open Finset

/-- Single-element interval extension for subset sums: if subset sums of `s` with weights
`w : ι → ℕ` cover every natural number in `[0, ∑ i ∈ s, w i]`, and `a ∉ s` satisfies
`w a ≤ (∑ i ∈ s, w i) + 1`, then subset sums of `insert a s` cover `[0, ∑ i ∈ insert a s, w i]`.
Use as the inductive step when proving completeness of a finite weighted family or sequence. -/
theorem subsetSum_insert_covers {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (w : ι → ℕ)
    (hs : ∀ n ≤ ∑ i ∈ s, w i, ∃ t ⊆ s, ∑ i ∈ t, w i = n)
    (hwa : w a ≤ (∑ i ∈ s, w i) + 1) :
    ∀ n ≤ ∑ i ∈ insert a s, w i, ∃ t ⊆ insert a s, ∑ i ∈ t, w i = n := by
  intro n hn
  rw [Finset.sum_insert ha] at hn
  by_cases hns : n ≤ ∑ i ∈ s, w i
  · obtain ⟨t, hts, htsum⟩ := hs n hns
    exact ⟨t, hts.trans (Finset.subset_insert a s), htsum⟩
  · have hn_ge : w a ≤ n := by omega
    have hsub : n - w a ≤ ∑ i ∈ s, w i := by omega
    obtain ⟨t, hts, htsum⟩ := hs (n - w a) hsub
    refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
    rw [Finset.sum_insert (fun hat => ha (hts hat)), htsum]
    omega

/-- Finite Brown's criterion for subset-sum completeness: if a finite weighted family `(U, w)`
with `w : ι → ℕ` satisfies `w x ≤ (∑ y ∈ U with w y < w x, w y) + 1` for every `x ∈ U`, then
every natural number `n ≤ ∑ x ∈ U, w x` is a subset sum of `U`. Use to show a finite set of
natural weights represents an initial interval `[0, N]` by verifying the greedy bound at each
element. -/
theorem exists_subset_sum_of_brown_condition {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (w : ι → ℕ)
    (hbrown : ∀ x ∈ U, w x ≤ (∑ y ∈ U.filter (fun y => w y < w x), w y) + 1) :
    ∀ n ≤ ∑ x ∈ U, w x, ∃ T ⊆ U, ∑ x ∈ T, w x = n := by
  suffices h : ∀ k (V : Finset ι), V.card = k →
      (∀ x ∈ V, w x ≤ (∑ y ∈ V.filter (fun y => w y < w x), w y) + 1) →
      ∀ n ≤ ∑ x ∈ V, w x, ∃ T ⊆ V, ∑ x ∈ T, w x = n from
    h U.card U rfl hbrown
  intro k
  induction k with
  | zero =>
    intro V hcard _ n hn
    rw [Finset.card_eq_zero.mp hcard] at hn ⊢
    simp only [Finset.sum_empty, Nat.le_zero] at hn
    exact ⟨∅, Finset.Subset.rfl, by simp [hn]⟩
  | succ k ih =>
    intro V hcard hV n hn
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxV, hmax⟩ := Finset.exists_max_image V w hVne
    let V' : Finset ι := V.erase x
    have hcard' : V'.card = k := by
      dsimp [V']
      rw [Finset.card_erase_of_mem hxV, hcard]
      rfl
    have hV' : ∀ y ∈ V', w y ≤ (∑ z ∈ V'.filter (fun z => w z < w y), w z) + 1 := by
      intro y hyV'
      have hyV : y ∈ V := Finset.erase_subset x V hyV'
      have hfilt : V'.filter (fun z => w z < w y) = V.filter (fun z => w z < w y) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, V']
        constructor
        · rintro ⟨⟨_, hzV⟩, hlt⟩
          exact ⟨hzV, hlt⟩
        · rintro ⟨hzV, hlt⟩
          have hzx : z ≠ x := by
            intro hzx
            subst hzx
            have := hmax y hyV
            omega
          exact ⟨⟨hzx, hzV⟩, hlt⟩
      rw [hfilt]
      exact hV y hyV
    have ihV' := ih V' hcard' hV'
    have hwx : w x ≤ (∑ y ∈ V', w y) + 1 := by
      have hsub : V.filter (fun z => w z < w x) ⊆ V' := by
        intro z hz
        simp only [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr
          ⟨fun hzx => by have hlt := hz.2; rw [hzx] at hlt; exact lt_irrefl _ hlt, hz.1⟩
      have hsum_le : ∑ z ∈ V.filter (fun z => w z < w x), w z ≤ ∑ y ∈ V', w y :=
        Finset.sum_le_sum_of_subset hsub
      exact (hV x hxV).trans (Nat.add_le_add_right hsum_le 1)
    have hcov := subsetSum_insert_covers (Finset.notMem_erase x V) w ihV' hwx
    rw [Finset.insert_erase hxV] at hcov
    exact hcov n hn

/-- Geometric-series lower bound for powers strictly below `X`: for `d ≥ 2` and `X ≥ 1`,
`((X : ℚ) - 1) * ((d : ℚ) - 1)⁻¹ ≤ ∑ i ∈ Finset.range (Nat.clog d X), ((d ^ i : ℕ) : ℚ)`.
Use to lower-bound sums of distinct powers `d^i < X` across bases `d` (e.g. in completeness of
multi-base power sums such as Erdős 124). -/
theorem sub_one_mul_inv_le_sum_pow_range_clog {d X : ℕ} (hd : 2 ≤ d) (hX : 1 ≤ X) :
    ((X : ℚ) - 1) * ((d : ℚ) - 1)⁻¹ ≤ ∑ i ∈ Finset.range (Nat.clog d X), ((d ^ i : ℕ) : ℚ) := by
  have hd1 : 1 < d := by omega
  have hd_pos : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℚ) - 1 ≠ 0 := ne_of_gt hd_pos
  have hle : ((X - 1 : ℕ) : ℚ) ≤ (d : ℚ) ^ Nat.clog d X - 1 := by
    have h1 : (X : ℚ) ≤ (d : ℚ) ^ Nat.clog d X := by exact_mod_cast Nat.le_pow_clog hd1 X
    rw [Nat.cast_sub hX, Nat.cast_one]
    linarith
  calc
    ((X : ℚ) - 1) * ((d : ℚ) - 1)⁻¹
        = ((X - 1 : ℕ) : ℚ) * ((d : ℚ) - 1)⁻¹ := by rw [Nat.cast_sub hX, Nat.cast_one]
    _ ≤ ((d : ℚ) ^ Nat.clog d X - 1) * ((d : ℚ) - 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (le_of_lt hd_pos))
    _ = ((∑ i ∈ Finset.range (Nat.clog d X), (d : ℚ) ^ i) * ((d : ℚ) - 1)) *
          ((d : ℚ) - 1)⁻¹ := by
            rw [geom_sum_mul]
    _ = ∑ i ∈ Finset.range (Nat.clog d X), (d : ℚ) ^ i := by
            rw [mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
    _ = ∑ i ∈ Finset.range (Nat.clog d X), ((d ^ i : ℕ) : ℚ) := by
            simp only [Nat.cast_pow]

end AquiferMemo
