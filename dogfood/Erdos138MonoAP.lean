/-
Erdős Problem 138 (`Erdos138.monoAP_guarantee_set_nonempty`): Van der Waerden's theorem.
For every number of colors `r` and progression length `k`, there exists `N` such that every
`r`-coloring of `{1, ..., N}` contains a monochromatic arithmetic progression of length `k`.

次: Section 1 の 3 補題（`line_sum_eq_add_mul`, `exists_mono_ap_nat`,
`isAPOfLengthWith_nat_of_pos_step`）を `lean-worker`（`flash`）で埋め、
Finish（`AquiferMemo.Ramsey` へメモ抽出 → `memo_sync.py` → `verify L1`）を完了する。

Informal proof sketch:
1. Edge cases:
   - `r = 0`: take `N = 1`; `1 ∈ Finset.Icc 1 1` maps into `Fin 0`, vacuous via `Fin.elim0`.
   - `k = 0` (`r ≥ 1`): take `N = 1`, `c = ⟨0, hr⟩`, `ap = ∅` (`Set.IsAPOfLength.zero`).
2. Main case `r ≥ 1`, `k ≥ 1`:
   - Apply Mathlib's Hales–Jewett theorem `Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)`
     to obtain a finite dimension `ι` such that every `r`-coloring of `ι → Fin k` has a monochromatic line `l`.
   - Set `N = 1 + Fintype.card ι * (k - 1)`. The coordinate-sum map `φ f = 1 + ∑ i : ι, (f i : ℕ)`
     lands in `[1, N]` and sends any combinatorial line `l` to an arithmetic progression
     `x ↦ (1 + a) + (x : ℕ) * d` with positive step `d = #{i | l.idxFun i = none} ≥ 1`
     (`line_sum_eq_add_mul`, `exists_mono_ap_nat`).
   - Show that `{m : ℕ | ∃ j < k, a + j * d = m}` satisfies `Set.IsAPOfLengthWith (k : ℕ∞) a d`
     whenever `0 < d` (`isAPOfLengthWith_nat_of_pos_step`), and lift the monochromatic AP back to
     `Finset.Icc 1 N`.
-/
import Mathlib.Combinatorics.HalesJewett
import FormalConjectures.ErdosProblems.«138»

/-!
# Erdős Problem 138 (`monoAP_guarantee_set_nonempty`): Van der Waerden's theorem

Proof via Mathlib's Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`).
-/

open Finset

namespace Erdos138MonoAP

-- ### Section 1: Hales–Jewett reduction to finite Van der Waerden and AP bridge

/-- Evaluating the coordinate sum `∑ i, (l x i : ℕ)` along a combinatorial line `l` in `ι → Fin k`
yields a linear function `a + (x : ℕ) * d` with positive step `d` (the number of wildcard coordinates). -/
lemma line_sum_eq_add_mul {ι : Type*} [Fintype ι] {k : ℕ}
    (l : Combinatorics.Line (Fin k) ι) :
    ∃ a d : ℕ, 0 < d ∧ ∀ x : Fin k, ∑ i : ι, (l x i : ℕ) = a + (x : ℕ) * d := by
  let S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let a : ℕ := ∑ i : ι, match l.idxFun i with | none => 0 | some c => (c : ℕ)
  refine ⟨a, S.card, ?_, fun x => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  · have hcoord : ∀ i : ι, (l x i : ℕ) =
        (match l.idxFun i with | none => 0 | some c => (c : ℕ)) +
          if l.idxFun i = none then (x : ℕ) else 0 := by
      intro i
      rw [Combinatorics.Line.coe_apply]
      cases h : l.idxFun i with
      | none => simp
      | some c => simp
    simp_rw [hcoord, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]

/-- Finite Van der Waerden theorem on `[1, N]`: for every `r ≥ 1` and `k ≥ 1`, there exists `N`
such that every `r`-coloring of `ℕ` contains a monochromatic `k`-term arithmetic progression
`a, a + d, ..., a + (k - 1) * d` with `1 ≤ a`, `0 < d`, and `a + (k - 1) * d ≤ N`. -/
lemma exists_mono_ap_nat (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ c : ℕ → Fin r,
      ∃ a d : ℕ, ∃ col : Fin r,
        1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧ ∀ j < k, c (a + j * d) = col := by
  have _ := hr
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let _ : Fintype ι := hι
  refine ⟨1 + Fintype.card ι * (k - 1), fun c => ?_⟩
  let C : (ι → Fin k) → Fin r := fun f => c (1 + ∑ i : ι, (f i : ℕ))
  obtain ⟨l, col, hmono⟩ := hHJ C
  obtain ⟨a₀, d, hd, hsum⟩ := line_sum_eq_add_mul l
  refine ⟨1 + a₀, d, col, by omega, hd, ?_, fun j hj => ?_⟩
  · have hsum_top := hsum ⟨k - 1, by omega⟩
    have hle : ∑ i : ι, (l ⟨k - 1, by omega⟩ i : ℕ) ≤ Fintype.card ι * (k - 1) := by
      calc ∑ i : ι, (l ⟨k - 1, by omega⟩ i : ℕ)
          ≤ ∑ _i : ι, (k - 1) := Finset.sum_le_sum fun i _ =>
            Nat.le_sub_one_of_lt (l ⟨k - 1, by omega⟩ i).isLt
        _ = Fintype.card ι * (k - 1) := by simp [Finset.sum_const, smul_eq_mul]
    simp only at hsum_top
    omega
  · have hcx := hmono ⟨j, hj⟩
    have hsumj := hsum ⟨j, hj⟩
    simp only [C] at hcx
    rw [hsumj, ← Nat.add_assoc] at hcx
    exact hcx

/-- For any positive common difference `d > 0`, the image `{a + j * d | j < k}` has
`Set.IsAPOfLengthWith (k : ℕ∞) a d`. -/
lemma isAPOfLengthWith_nat_of_pos_step (a d k : ℕ) (hd : 0 < d) :
    ({m : ℕ | ∃ j < k, a + j * d = m}).IsAPOfLengthWith (k : ℕ∞) a d := by
  let s : Set ℕ := {m : ℕ | ∃ j < k, a + j * d = m}
  refine ⟨?_, ?_⟩
  · let f : Fin k → s := fun j => ⟨a + (j : ℕ) * d, ⟨j, j.isLt, rfl⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun j₁ j₂ h => ?_, fun ⟨m, j, hj, hmj⟩ => ⟨⟨j, hj⟩, Subtype.ext hmj⟩⟩
      have heq : a + (j₁ : ℕ) * d = a + (j₂ : ℕ) * d := congrArg Subtype.val h
      exact Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel heq))
    rw [← ENat.card_congr (Equiv.ofBijective f hf)]
    simp
  · ext m
    simp [Nat.cast_lt, smul_eq_mul]

-- ### Main theorem

/-- Van der Waerden's theorem (`Erdos138.monoAP_guarantee_set_nonempty`): for all `r, k : ℕ`,
there exists `N` such that every `r`-coloring of `Finset.Icc 1 N` contains a monochromatic
arithmetic progression of length `k`. -/
theorem erdos_138_monoAP_guarantee_set_nonempty (r k : ℕ) :
    (Erdos138.monoAP_guarantee_set r k).Nonempty := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, fun coloring => ?_⟩
    exact Fin.elim0 (coloring ⟨1, by simp⟩)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    by_cases hk : k = 0
    · subst hk
      refine ⟨1, fun coloring => ⟨⟨0, hr1⟩, ∅, ?_, by simp⟩⟩
      simp [Set.IsAPOfLength.zero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      obtain ⟨N, hN⟩ := exists_mono_ap_nat r k hr1 hk1
      refine ⟨N, fun coloring => ?_⟩
      let c : ℕ → Fin r := fun m =>
        if hm : m ∈ Finset.Icc 1 N then coloring ⟨m, hm⟩ else ⟨0, hr1⟩
      obtain ⟨a, d, col, ha, hd, hle, hcol⟩ := hN c
      have hmem : ∀ j < k, a + j * d ∈ Finset.Icc 1 N := fun j hj => by
        rw [Finset.mem_Icc]
        refine ⟨by omega, ?_⟩
        have hj' : j ≤ k - 1 := Nat.le_sub_one_of_lt hj
        calc a + j * d ≤ a + (k - 1) * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hj') a
          _ ≤ N := hle
      let ap : Set ↑(Finset.Icc 1 N : Set ℕ) :=
        {x | ∃ j, ∃ _ : j < k, (x : ℕ) = a + j * d}
      refine ⟨col, ap, ?_, ?_⟩
      · refine ⟨a, d, ?_⟩
        have himg : ((fun x : ↑(Finset.Icc 1 N : Set ℕ) => (x : ℕ)) '' ap) =
            {m : ℕ | ∃ j < k, a + j * d = m} := by
          ext m
          constructor
          · rintro ⟨x, ⟨j, hj, hx⟩, rfl⟩
            exact ⟨j, hj, hx.symm⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨⟨a + j * d, hmem j hj⟩, ⟨j, hj, rfl⟩, rfl⟩
        rw [himg]
        exact isAPOfLengthWith_nat_of_pos_step a d k hd
      · rintro ⟨m, hm⟩ ⟨j, hj, hmj⟩
        have hcj := hcol j hj
        simp only [c, hmem j hj, ↓reduceDIte] at hcj
        have hsub : (⟨m, hm⟩ : ↑(Finset.Icc 1 N : Set ℕ)) = ⟨a + j * d, hmem j hj⟩ :=
          Subtype.ext hmj
        rw [hsub]
        exact hcj

end Erdos138MonoAP
