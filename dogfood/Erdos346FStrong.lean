/-
Erdős Problem 346 (`erdos_346.variants.f_isAddStronglyCompleteNatSeq`):
Proof of R. L. Graham (1964), "A property of Fibonacci numbers", Fibonacci Quarterly 2(1), 1–10
(Property (C)): the sequence `f n = F_n - (-1)^n` is strongly complete (`IsAddStronglyCompleteNatSeq f`).

Informal proof sketch (Graham 1964, pp. 3–10):
- By monotonicity of `IsAddComplete`, it suffices to show `tailSet k = range (fun m => f (k + m))`
  is additively complete for every `k ≥ 5` (where `f` is positive and strictly increasing).
- Define `NoGapAbove P w x` (every integer `> x` has a member of `P` within `+0..+w`) and
  `NoGapOn P w a b` (no `w + 1` consecutive missing integers strictly inside `(a, b)`).
  `NoGapAbove P 0 x` implies `IsAddComplete P`.
- Lemma 1 (initial gap bound): For `m ≥ k + 2`, `f (m + 1) ≤ ∑ j ∈ Icc k m, f j`.
  Shifting `finSubsetSums k m` by `+ f (m + 1)` overlaps `[0, ∑_{j=k}^m f j]`, preserving
  max gap `v = ∑ j ∈ Icc k (k + 2), f j` inductively, giving `NoGapAbove (subsetSums (tailSet k)) v 0`.
- Lemma 2(a) (windows around `f z`): For any `r ≥ 1` and all sufficiently large `z`, every integer
  `f z ± y` (`y < r`) is in `subsetSums (tailSet k)`, via four explicit disjoint subset-sum
  constructions (even/odd `z`, below/above) using `∑_{i<n} f(2i+1) = n + F_{2n}` and
  `∑_{i<n} f(2i+2) = F_{2n+1} - 1 - n`.
- Lemma 2(b) (gap reduction `w → w - 1` on interiors): Assuming `NoGapAbove (subsetSums (tailSet k)) w (f h)`
  (`w > 0`, `h > k`), finite truncation (`AquiferMemo.subset_range_of_monotone_sum_lt`) and
  complementation symmetry (`AquiferMemo.exists_subset_sum_iff_compl`) around `S_r = ∑_{j=k}^r f j`
  extend the `w`-gap bound on `finSubsetSums k r` to `(f h, S_r - f h)` for all large `r`.
  Using `f(r+1) + f(r+2) = f(r+3) ± 1`, each `p ∈ finSubsetSums k r` yields an adjacent pair
  `{p + f(r+3), p + f(r+3) ± 1}` in `subsetSums (tailSet k)`, reducing the max gap to `w - 1`
  on `(f z + r', f (z + 1) - r')` for `r' = f (k + 1) + f h + 2` and all large `z`.
- Stitching Lemma 2(a) (with `r = r' + 1`) and 2(b) reduces `w` to `w - 1`; induction on `v`
  yields `w = 0`, completing the proof.
-/
import FormalConjectures.ErdosProblems.«346»
import AquiferMemo.CompleteSeq
import AquiferMemo.AdditivelyComplete

/-! Proof of Erdős Problem 346 (`variants.f_isAddStronglyCompleteNatSeq`, Graham 1964). -/

open scoped BigOperators
open Finset

namespace Erdos346FStrong

/-- Tail set `{f (k + m) | m : ℕ}` of Graham's modified Fibonacci sequence `Erdos346.f`. -/
abbrev tailSet (k : ℕ) : Set ℕ := Set.range (fun m => Erdos346.f (k + m))

/-- Finite subset sums using indices in `[k, r]`. -/
def finSubsetSums (k r : ℕ) : Set ℕ :=
  {x | ∃ T ⊆ Finset.Icc k r, ∑ i ∈ T, Erdos346.f i = x}

-- ### Section 1: Basic identities for `f`, subset-sum bridge, and Lemma 1

/-- From index `k ≥ 5` onward, `m ↦ Erdos346.f (k + m)` is strictly monotone, positive,
and unbounded. -/
lemma f_tail_props {k : ℕ} (hk : 5 ≤ k) :
    StrictMono (fun m => Erdos346.f (k + m)) ∧
    (∀ m, 0 < Erdos346.f (k + m)) ∧
    (∀ B, ∃ m, B < Erdos346.f (k + m)) := by
  have hmono : StrictMono (fun m => Erdos346.f (k + m)) := by
    intro a b hab
    have h := Erdos346.erdos_346.variants.f_strictMono (by omega : k - 4 + a < k - 4 + b)
    simpa [show 4 + (k - 4 + a) = k + a by omega,
           show 4 + (k - 4 + b) = k + b by omega] using h
  have hle : ∀ m, k + m - 1 ≤ Erdos346.f (k + m) := by
    intro m
    have hfib := Nat.le_fib_self (by omega : 5 ≤ k + m)
    dsimp [Erdos346.f]
    split_ifs <;> omega
  refine ⟨hmono, fun m => ?_, fun B => ⟨B + 2, ?_⟩⟩
  · have := hle m
    omega
  · have := hle (B + 2)
    omega

/-- Range sum identity for `Erdos346.f` (Graham 1964, p. 4), written without subtraction:
for `1 ≤ a ≤ b`,
`∑ j ∈ Icc a b, f j + (if Even b then 0 else 1) + f (a + 1) = f (b + 2) + (if Even a then 1 else 0)`. -/
lemma sum_Icc_f {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, Erdos346.f j + (if Even b then 0 else 1) + Erdos346.f (a + 1) =
      Erdos346.f (b + 2) + (if Even a then 1 else 0) := by
  have ha_sum := Erdos346.erdos_346.variants.sum_range_f a ha
  have hb_sum := Erdos346.erdos_346.variants.sum_range_f (b + 1) (by omega)
  rw [show b + 1 + 1 = b + 2 by omega] at hb_sum
  have hsplit := Finset.sum_Ico_consecutive Erdos346.f (Nat.zero_le a) (by omega : a ≤ b + 1)
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range,
      show Finset.Ico a (b + 1) = Finset.Icc a b from Finset.Ico_succ_right_eq_Icc a b] at hsplit
  simp only [Nat.even_add_one] at hb_sum
  by_cases hae : Even a <;> by_cases hbe : Even b <;>
    simp [hae, hbe] at ha_sum hb_sum ⊢ <;> omega

/-- Odd-index prefix sum: `∑ i ∈ range n, f (2 * i + 1) = n + Nat.fib (2 * n)`. -/
lemma sum_odd_f (n : ℕ) :
    ∑ i ∈ Finset.range n, Erdos346.f (2 * i + 1) = n + Nat.fib (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hodd : ¬Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hf : Erdos346.f (2 * n + 1) = Nat.fib (2 * n + 1) + 1 := by
      simp [Erdos346.f, hodd]
    have hfib : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
      exact Nat.fib_add_one (by omega)
    omega

/-- Even-index prefix sum (without subtraction):
`∑ i ∈ range n, f (2 * i + 2) + n + 1 = Nat.fib (2 * n + 1)`. -/
lemma sum_even_f (n : ℕ) :
    ∑ i ∈ Finset.range n, Erdos346.f (2 * i + 2) + n + 1 = Nat.fib (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hev : Even (2 * n + 2) := ⟨n + 1, by omega⟩
    have hf : Erdos346.f (2 * n + 2) = Nat.fib (2 * n + 2) - 1 := by
      simp [Erdos346.f, hev]
    have hpos : 0 < Nat.fib (2 * n + 2) := Nat.fib_pos.mpr (by omega)
    have hfib : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega]
      exact Nat.fib_add_one (by omega)
    omega

/-- Finite subset sums on `[k, r]` embed into `subsetSums (tailSet k)`, and coincide with
`subsetSums (tailSet k)` strictly below `f (r + 1)` (using `AquiferMemo.subset_range_of_monotone_sum_lt`). -/
lemma finSubsetSums_bridge {k r : ℕ} (hk : 5 ≤ k) (hkr : k ≤ r) :
    finSubsetSums k r ⊆ subsetSums (tailSet k) ∧
    (∀ x < Erdos346.f (r + 1), x ∈ subsetSums (tailSet k) ↔ x ∈ finSubsetSums k r) := by
  have hmono : StrictMono (fun m => Erdos346.f (k + m)) := (f_tail_props hk).1
  have hsub : finSubsetSums k r ⊆ subsetSums (tailSet k) := by
    rintro x ⟨T, hT, rfl⟩
    refine ⟨T.image Erdos346.f, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      have hik : k ≤ i := (Finset.mem_Icc.mp (hT hi)).1
      exact ⟨i - k, by simp [show k + (i - k) = i by omega]⟩
    · rw [Finset.sum_image]
      intro a ha b hb hab
      have hak : k ≤ a := (Finset.mem_Icc.mp (hT ha)).1
      have hbk : k ≤ b := (Finset.mem_Icc.mp (hT hb)).1
      have hEq : a - k = b - k := hmono.injective (by
        simpa [show k + (a - k) = a by omega, show k + (b - k) = b by omega] using hab)
      omega
  refine ⟨hsub, fun x hx => ⟨?_, fun h => hsub h⟩⟩
  rintro ⟨B, hB, rfl⟩
  let g : ℕ → ℕ := fun m => Erdos346.f (k + m)
  have hg_inj : Set.InjOn g (g ⁻¹' (B : Set ℕ)) := hmono.injective.injOn
  let M : Finset ℕ := B.preimage g hg_inj
  have hsumM : ∑ m ∈ M, g m = ∑ y ∈ B, y := by
    refine Finset.sum_preimage g B hg_inj id (fun y hy hnot => ?_)
    exfalso
    exact hnot (hB hy)
  have hlt : ∑ m ∈ M, g m < g (r + 1 - k) := by
    rw [hsumM]
    simpa [g, show k + (r + 1 - k) = r + 1 by omega] using hx
  have hM_sub : M ⊆ Finset.range (r + 1 - k) :=
    AquiferMemo.subset_range_of_monotone_sum_lt hmono.monotone hlt
  refine ⟨M.image (fun m => k + m), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
    have hm_lt : m < r + 1 - k := Finset.mem_range.mp (hM_sub hm)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    exact hsumM

/-- Graham (1964) Lemma 1: for `k ≥ 5`, `subsetSums (tailSet k)` has bounded gaps everywhere
(`NoGapAbove (subsetSums (tailSet k)) v 0` for `v = ∑ j ∈ Icc k (k + 2), f j`). -/
lemma lemma1_initial_gap {k : ℕ} (hk : 5 ≤ k) :
    ∃ v, AquiferMemo.NoGapAbove (subsetSums (tailSet k)) v 0 := by
  obtain ⟨hmono, _, hunb⟩ := f_tail_props hk
  let v : ℕ := ∑ j ∈ Finset.Icc k (k + 2), Erdos346.f j
  refine ⟨v, fun n _ => ?_⟩
  have hstep_le : ∀ m, k + 2 ≤ m → Erdos346.f (m + 1) ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j := by
    intro m hm
    have hsum := sum_Icc_f (by omega : 1 ≤ k) (by omega : k ≤ m)
    have hadd := Erdos346.erdos_346.variants.f_add_two m (by omega : 1 ≤ m)
    have hlt : Erdos346.f (k + 1) < Erdos346.f m := by
      have h := hmono (by omega : 1 < m - k)
      simpa [show k + (m - k) = m by omega] using h
    split_ifs at hsum hadd <;> omega
  have hind : ∀ m, k + 2 ≤ m →
      ∀ x ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j, ∃ j ≤ v, x + j ∈ finSubsetSums k m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro x hx
      refine ⟨v - x, Nat.sub_le v x, Finset.Icc k (k + 2), Subset.rfl, by omega⟩
    | succ m hm ih =>
      have hnot : m + 1 ∉ Finset.Icc k m := by simp
      have hIcc : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      intro x hx
      rw [hIcc] at hx
      obtain ⟨j, hjv, T, hT, hsumT⟩ := AquiferMemo.subsetSum_insert_gap hnot Erdos346.f ih
        (le_trans (hstep_le m hm) (Nat.le_succ _)) x hx
      exact ⟨j, hjv, T, hIcc ▸ hT, hsumT⟩
  obtain ⟨t, ht⟩ := hunb n
  let m := k + t + 2
  have hm : k + 2 ≤ m := by omega
  have hmem : k + t ∈ Finset.Icc k m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hn_le : n ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j :=
    le_trans (le_of_lt ht) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  obtain ⟨j, hjv, hfin⟩ := hind m hm n hn_le
  exact ⟨j, hjv, (finSubsetSums_bridge hk (by omega : k ≤ m)).1 hfin⟩

-- ### Section 2: Lemma 2(a) — contiguous windows around `f z`

/-- Odd-index `Ico` sum (without subtraction): for `m ≤ n`,
`m + Nat.fib (2 * m) + ∑ i ∈ Finset.Ico m n, Erdos346.f (2 * i + 1) = n + Nat.fib (2 * n)`. -/
lemma sum_Ico_odd_f {m n : ℕ} (hmn : m ≤ n) :
    m + Nat.fib (2 * m) + ∑ i ∈ Finset.Ico m n, Erdos346.f (2 * i + 1) = n + Nat.fib (2 * n) := by
  have h := Finset.sum_range_add_sum_Ico (fun i => Erdos346.f (2 * i + 1)) hmn
  rw [sum_odd_f, sum_odd_f] at h
  exact h

/-- Even-index `Ico` sum (without subtraction): for `m ≤ n`,
`Nat.fib (2 * m + 1) + ∑ i ∈ Finset.Ico m n, Erdos346.f (2 * i + 2) + (n - m) = Nat.fib (2 * n + 1)`. -/
lemma sum_Ico_even_f {m n : ℕ} (hmn : m ≤ n) :
    Nat.fib (2 * m + 1) + ∑ i ∈ Finset.Ico m n, Erdos346.f (2 * i + 2) + (n - m) =
      Nat.fib (2 * n + 1) := by
  have hm := sum_even_f m
  have hn := sum_even_f n
  have h := Finset.sum_range_add_sum_Ico (fun i => Erdos346.f (2 * i + 2)) hmn
  omega

/-- Lemma 2(a), Case 1 (even below): for large `n` and all `y < r`,
`f (2 * n) - y ∈ subsetSums (tailSet k)`. -/
lemma window_even_below {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n) - y ∈ subsetSums (tailSet k) := by
  obtain ⟨hmono, _, hunb⟩ := f_tail_props hk
  obtain ⟨t, ht⟩ := hunb (r + 2)
  let a := k + t
  have ht' : r + 2 < Erdos346.f a := ht
  have hka : k ≤ a := by omega
  have hfa_lt : Erdos346.f a < Erdos346.f (a + 1) := by
    have h := hmono (by omega : t < t + 1)
    simpa [a, Nat.add_assoc] using h
  have hfa1_ge : r + 2 ≤ Erdos346.f (a + 1) := by omega
  let C := Erdos346.f (a + 1) - (if Even a then 1 else 0)
  have hif : (if Even a then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hC_ge : r + 1 ≤ C := by omega
  refine ⟨C + a + 2, fun n hn y hy => ?_⟩
  let m := n + y - 1 - C
  have hm_ge : a + 1 ≤ m := by omega
  have hm1_le : m + 1 ≤ n := by omega
  have hnm : n - (m + 1) = C - y := by omega
  let S₁ : Finset ℕ := Finset.Icc a (2 * m)
  let S₂ : Finset ℕ := (Finset.Ico (m + 1) n).image (fun i => 2 * i + 1)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' := (Finset.mem_Icc.mp hx1).2
    rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
    have hi1 := (Finset.mem_Ico.mp hi).1
    omega
  have hT_sub : S₁ ∪ S₂ ⊆ Finset.Icc k (2 * n) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have := Finset.mem_Icc.mp hx1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_icc := sum_Icc_f (by omega : 1 ≤ a) (by omega : a ≤ 2 * m)
  have hev_2m : Even (2 * m) := ⟨m, by omega⟩
  simp only [hev_2m, ↓reduceIte, add_zero] at hsum_icc
  have hev_2m2 : Even (2 * m + 2) := ⟨m + 1, by omega⟩
  have hf_2m2 : Erdos346.f (2 * m + 2) = Nat.fib (2 * m + 2) - 1 := by
    simp [Erdos346.f, hev_2m2]
  have hpos_2m2 : 0 < Nat.fib (2 * m + 2) := Nat.fib_pos.mpr (by omega)
  have hsum_ico := sum_Ico_odd_f hm1_le
  rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hsum_ico
  have hev_2n : Even (2 * n) := ⟨n, by omega⟩
  have hf_2n : Erdos346.f (2 * n) = Nat.fib (2 * n) - 1 := by
    simp [Erdos346.f, hev_2n]
  have hpos_2n : 0 < Nat.fib (2 * n) := Nat.fib_pos.mpr (by omega)
  have hsum_T : ∑ j ∈ S₁ ∪ S₂, Erdos346.f j = Erdos346.f (2 * n) - y := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ hij => by omega)]
    change ∑ j ∈ Finset.Icc a (2 * m), Erdos346.f j +
        ∑ i ∈ Finset.Ico (m + 1) n, Erdos346.f (2 * i + 1) = Erdos346.f (2 * n) - y
    omega
  exact (finSubsetSums_bridge hk (by omega : k ≤ 2 * n)).1 ⟨S₁ ∪ S₂, hT_sub, hsum_T⟩

/-- Lemma 2(a), Case 2 (even above): for large `n` and all `y < r`,
`f (2 * n) + y ∈ subsetSums (tailSet k)`. -/
lemma window_even_above {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n) + y ∈ subsetSums (tailSet k) := by
  have _ := hr
  refine ⟨k + r, fun n hn y hy => ?_⟩
  let m := n - y
  have hmn : m ≤ n := by omega
  have hmk : k ≤ m := by omega
  have hnm : n - m = y := by omega
  let S : Finset ℕ := (Finset.Ico m n).image (fun i => 2 * i + 1)
  have hnot : 2 * m ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    omega
  have hT_sub : insert (2 * m) S ⊆ Finset.Icc k (2 * n) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hev_2m : Even (2 * m) := ⟨m, by omega⟩
  have hf_2m : Erdos346.f (2 * m) = Nat.fib (2 * m) - 1 := by simp [Erdos346.f, hev_2m]
  have hpos_2m : 0 < Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
  have hev_2n : Even (2 * n) := ⟨n, by omega⟩
  have hf_2n : Erdos346.f (2 * n) = Nat.fib (2 * n) - 1 := by simp [Erdos346.f, hev_2n]
  have hpos_2n : 0 < Nat.fib (2 * n) := Nat.fib_pos.mpr (by omega)
  have hsum_ico := sum_Ico_odd_f hmn
  have hsum_T : ∑ j ∈ insert (2 * m) S, Erdos346.f j = Erdos346.f (2 * n) + y := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun i _ j _ hij => by omega)]
    omega
  exact (finSubsetSums_bridge hk (by omega : k ≤ 2 * n)).1 ⟨insert (2 * m) S, hT_sub, hsum_T⟩

/-- Lemma 2(a), Case 3a (odd below): for large `n` and all `y < r`,
`f (2 * n + 1) - y ∈ subsetSums (tailSet k)`. -/
lemma window_odd_below {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n + 1) - y ∈ subsetSums (tailSet k) := by
  have _ := hr
  refine ⟨k + r, fun n hn y hy => ?_⟩
  let m := n - y
  have hmn : m ≤ n := by omega
  have hmk : k ≤ m := by omega
  have hnm : n - m = y := by omega
  let S : Finset ℕ := (Finset.Ico m n).image (fun i => 2 * i + 2)
  have hnot : 2 * m + 1 ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    omega
  have hT_sub : insert (2 * m + 1) S ⊆ Finset.Icc k (2 * n + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf_2m1 : Erdos346.f (2 * m + 1) = Nat.fib (2 * m + 1) + 1 := by
    simp [Erdos346.f]
  have hf_2n1 : Erdos346.f (2 * n + 1) = Nat.fib (2 * n + 1) + 1 := by
    simp [Erdos346.f]
  have hsum_ico := sum_Ico_even_f hmn
  have hsum_T : ∑ j ∈ insert (2 * m + 1) S, Erdos346.f j = Erdos346.f (2 * n + 1) - y := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun i _ j _ hij => by omega)]
    omega
  exact (finSubsetSums_bridge hk (by omega : k ≤ 2 * n + 1)).1
    ⟨insert (2 * m + 1) S, hT_sub, hsum_T⟩

/-- Lemma 2(a), Case 3b (odd above): for large `n` and all `y < r`,
`f (2 * n + 1) + y ∈ subsetSums (tailSet k)`. -/
lemma window_odd_above {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n + 1) + y ∈ subsetSums (tailSet k) := by
  have _ := hr
  obtain ⟨_, _, hunb⟩ := f_tail_props hk
  obtain ⟨t, ht⟩ := hunb r
  let a := k + t
  have ht' : r < Erdos346.f a := ht
  have hka : k ≤ a := by omega
  have hfa : r ≤ Erdos346.f a := by omega
  refine ⟨Erdos346.f a + a + 2, fun n hn y hy => ?_⟩
  let m := n + y - Erdos346.f a
  have hmn : m ≤ n := by omega
  have ham : a < 2 * m + 1 := by omega
  have hnm : n - m = Erdos346.f a - y := by omega
  let S : Finset ℕ := (Finset.Ico m n).image (fun i => 2 * i + 2)
  have hnot1 : 2 * m + 1 ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    omega
  have hnot2 : a ∉ insert (2 * m + 1) S := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · omega
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, hi_eq⟩
      have := (Finset.mem_Ico.mp hi).1
      omega
  have hT_sub : insert a (insert (2 * m + 1) S) ⊆ Finset.Icc k (2 * n + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_image.mp hx2 with ⟨i, hi, rfl⟩
        have := Finset.mem_Ico.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf_2m1 : Erdos346.f (2 * m + 1) = Nat.fib (2 * m + 1) + 1 := by
    simp [Erdos346.f]
  have hf_2n1 : Erdos346.f (2 * n + 1) = Nat.fib (2 * n + 1) + 1 := by
    simp [Erdos346.f]
  have hsum_ico := sum_Ico_even_f hmn
  have hsum_T : ∑ j ∈ insert a (insert (2 * m + 1) S), Erdos346.f j =
      Erdos346.f (2 * n + 1) + y := by
    rw [Finset.sum_insert hnot2, Finset.sum_insert hnot1,
        Finset.sum_image (fun i _ j _ hij => by omega)]
    omega
  exact (finSubsetSums_bridge hk (by omega : k ≤ 2 * n + 1)).1
    ⟨insert a (insert (2 * m + 1) S), hT_sub, hsum_T⟩

/-- Graham (1964) Lemma 2(a): for every `k ≥ 5` and `r ≥ 1`, all integers in
`[f z - (r - 1), f z + (r - 1)]` belong to `subsetSums (tailSet k)` for all sufficiently large `z`. -/
lemma lemma2a_windows {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ Z₀, ∀ z ≥ Z₀, ∀ y < r,
      Erdos346.f z - y ∈ subsetSums (tailSet k) ∧ Erdos346.f z + y ∈ subsetSums (tailSet k) := by
  obtain ⟨N₁, h₁⟩ := window_even_below hk hr
  obtain ⟨N₂, h₂⟩ := window_even_above hk hr
  obtain ⟨N₃, h₃⟩ := window_odd_below hk hr
  obtain ⟨N₄, h₄⟩ := window_odd_above hk hr
  refine ⟨2 * max (max N₁ N₂) (max N₃ N₄), fun z hz y hy => ?_⟩
  rcases Nat.even_or_odd z with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn : n ≥ max (max N₁ N₂) (max N₃ N₄) := by omega
    rw [show n + n = 2 * n by omega]
    exact ⟨h₁ n (by omega) y hy, h₂ n (by omega) y hy⟩
  · have hn : n ≥ max (max N₁ N₂) (max N₃ N₄) := by omega
    exact ⟨h₃ n (by omega) y hy, h₄ n (by omega) y hy⟩

-- ### Section 3: Lemma 2(b) — symmetry, gap reduction `w → w - 1`, and stitching

/-- Extending the `w`-gap bound of `finSubsetSums k r` by complementation symmetry
(`AquiferMemo.exists_subset_sum_iff_compl`) to `(f h, ∑_{j=k}^r f j - f h)` for all large `r`. -/
lemma noGapOn_finSubsetSums_symm {k h w : ℕ} (hk : 5 ≤ k) (hkh : k < h) (hw : 0 < w)
    (hgap : AquiferMemo.NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ R₀, ∀ r ≥ R₀, h ≤ r ∧ Erdos346.f h ≤ ∑ j ∈ Finset.Icc k r, Erdos346.f j ∧
      AquiferMemo.NoGapOn (finSubsetSums k r) w (Erdos346.f h)
        (∑ j ∈ Finset.Icc k r, Erdos346.f j - Erdos346.f h) := by
  have _ := hw
  obtain ⟨hmono, hpos, hunb⟩ := f_tail_props hk
  obtain ⟨t, ht⟩ := hunb (w + 3)
  refine ⟨max h (k + t + 1), fun r hr => ?_⟩
  have hhr : h ≤ r := le_trans (le_max_left _ _) hr
  have hkr : k ≤ r := by omega
  have hmem_h : h ∈ Finset.Icc k r := Finset.mem_Icc.mpr ⟨by omega, hhr⟩
  have hle_sum : Erdos346.f h ≤ ∑ j ∈ Finset.Icc k r, Erdos346.f j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem_h
  refine ⟨hhr, hle_sum, fun n hn₁ hn₂ => ?_⟩
  set S : ℕ := ∑ j ∈ Finset.Icc k r, Erdos346.f j
  have hsum_icc := sum_Icc_f (by omega : 1 ≤ k) hkr
  have hadd_r := Erdos346.erdos_346.variants.f_add_two r (by omega : 1 ≤ r)
  have hadd_rm1 := Erdos346.erdos_346.variants.f_add_two (r - 1) (by omega : 1 ≤ r - 1)
  rw [show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega] at hadd_rm1
  have hfk1_pos : 0 < Erdos346.f (k + 1) := hpos 1
  have hf_rm1 : w + 3 < Erdos346.f (r - 1) := by
    have hle := hmono.monotone (by omega : t ≤ r - 1 - k)
    have h' : Erdos346.f (k + t) ≤ Erdos346.f (r - 1) := by
      simpa [show k + (r - 1 - k) = r - 1 by omega] using hle
    omega
  have hS_bound : S + w < 2 * Erdos346.f (r + 1) := by
    split_ifs at hsum_icc hadd_r hadd_rm1 <;> omega
  by_cases hlt : n + w < Erdos346.f (r + 1)
  · obtain ⟨j, hjw, hmem⟩ := hgap n hn₁
    exact ⟨j, hjw, (finSubsetSums_bridge hk hkr).2 (n + j) (by omega) |>.mp hmem⟩
  · let m := S - (n + w)
    have hm_gt : Erdos346.f h < m := by omega
    have hm_lt : m + w < Erdos346.f (r + 1) := by omega
    obtain ⟨j', hj'w, hmem⟩ := hgap m hm_gt
    have hm_fin : m + j' ∈ finSubsetSums k r :=
      (finSubsetSums_bridge hk hkr).2 (m + j') (by omega) |>.mp hmem
    obtain ⟨_, V, hV, hsumV⟩ :=
      (AquiferMemo.exists_subset_sum_iff_compl (Finset.Icc k r) Erdos346.f (m + j')).mp hm_fin
    refine ⟨w - j', by omega, V, hV, ?_⟩
    omega

/-- Graham (1964) Lemma 2(b): for `r' = f (k + 1) + f h + 2` and all sufficiently large `z`,
`subsetSums (tailSet k)` has no gap of length `> w - 1` strictly between `f z + r'` and
`f (z + 1) - r'`. -/
lemma lemma2b_interior_gap {k h w : ℕ} (hk : 5 ≤ k) (hkh : k < h) (hw : 0 < w)
    (hgap : AquiferMemo.NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ Z₀, ∀ z ≥ Z₀,
      AquiferMemo.NoGapOn (subsetSums (tailSet k)) (w - 1)
        (Erdos346.f z + (Erdos346.f (k + 1) + Erdos346.f h + 2))
        (Erdos346.f (z + 1) - (Erdos346.f (k + 1) + Erdos346.f h + 2)) := by
  obtain ⟨R₀, hR₀⟩ := noGapOn_finSubsetSums_symm hk hkh hw hgap
  refine ⟨R₀ + 3, fun z hz => ?_⟩
  let r := z - 3
  have hrz : r + 3 = z := by omega
  have hrR₀ : R₀ ≤ r := by omega
  obtain ⟨hrh, hle_S, hgap_fin⟩ := hR₀ r hrR₀
  have hkr : k ≤ r := by omega
  set S : ℕ := ∑ j ∈ Finset.Icc k r, Erdos346.f j
  have ha_mem : Erdos346.f h ∈ finSubsetSums k r := by
    refine ⟨{h}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, hrh⟩), ?_⟩
    simp
  have hb_mem : S - Erdos346.f h ∈ finSubsetSums k r :=
    ((AquiferMemo.exists_subset_sum_iff_compl (Finset.Icc k r) Erdos346.f
      (Erdos346.f h)).mp ha_mem).2
  have hshift_base : ∀ p ∈ finSubsetSums k r,
      p + Erdos346.f (r + 3) ∈ subsetSums (tailSet k) ∧
      p + Erdos346.f (r + 1) + Erdos346.f (r + 2) ∈ subsetSums (tailSet k) := by
    rintro p ⟨T, hT, rfl⟩
    have hr1_not : r + 1 ∉ T := fun hm => by
      have := (Finset.mem_Icc.mp (hT hm)).2
      omega
    have hr2_not : r + 2 ∉ T := fun hm => by
      have := (Finset.mem_Icc.mp (hT hm)).2
      omega
    have hr3_not : r + 3 ∉ T := fun hm => by
      have := (Finset.mem_Icc.mp (hT hm)).2
      omega
    refine ⟨?_, ?_⟩
    · refine (finSubsetSums_bridge hk (by omega : k ≤ r + 3)).1 ⟨insert (r + 3) T, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (by omega) (hT hiT)
      · rw [Finset.sum_insert hr3_not]
        omega
    · have hr1_not2 : r + 1 ∉ insert (r + 2) T := by
        simp [hr1_not]
      refine (finSubsetSums_bridge hk (by omega : k ≤ r + 2)).1
        ⟨insert (r + 1) (insert (r + 2) T), ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_insert.mp hi1 with rfl | hiT
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · exact Finset.Icc_subset_Icc_right (by omega) (hT hiT)
      · rw [Finset.sum_insert hr1_not2, Finset.sum_insert hr2_not]
        omega
  have hadd_r1 := Erdos346.erdos_346.variants.f_add_two (r + 1) (by omega : 1 ≤ r + 1)
  rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at hadd_r1
  simp only [Nat.even_add_one] at hadd_r1
  have hno_wide : AquiferMemo.NoGapOn (subsetSums (tailSet k)) (w - 1)
      (Erdos346.f h + Erdos346.f (r + 3)) (S - Erdos346.f h + Erdos346.f (r + 3)) := by
    by_cases hre : Even r
    · simp only [hre, not_true_eq_false, ↓reduceIte] at hadd_r1
      refine AquiferMemo.noGapOn_pred_of_shift_sub_one hw hgap_fin hb_mem (fun p hp => ?_)
      obtain ⟨h1, h2⟩ := hshift_base p hp
      refine ⟨h1, ?_⟩
      rwa [show p + Erdos346.f (r + 3) - 1 = p + Erdos346.f (r + 1) + Erdos346.f (r + 2) by omega]
    · simp only [hre, not_false_eq_true, ↓reduceIte] at hadd_r1
      refine AquiferMemo.noGapOn_pred_of_shift_add_one hw hgap_fin ha_mem (fun p hp => ?_)
      obtain ⟨h1, h2⟩ := hshift_base p hp
      refine ⟨h1, ?_⟩
      rwa [show p + Erdos346.f (r + 3) + 1 = p + Erdos346.f (r + 1) + Erdos346.f (r + 2) by omega]
  have hsum_icc := sum_Icc_f (by omega : 1 ≤ k) hkr
  have hadd_r2 := Erdos346.erdos_346.variants.f_add_two (r + 2) (by omega : 1 ≤ r + 2)
  rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega] at hadd_r2
  have hupper : Erdos346.f (r + 4) - (Erdos346.f (k + 1) + Erdos346.f h + 2) ≤
      S - Erdos346.f h + Erdos346.f (r + 3) := by
    split_ifs at hsum_icc hadd_r2 <;> omega
  intro n hn₁ hn₂
  rw [← hrz] at hn₁
  rw [show z + 1 = r + 4 by omega] at hn₂
  exact hno_wide n (by omega) (by omega)

/-- Graham (1964) Lemma 2: stitching Lemma 2(a) and Lemma 2(b) reduces the maximum gap
beyond some `f i` from `w` to `w - 1`. -/
lemma lemma2_gap_step {k h w : ℕ} (hk : 5 ≤ k) (hkh : k < h) (hw : 0 < w)
    (hgap : AquiferMemo.NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ i > k, AquiferMemo.NoGapAbove (subsetSums (tailSet k)) (w - 1) (Erdos346.f i) := by
  let r' := Erdos346.f (k + 1) + Erdos346.f h + 2
  obtain ⟨Z₁, hZ₁⟩ := lemma2a_windows hk (by omega : 1 ≤ r' + 1)
  obtain ⟨Z₂, hZ₂⟩ := lemma2b_interior_gap hk hkh hw hgap
  let i := max (k + 1) (max Z₁ Z₂)
  refine ⟨i, by omega, fun n hn => ?_⟩
  obtain ⟨hmono, _, hunb⟩ := f_tail_props hk
  have hex : ∃ t, n ≤ Erdos346.f (i + t) := by
    obtain ⟨m, hm⟩ := hunb n
    refine ⟨m, ?_⟩
    have hle := hmono.monotone (by omega : m ≤ i - k + m)
    have h' : Erdos346.f (k + m) ≤ Erdos346.f (i + m) := by
      simpa [show k + (i - k + m) = i + m by omega] using hle
    omega
  let t := Nat.find hex
  have ht_spec : n ≤ Erdos346.f (i + t) := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    rw [ht_eq, add_zero] at ht_spec
    omega
  let z := i + (t - 1)
  have hz_ge : i ≤ z := by omega
  have hfz_lt : Erdos346.f z < n := by
    have hnot := Nat.find_min hex (by omega : t - 1 < t)
    exact Nat.lt_of_not_ge hnot
  have hnfz1 : n ≤ Erdos346.f (z + 1) := by
    simpa [z, show i + (t - 1) + 1 = i + t by omega] using ht_spec
  by_cases hlow : n ≤ Erdos346.f z + r'
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hmem := (hZ₁ z (by omega) (n - Erdos346.f z) (by omega)).2
    rwa [show Erdos346.f z + (n - Erdos346.f z) = n + 0 by omega] at hmem
  · by_cases hhigh : Erdos346.f (z + 1) - r' ≤ n + (w - 1)
    · by_cases htop : Erdos346.f (z + 1) ≤ n + (w - 1)
      · refine ⟨Erdos346.f (z + 1) - n, by omega, ?_⟩
        have hmem := (hZ₁ (z + 1) (by omega) 0 (by omega)).2
        rwa [show Erdos346.f (z + 1) + 0 = n + (Erdos346.f (z + 1) - n) by omega] at hmem
      · refine ⟨w - 1, le_rfl, ?_⟩
        have hmem := (hZ₁ (z + 1) (by omega) (Erdos346.f (z + 1) - (n + (w - 1))) (by omega)).1
        rwa [show Erdos346.f (z + 1) - (Erdos346.f (z + 1) - (n + (w - 1))) = n + (w - 1) by omega]
          at hmem
    · exact hZ₂ z (by omega) n (by omega) (by omega)

-- ### Main theorem

/-- Every tail `{f (k + m) | m : ℕ}` with `k ≥ 5` is additively complete. -/
lemma tailSet_isAddComplete {k : ℕ} (hk : 5 ≤ k) : IsAddComplete (tailSet k) := by
  obtain ⟨v, hv⟩ := lemma1_initial_gap hk
  have hstep : ∀ d : ℕ, d ≤ v →
      ∃ h > k, AquiferMemo.NoGapAbove (subsetSums (tailSet k)) (v - d) (Erdos346.f h) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨k + 1, by omega, fun n hn => hv n (by omega)⟩
    | succ d ih =>
      intro hd
      obtain ⟨h, hkh, hgap⟩ := ih (by omega)
      have hw : 0 < v - d := by omega
      obtain ⟨i, hki, hi⟩ := lemma2_gap_step hk hkh hw hgap
      refine ⟨i, hki, ?_⟩
      rwa [show v - (d + 1) = v - d - 1 by omega]
  obtain ⟨h, _, h0⟩ := hstep v le_rfl
  rw [Nat.sub_self] at h0
  exact AquiferMemo.noGapAbove_zero_imp_eventually h0

/-- **Erdős Problem 346 (`variants.f_isAddStronglyCompleteNatSeq`, Graham 1964)**:
the sequence `Erdos346.f n = F_n - (-1)^n` is strongly complete. -/
theorem erdos_346_variants_f_isAddStronglyCompleteNatSeq :
    IsAddStronglyCompleteNatSeq Erdos346.f := by
  intro n
  have hsub : tailSet (max n 5) ⊆ tailSet n := by
    rintro x ⟨m, rfl⟩
    refine ⟨max n 5 - n + m, ?_⟩
    dsimp only
    congr 1
    omega
  exact (tailSet_isAddComplete (le_max_right n 5)).mono hsub

end Erdos346FStrong
