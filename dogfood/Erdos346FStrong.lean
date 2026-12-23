/-
次: Work を Section 1 → 2 → 3 の順に `lean-worker` (`Model="flash"`) で証明し、完了後に Finish（`memo-mover` → `memo_sync.py` → `verify` → ログ・計画更新・コミット）へ進む。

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

/-! Proof of Erdős Problem 346 (`variants.f_isAddStronglyCompleteNatSeq`, Graham 1964). -/

open scoped BigOperators
open Finset

namespace Erdos346FStrong

/-- Tail set `{f (k + m) | m : ℕ}` of Graham's modified Fibonacci sequence `Erdos346.f`. -/
abbrev tailSet (k : ℕ) : Set ℕ := Set.range (fun m => Erdos346.f (k + m))

/-- Finite subset sums using indices in `[k, r]`. -/
def finSubsetSums (k r : ℕ) : Set ℕ :=
  {x | ∃ T ⊆ Finset.Icc k r, ∑ i ∈ T, Erdos346.f i = x}

/-- `P` has no gap of length `> w` beyond `x`: no `w + 1` consecutive integers `> x` miss `P`. -/
def NoGapAbove (P : Set ℕ) (w x : ℕ) : Prop :=
  ∀ n > x, ∃ j ≤ w, n + j ∈ P

/-- `P` has no gap of length `> w` strictly inside `(a, b)`. -/
def NoGapOn (P : Set ℕ) (w a b : ℕ) : Prop :=
  ∀ n, a < n → n + w < b → ∃ j ≤ w, n + j ∈ P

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
    ∃ v, NoGapAbove (subsetSums (tailSet k)) v 0 := by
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
      intro x hx
      have hsplit : ∑ j ∈ Finset.Icc k (m + 1), Erdos346.f j =
          ∑ j ∈ Finset.Icc k m, Erdos346.f j + Erdos346.f (m + 1) := by
        rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.insert_Ico_right_eq_Ico_succ (by omega : k ≤ m + 1),
            Finset.sum_insert (by simp),
            show Finset.Ico k (m + 1) = Finset.Icc k m from Finset.Ico_succ_right_eq_Icc k m]
        omega
      by_cases hx_le : x ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j
      · obtain ⟨j, hjv, T, hT, hsumT⟩ := ih x hx_le
        exact ⟨j, hjv, T, hT.trans (Finset.Icc_subset_Icc_right (by omega)), hsumT⟩
      · have hle_step := hstep_le m hm
        have hx' : x - Erdos346.f (m + 1) ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j := by omega
        obtain ⟨j, hjv, T, hT, hsumT⟩ := ih (x - Erdos346.f (m + 1)) hx'
        have hm1_notMem : m + 1 ∉ T := fun h => by
          have := (Finset.mem_Icc.mp (hT h)).2
          omega
        refine ⟨j, hjv, insert (m + 1) T, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiT
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · exact Finset.Icc_subset_Icc_right (by omega) (hT hiT)
        · rw [Finset.sum_insert hm1_notMem]
          omega
  obtain ⟨t, ht⟩ := hunb n
  let m := k + t + 2
  have hm : k + 2 ≤ m := by omega
  have hmem : k + t ∈ Finset.Icc k m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hn_le : n ≤ ∑ j ∈ Finset.Icc k m, Erdos346.f j :=
    le_trans (le_of_lt ht) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  obtain ⟨j, hjv, hfin⟩ := hind m hm n hn_le
  exact ⟨j, hjv, (finSubsetSums_bridge hk (by omega : k ≤ m)).1 hfin⟩

-- ### Section 2: Lemma 2(a) — contiguous windows around `f z`

/-- Lemma 2(a), Case 1 (even below): for large `n` and all `y < r`,
`f (2 * n) - y ∈ subsetSums (tailSet k)`. -/
lemma window_even_below {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n) - y ∈ subsetSums (tailSet k) := by
  sorry

/-- Lemma 2(a), Case 2 (even above): for large `n` and all `y < r`,
`f (2 * n) + y ∈ subsetSums (tailSet k)`. -/
lemma window_even_above {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n) + y ∈ subsetSums (tailSet k) := by
  sorry

/-- Lemma 2(a), Case 3a (odd below): for large `n` and all `y < r`,
`f (2 * n + 1) - y ∈ subsetSums (tailSet k)`. -/
lemma window_odd_below {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n + 1) - y ∈ subsetSums (tailSet k) := by
  sorry

/-- Lemma 2(a), Case 3b (odd above): for large `n` and all `y < r`,
`f (2 * n + 1) + y ∈ subsetSums (tailSet k)`. -/
lemma window_odd_above {k r : ℕ} (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ N₀, ∀ n ≥ N₀, ∀ y < r, Erdos346.f (2 * n + 1) + y ∈ subsetSums (tailSet k) := by
  sorry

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
    (hgap : NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ R₀, ∀ r ≥ R₀, h ≤ r ∧ Erdos346.f h ≤ ∑ j ∈ Finset.Icc k r, Erdos346.f j ∧
      NoGapOn (finSubsetSums k r) w (Erdos346.f h)
        (∑ j ∈ Finset.Icc k r, Erdos346.f j - Erdos346.f h) := by
  sorry

/-- General gap reduction (`+1` shift): if `NoGapOn A w a b` (`w > 0`), `a ∈ A`, and
`p ∈ A → p + c ∈ B ∧ p + c + 1 ∈ B`, then `NoGapOn B (w - 1) (a + c) (b + c)`. -/
lemma noGapOn_pred_of_shift_add_one {A B : Set ℕ} {w a b c : ℕ} (hw : 0 < w)
    (hgap : NoGapOn A w a b) (ha : a ∈ A) (hshift : ∀ p ∈ A, p + c ∈ B ∧ p + c + 1 ∈ B) :
    NoGapOn B (w - 1) (a + c) (b + c) := by
  sorry

/-- General gap reduction (`-1` shift): if `NoGapOn A w a b` (`w > 0`), `b ∈ A`, `1 ≤ c`, and
`p ∈ A → p + c ∈ B ∧ p + c - 1 ∈ B`, then `NoGapOn B (w - 1) (a + c) (b + c)`. -/
lemma noGapOn_pred_of_shift_sub_one {A B : Set ℕ} {w a b c : ℕ} (hw : 0 < w) (hc : 1 ≤ c)
    (hgap : NoGapOn A w a b) (hb : b ∈ A) (hshift : ∀ p ∈ A, p + c ∈ B ∧ p + c - 1 ∈ B) :
    NoGapOn B (w - 1) (a + c) (b + c) := by
  sorry

/-- Graham (1964) Lemma 2(b): for `r' = f (k + 1) + f h + 2` and all sufficiently large `z`,
`subsetSums (tailSet k)` has no gap of length `> w - 1` strictly between `f z + r'` and
`f (z + 1) - r'`. -/
lemma lemma2b_interior_gap {k h w : ℕ} (hk : 5 ≤ k) (hkh : k < h) (hw : 0 < w)
    (hgap : NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ Z₀, ∀ z ≥ Z₀,
      NoGapOn (subsetSums (tailSet k)) (w - 1)
        (Erdos346.f z + (Erdos346.f (k + 1) + Erdos346.f h + 2))
        (Erdos346.f (z + 1) - (Erdos346.f (k + 1) + Erdos346.f h + 2)) := by
  sorry

/-- Graham (1964) Lemma 2: stitching Lemma 2(a) and Lemma 2(b) reduces the maximum gap
beyond some `f i` from `w` to `w - 1`. -/
lemma lemma2_gap_step {k h w : ℕ} (hk : 5 ≤ k) (hkh : k < h) (hw : 0 < w)
    (hgap : NoGapAbove (subsetSums (tailSet k)) w (Erdos346.f h)) :
    ∃ i > k, NoGapAbove (subsetSums (tailSet k)) (w - 1) (Erdos346.f i) := by
  sorry

-- ### Main theorem

/-- Every tail `{f (k + m) | m : ℕ}` with `k ≥ 5` is additively complete. -/
lemma tailSet_isAddComplete {k : ℕ} (hk : 5 ≤ k) : IsAddComplete (tailSet k) := by
  obtain ⟨v, hv⟩ := lemma1_initial_gap hk
  have hstep : ∀ d : ℕ, d ≤ v →
      ∃ h > k, NoGapAbove (subsetSums (tailSet k)) (v - d) (Erdos346.f h) := by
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
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨Erdos346.f h + 1, fun n hn => ?_⟩
  obtain ⟨j, hj, hmem⟩ := h0 n (by omega)
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
  simpa [hj0] using hmem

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
