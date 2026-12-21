/-
次: Work 節 1〜4（`lean-worker`, `Model="flash"` 既定; 節 3 の `state_transition` / `central_interval_of_unbounded` は必要なら 2 分割または `inherit`）→ Finish（`memo-mover` で一般補題を `Memo/CompleteSeq.lean` 等へ抽出し `verify L1`）。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«348»
import AquiferMemo.CompleteSeq

/-!
# Erdős Problem 348 (`Erdos348.erdos_348`)

For which pairs of natural numbers $0 \le m < n$ does there exist a monotone sequence
$a : \mathbb{N} \to \mathbb{N}$ such that removing any $m$ indexed occurrences leaves $a$
additively complete (`IsAddCompleteNatSeq'`), while removing any $n$ indexed occurrences makes
it incomplete? Answer: `{(m, n) | m < n ∧ m ≤ 1}` (Geneson, arXiv:2609.25107, Theorem 1).

Proof sketch:
1. **Basic `updateFinset` / `prefixSums` API & $m = 0$ construction** (Section 1):
   - Deleting `s` sets `a i = 0` on `s`, so `subseqSums' (updateFinset a s 0)` equals subset sums
     over `Finset`s disjoint from `s`; completeness is antitone in `s`.
   - Prefix sums `S b j = ∑ i ∈ range j, b i` and `prefixSums b j = {∑ i ∈ U, b i | U ⊆ range j}`
     satisfy complementation `x ∈ prefixSums b j ↔ x ≤ S b j ∧ S b j - x ∈ prefixSums b j` and
     prefix containment (`x ∈ subseqSums' b ∧ x < b j → x ∈ prefixSums b j` for monotone `b`).
   - For $m = 0, n \ge 1$: take `a i = 2 ^ i`. Completeness follows from `AquiferMemo.subsetSum_insert_covers`
     by induction on `k`; deleting any `r ∈ t` makes `2 ^ k - 1` unrepresentable for all `k > r`.
2. **$m = 1$ construction via Fibonacci** (Section 2):
   - Take `a i = Nat.fib (i + 1)` (`1, 1, 2, 3, 5, 8, ...`), with `∑ i ∈ range k, a i = Nat.fib (k + 2) - 1`.
   - Deleting any 1 index `r` still satisfies Brown's condition at every step (`Nat.fib (r + 1) ≤ Nat.fib k`
     for `k > r`), so `AquiferMemo.subsetSum_insert_covers` yields completeness (`T = 0`).
   - Deleting any 2 indices `r < s` misses `x_t = Nat.fib (s + 3 + 2 * t) - Nat.fib (r + 1) - Nat.fib (s + 1)`
     for every `t : ℕ` by induction on `t`, so every `n ≥ 2` deletion fails.
3. **Central-Interval Theorem for unbounded positive monotone sequences** (Section 3, Geneson §4):
   - Let `b : ℕ → ℕ` be monotone, positive, unbounded, complete from `T ≥ 1`, with diverging prefix slack
     `S b j - b j → ∞`. Let `H = (range T).filter (· ∉ subseqSums' b)`.
   - Any missing `x ∈ [T, S b N - T] \ prefixSums b N` has a cut `x + u = S b j` with `j < N, u < T`
     (`central_cut`). If `H = ∅`, `[T, S b N - T] ⊆ prefixSums b N` follows immediately for `S b J < b N`.
   - If `H.Nonempty` (`h = H.max'`), define states `(j, N, E)` (`E ⊆ H`, `S b j - E` disjoint from
     `prefixSums b N`), normalization (`state_normalize`), the next-distinct gap bound `v - b j ≤ E.min'`
     (`state_close`), common-cut grouping (`common_cut`), and the bounded potential
     `statePot ≤ (h + 1) * (H.card + 1)`.
   - Every normalized state with sufficiently large `j` transitions (`state_transition`) to a normalized
     state with `j' ≥ M₁` and strictly larger `statePot`. Descending induction on the potential upper bound
     rules out normalized states at arbitrarily large `j`, proving `[T, S b N - T] ⊆ prefixSums b N`
     for all sufficiently large `N` (`central_interval_of_unbounded`).
4. **Impossibility of $m \ge 2$ & main theorem** (Section 4):
   - Any sequence surviving some deletion and failing all `n`-deletions is unbounded (a bounded monotone
     sequence is eventually constant `c`; `c = 0` is incomplete and `c > 0` survives deleting `n` tail copies).
   - Surviving all 1-deletions forces diverging prefix slack `S a j - a j → ∞` (`prefix_slack_unbounded`).
   - For positive unbounded `a` surviving all 2-deletions, if `a \ D` is complete (threshold `T`, weight `W`),
     re-indexing `a \ D` via `Nat.nth (· ∉ D)` and applying `central_interval_of_unbounded` yields `r > max(D, i*)`
     (where `a i* ≥ W + 2 * T`) with `[T, S a r - W - T] ⊆ prefixSums_del a D r`. Shifting any representation
     of `x - T` in the complete 2-deletion `a \ {i*, r}` by `+ T` shows `a \ (insert r D)` is complete
     (`exists_complete_enlarge_del`).
   - Dropping finitely many leading zeros of `a` reduces general `Monotone a : ℕ → ℕ` to the positive case;
     iterating `exists_complete_enlarge_del` `n` times produces an `n`-deletion that remains complete,
     contradicting the `n`-deletion failure hypothesis (`erdos348_m_le_one`).
-/

open Filter Finset
open scoped Classical

namespace Erdos348Work

/- ### Section 1: Basic `updateFinset` / `prefixSums` API & $m = 0$ construction -/

/-- Prefix sum `S b j = ∑ i ∈ Finset.range j, b i`. -/
def prefSum (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, b i

/-- Subset sums formed from indices strictly below `j`. -/
def prefixSums (b : ℕ → ℕ) (j : ℕ) : Set ℕ :=
  {x | ∃ U ⊆ Finset.range j, x = ∑ i ∈ U, b i}

/-- Characterization of `subseqSums'` after zeroing out a finite set of indices `s`:
`k` is a subsequence sum of `Function.updateFinset a s 0` iff `k` is a finite sum of `a`
over a `Finset` disjoint from `s`. -/
lemma mem_subseqSums'_updateFinset_zero_iff (a : ℕ → ℕ) (s : Finset ℕ) (k : ℕ) :
    k ∈ subseqSums' (Function.updateFinset a s 0) ↔
      ∃ B : Finset ℕ, Disjoint B s ∧ k = ∑ i ∈ B, a i := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨B \ s, disjoint_sdiff_self_left, ?_⟩
    have hsub : B \ s ⊆ B := Finset.sdiff_subset
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ i ∈ B \ (B \ s), Function.updateFinset a s 0 i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have his : i ∈ s := by
        rw [Finset.mem_sdiff, Finset.mem_sdiff] at hi
        exact by_contra fun h => hi.2 ⟨hi.1, h⟩
      simp [Function.updateFinset_def, his]
    have hkeep : ∑ i ∈ B \ s, Function.updateFinset a s 0 i = ∑ i ∈ B \ s, a i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_sdiff] at hi
      simp [Function.updateFinset_def, hi.2]
    rw [hzero, hkeep, zero_add]
  · rintro ⟨B, hBs, rfl⟩
    refine ⟨B, Finset.sum_congr rfl fun i hi => ?_⟩
    have his : i ∉ s := Finset.disjoint_left.mp hBs hi
    simp [Function.updateFinset_def, his]

/-- Additive completeness after deleting indices is antitone in the deleted set:
if `s ⊆ t` and deleting `t` leaves `a` complete, then deleting `s` also leaves `a` complete. -/
lemma isAddCompleteNatSeq'_updateFinset_anti {a : ℕ → ℕ} {s t : Finset ℕ} (hst : s ⊆ t)
    (ht : IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    IsAddCompleteNatSeq' (Function.updateFinset a s 0) := by
  refine ht.mono fun k hk => ?_
  rw [mem_subseqSums'_updateFinset_zero_iff] at hk ⊢
  rcases hk with ⟨B, hBt, rfl⟩
  exact ⟨B, hBt.mono_right hst, rfl⟩

/-- Complementation symmetry of `prefixSums`: `x ∈ prefixSums b j` iff `x ≤ prefSum b j`
and `prefSum b j - x ∈ prefixSums b j`. -/
lemma mem_prefixSums_iff_compl (b : ℕ → ℕ) (j x : ℕ) :
    x ∈ prefixSums b j ↔ x ≤ prefSum b j ∧ prefSum b j - x ∈ prefixSums b j := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hsum := Finset.sum_sdiff hU (f := b)
    change ∑ i ∈ Finset.range j \ U, b i + ∑ i ∈ U, b i = prefSum b j at hsum
    refine ⟨by omega, Finset.range j \ U, Finset.sdiff_subset, by omega⟩
  · rintro ⟨hx_le, V, hV, hVeq⟩
    have hsum := Finset.sum_sdiff hV (f := b)
    change ∑ i ∈ Finset.range j \ V, b i + ∑ i ∈ V, b i = prefSum b j at hsum
    exact ⟨Finset.range j \ V, Finset.sdiff_subset, by omega⟩

/-- Prefix containment for monotone sequences: if `b` is monotone, `x ∈ subseqSums' b`,
and `x < b j`, then any representation of `x` uses only indices `< j`, so `x ∈ prefixSums b j`. -/
lemma mem_prefixSums_of_lt {b : ℕ → ℕ} (hb : Monotone b) {j x : ℕ}
    (hx : x ∈ subseqSums' b) (hlt : x < b j) :
    x ∈ prefixSums b j := by
  rcases hx with ⟨B, rfl⟩
  refine ⟨B, fun i hi => ?_, rfl⟩
  rw [Finset.mem_range]
  by_contra hij
  have hji : j ≤ i := Nat.le_of_not_lt hij
  have hle : b i ≤ ∑ k ∈ B, b k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  exact absurd (le_trans (hb hji) hle) (not_le.mpr hlt)

/-- Prefix sum identity for powers of two: `∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m`. -/
private lemma sum_range_two_pow_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

/-- Construction for `m = 0` and any `n > 0`: the powers of two `a i = 2 ^ i` form a monotone
complete sequence (via `AquiferMemo.subsetSum_insert_covers`) that becomes incomplete after
deleting any `n ≥ 1` indices. -/
lemma erdos348_zero_exists {n : ℕ} (hn : 0 < n) :
    ∃ (a : ℕ → ℕ), Monotone a ∧
      (∀ s : Finset ℕ, s.card = 0 → IsAddCompleteNatSeq' (Function.updateFinset a s 0)) ∧
      (∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) := by
  refine ⟨fun i => 2 ^ i, fun i j hij => Nat.pow_le_pow_right (by norm_num) hij, ?_, ?_⟩
  · intro s hs
    have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs_empty
    rw [Function.updateFinset_empty]
    have hcov : ∀ m k, k ≤ ∑ i ∈ Finset.range m, 2 ^ i →
        ∃ B ⊆ Finset.range m, ∑ i ∈ B, 2 ^ i = k := by
      intro m
      induction m with
      | zero =>
          intro k hk
          simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hk
          subst hk
          exact ⟨∅, Finset.Subset.rfl, by simp⟩
      | succ m ih =>
          rw [Finset.range_add_one]
          refine AquiferMemo.subsetSum_insert_covers Finset.notMem_range_self (fun i => 2 ^ i) ih ?_
          rw [sum_range_two_pow_add_one]
    refine Filter.Eventually.of_forall fun k => ?_
    have hk_le : k ≤ ∑ i ∈ Finset.range k, 2 ^ i := by
      have := Nat.lt_two_pow_self (n := k)
      have := sum_range_two_pow_add_one k
      omega
    rcases hcov k k hk_le with ⟨B, _, hB⟩
    exact ⟨B, hB.symm⟩
  · intro t ht hcomp
    have ht_ne : t.Nonempty := Finset.card_pos.mp (ht ▸ hn)
    rcases ht_ne with ⟨r, hr⟩
    rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at hcomp
    rcases hcomp with ⟨K, hK⟩
    set k := K + r + 1
    have hrk : r < k := by omega
    have hKk : K ≤ 2 ^ k - 1 := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    have hx_mem : 2 ^ k - 1 ∈ subseqSums' (Function.updateFinset (fun i => 2 ^ i) t 0) :=
      hK (2 ^ k - 1) hKk
    rw [mem_subseqSums'_updateFinset_zero_iff] at hx_mem
    rcases hx_mem with ⟨B, hBt, hx_eq⟩
    have hB_sub : B ⊆ (Finset.range k).erase r := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact Finset.disjoint_left.mp hBt hi hr
      · have hle : 2 ^ i ≤ ∑ j ∈ B, 2 ^ j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        have hlt : 2 ^ i < 2 ^ k := by
          have : 0 < 2 ^ k := Nat.two_pow_pos k
          omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    have hsum_le : ∑ i ∈ B, 2 ^ i ≤ ∑ i ∈ (Finset.range k).erase r, 2 ^ i :=
      Finset.sum_le_sum_of_subset hB_sub
    have hr_range : r ∈ Finset.range k := Finset.mem_range.mpr hrk
    have herase : ∑ i ∈ (Finset.range k).erase r, 2 ^ i + 2 ^ r = ∑ i ∈ Finset.range k, 2 ^ i :=
      Finset.sum_erase_add _ _ hr_range
    have hrange_sum := sum_range_two_pow_add_one k
    have hpow_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    omega

/- ### Section 2: $m = 1$ construction via Fibonacci `a i = Nat.fib (i + 1)` -/

/-- Prefix sum identity for the shifted Fibonacci sequence `i ↦ Nat.fib (i + 1)`:
`∑ i ∈ Finset.range k, Nat.fib (i + 1) = Nat.fib (k + 2) - 1`. -/
lemma sum_range_fib_succ (k : ℕ) :
    ∑ i ∈ Finset.range k, Nat.fib (i + 1) = Nat.fib (k + 2) - 1 := by
  induction k with
  | zero => simp [Nat.fib_two]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
      have h2 : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      omega

/-- Deleting any single index `r` from `i ↦ Nat.fib (i + 1)` leaves an additively complete
sequence (representing every `n : ℕ`), proved via `AquiferMemo.subsetSum_insert_covers`. -/
lemma fib_succ_complete_after_one_del (r : ℕ) :
    IsAddCompleteNatSeq' (Function.updateFinset (fun i => Nat.fib (i + 1)) {r} 0) := by
  let a : ℕ → ℕ := Function.updateFinset (fun i => Nat.fib (i + 1)) {r} 0
  have hcov : ∀ k x, x ≤ ∑ i ∈ Finset.range k, a i →
      ∃ B ⊆ Finset.range k, ∑ i ∈ B, a i = x := by
    intro k
    induction k with
    | zero =>
        intro x hx
        simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hx
        subst hx
        exact ⟨∅, Finset.Subset.rfl, by simp⟩
    | succ k ih =>
        rw [Finset.range_add_one]
        refine AquiferMemo.subsetSum_insert_covers Finset.notMem_range_self a ih ?_
        rcases lt_trichotomy k r with hkr | rfl | hrk
        · have hak : a k = Nat.fib (k + 1) := by
            simp [a, Function.updateFinset_def, hkr.ne]
          have hsum : ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range k, Nat.fib (i + 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            simp [a, Function.updateFinset_def, (hi.trans hkr).ne]
          rw [hak, hsum, sum_range_fib_succ]
          have hle : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
          have hpos : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
          omega
        · have har : a k = 0 := by simp [a, Function.updateFinset_def]
          rw [har]
          exact Nat.zero_le _
        · have hak : a k = Nat.fib (k + 1) := by
            simp [a, Function.updateFinset_def, hrk.ne']
          have hr_mem : r ∈ Finset.range k := Finset.mem_range.mpr hrk
          have har : a r = 0 := by simp [a, Function.updateFinset_def]
          have h_erase_a : ∑ i ∈ Finset.range k, a i =
              ∑ i ∈ (Finset.range k).erase r, Nat.fib (i + 1) := by
            rw [← Finset.add_sum_erase _ _ hr_mem, har, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_erase] at hi
            simp [a, Function.updateFinset_def, hi.1]
          have h_erase_fib :
              ∑ i ∈ (Finset.range k).erase r, Nat.fib (i + 1) + Nat.fib (r + 1) =
                Nat.fib (k + 2) - 1 := by
            rw [Finset.sum_erase_add _ _ hr_mem, sum_range_fib_succ]
          have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
          have hle : Nat.fib (r + 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
          have hpos : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
          rw [hak, h_erase_a]
          omega
  refine Filter.Eventually.of_forall fun x => ?_
  set k := x + r + 5
  have hrk : r < k := by omega
  have hr_mem : r ∈ Finset.range k := Finset.mem_range.mpr hrk
  have har : a r = 0 := by simp [a, Function.updateFinset_def]
  have h_erase_a : ∑ i ∈ Finset.range k, a i =
      ∑ i ∈ (Finset.range k).erase r, Nat.fib (i + 1) := by
    rw [← Finset.add_sum_erase _ _ hr_mem, har, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase] at hi
    simp [a, Function.updateFinset_def, hi.1]
  have h_erase_fib :
      ∑ i ∈ (Finset.range k).erase r, Nat.fib (i + 1) + Nat.fib (r + 1) =
        Nat.fib (k + 2) - 1 := by
    rw [Finset.sum_erase_add _ _ hr_mem, sum_range_fib_succ]
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hle : Nat.fib (r + 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
  have hself : k + 1 ≤ Nat.fib (k + 1) := Nat.le_fib_self (by omega)
  have hx_le : x ≤ ∑ i ∈ Finset.range k, a i := by omega
  rcases hcov k x hx_le with ⟨B, _, hB⟩
  exact ⟨B, hB.symm⟩

/-- Deleting any two distinct indices `r < s` from `i ↦ Nat.fib (i + 1)` makes the sequence
incomplete: the values `Nat.fib (s + 3 + 2 * t) - Nat.fib (r + 1) - Nat.fib (s + 1)` are
never representable for any `t : ℕ`. -/
lemma fib_succ_not_complete_after_two_del {r s : ℕ} (hrs : r < s) :
    ¬IsAddCompleteNatSeq' (Function.updateFinset (fun i => Nat.fib (i + 1)) {r, s} 0) := by
  intro hcomp
  let x : ℕ → ℕ := fun t => Nat.fib (s + 3 + 2 * t) - Nat.fib (r + 1) - Nat.fib (s + 1)
  have hdel_le : Nat.fib (r + 1) + Nat.fib (s + 1) ≤ Nat.fib (s + 2) := by
    have h1 : Nat.fib (r + 1) ≤ Nat.fib s := Nat.fib_mono (by omega)
    have h2 : Nat.fib (s + 2) = Nat.fib s + Nat.fib (s + 1) := Nat.fib_add_two
    omega
  have hfib_lt : Nat.fib (s + 2) < Nat.fib (s + 3) := by
    have h1 : 0 < Nat.fib (s + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : Nat.fib (s + 3) = Nat.fib (s + 1) + Nat.fib (s + 2) := Nat.fib_add_two
    omega
  have hx_not_mem : ∀ t : ℕ,
      x t ∉ subseqSums' (Function.updateFinset (fun i => Nat.fib (i + 1)) {r, s} 0) := by
    intro t
    induction t with
    | zero =>
        intro hx0
        rw [mem_subseqSums'_updateFinset_zero_iff] at hx0
        rcases hx0 with ⟨B, hBdisj, hx0_eq⟩
        have hx0_lt : x 0 < Nat.fib (s + 2) := by
          have hr_pos : 0 < Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega)
          have h2 : Nat.fib (s + 3) = Nat.fib (s + 1) + Nat.fib (s + 2) := Nat.fib_add_two
          dsimp [x]
          omega
        have hB_sub : B ⊆ Finset.range (s + 1) \ {r, s} := by
          intro i hi
          rw [Finset.mem_sdiff, Finset.mem_range]
          refine ⟨?_, Finset.disjoint_left.mp hBdisj hi⟩
          by_contra hi_ge
          have hi_ge' : s + 1 ≤ i := Nat.le_of_not_lt hi_ge
          have hle1 : Nat.fib (s + 2) ≤ Nat.fib (i + 1) := Nat.fib_mono (by omega)
          have hle2 : Nat.fib (i + 1) ≤ ∑ j ∈ B, Nat.fib (j + 1) :=
            Finset.single_le_sum (f := fun j => Nat.fib (j + 1)) (fun _ _ => Nat.zero_le _) hi
          omega
        have hsub_rs : ({r, s} : Finset ℕ) ⊆ Finset.range (s + 1) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_range]
          rcases hz with rfl | rfl <;> omega
        have hsdiff := Finset.sum_sdiff hsub_rs (f := fun i => Nat.fib (i + 1))
        have hpair : ∑ i ∈ ({r, s} : Finset ℕ), Nat.fib (i + 1) =
            Nat.fib (r + 1) + Nat.fib (s + 1) := Finset.sum_pair hrs.ne
        have hrange := sum_range_fib_succ (s + 1)
        rw [hpair, hrange, show s + 1 + 2 = s + 3 from rfl] at hsdiff
        have hsum_le : ∑ i ∈ B, Nat.fib (i + 1) ≤
            ∑ i ∈ Finset.range (s + 1) \ {r, s}, Nat.fib (i + 1) :=
          Finset.sum_le_sum_of_subset hB_sub
        dsimp [x] at hx0_eq
        omega
    | succ t ih =>
        intro hx1
        rw [mem_subseqSums'_updateFinset_zero_iff] at hx1
        rcases hx1 with ⟨B, hBdisj, hx1_eq⟩
        set k := s + 3 + 2 * t
        have hsucc : s + 3 + 2 * (t + 1) = k + 2 := by omega
        have hk_ge : Nat.fib (s + 3) ≤ Nat.fib k := Nat.fib_mono (by omega)
        have hk2_ge : Nat.fib k ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
        have hx1_lt : x (t + 1) < Nat.fib (k + 2) := by
          have hr_pos : 0 < Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega)
          dsimp [x]
          rw [hsucc]
          omega
        have hB_sub : B ⊆ Finset.range (k + 1) \ {r, s} := by
          intro i hi
          rw [Finset.mem_sdiff, Finset.mem_range]
          refine ⟨?_, Finset.disjoint_left.mp hBdisj hi⟩
          by_contra hi_ge
          have hi_ge' : k + 1 ≤ i := Nat.le_of_not_lt hi_ge
          have hle1 : Nat.fib (k + 2) ≤ Nat.fib (i + 1) := Nat.fib_mono (by omega)
          have hle2 : Nat.fib (i + 1) ≤ ∑ j ∈ B, Nat.fib (j + 1) :=
            Finset.single_le_sum (f := fun j => Nat.fib (j + 1)) (fun _ _ => Nat.zero_le _) hi
          omega
        by_cases hk_mem : k ∈ B
        · have hk2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
          have herase := Finset.sum_erase_add B (fun i => Nat.fib (i + 1)) hk_mem
          have hxt_eq : ∑ i ∈ B.erase k, Nat.fib (i + 1) = x t := by
            dsimp [x] at hx1_eq ⊢
            rw [hsucc] at hx1_eq
            change _ = Nat.fib k - Nat.fib (r + 1) - Nat.fib (s + 1)
            omega
          exact ih ((mem_subseqSums'_updateFinset_zero_iff _ _ _).mpr
            ⟨B.erase k, hBdisj.mono_left (Finset.erase_subset k B), hxt_eq.symm⟩)
        · have hB_sub' : B ⊆ Finset.range k \ {r, s} := by
            intro i hi
            have hi' := hB_sub hi
            rw [Finset.mem_sdiff, Finset.mem_range] at hi' ⊢
            refine ⟨?_, hi'.2⟩
            have hne : i ≠ k := fun h => hk_mem (h ▸ hi)
            omega
          have hsub_rs : ({r, s} : Finset ℕ) ⊆ Finset.range k := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_range]
            rcases hz with rfl | rfl <;> omega
          have hsdiff := Finset.sum_sdiff hsub_rs (f := fun i => Nat.fib (i + 1))
          have hpair : ∑ i ∈ ({r, s} : Finset ℕ), Nat.fib (i + 1) =
              Nat.fib (r + 1) + Nat.fib (s + 1) := Finset.sum_pair hrs.ne
          have hrange := sum_range_fib_succ k
          rw [hpair, hrange] at hsdiff
          have hsum_le : ∑ i ∈ B, Nat.fib (i + 1) ≤
              ∑ i ∈ Finset.range k \ {r, s}, Nat.fib (i + 1) :=
            Finset.sum_le_sum_of_subset hB_sub'
          dsimp [x] at hx1_eq
          rw [hsucc] at hx1_eq
          omega
  rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at hcomp
  rcases hcomp with ⟨K, hK⟩
  set t := K + Nat.fib (r + 1) + Nat.fib (s + 1) + 5
  have hself : s + 3 + 2 * t ≤ Nat.fib (s + 3 + 2 * t) := Nat.le_fib_self (by omega)
  have hKt : K ≤ x t := by
    dsimp [x]
    omega
  exact hx_not_mem t (hK (x t) hKt)

/-- Construction for `m = 1` and any `n > 1`: `a i = Nat.fib (i + 1)` survives every 1-deletion
and fails every `n`-deletion. -/
lemma erdos348_one_exists {n : ℕ} (hn : 1 < n) :
    ∃ (a : ℕ → ℕ), Monotone a ∧
      (∀ s : Finset ℕ, s.card = 1 → IsAddCompleteNatSeq' (Function.updateFinset a s 0)) ∧
      (∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) := by
  refine ⟨fun i => Nat.fib (i + 1), fun i j hij => Nat.fib_mono (Nat.add_le_add_right hij 1),
    ?_, ?_⟩
  · intro s hs
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hs
    exact fib_succ_complete_after_one_del r
  · intro t ht hcomp
    have h2 : 2 ≤ t.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hsub : ({u, v} : Finset ℕ) ⊆ t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact fib_succ_not_complete_after_two_del hlt
        (isAddCompleteNatSeq'_updateFinset_anti hsub hcomp)
    · have hsub : ({v, u} : Finset ℕ) ⊆ t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact fib_succ_not_complete_after_two_del hgt
        (isAddCompleteNatSeq'_updateFinset_anti hsub hcomp)

/- ### Section 3: Central-Interval Theorem for unbounded positive monotone sequences -/

/-- A state `(j, N, E)` in Geneson's potential argument: `j < N`, `E` is a nonempty subset of
the globally missing set `H`, and every `prefSum b j - e` (`e ∈ E`) lies outside `prefixSums b N`. -/
def IsState (b : ℕ → ℕ) (H : Finset ℕ) (j N : ℕ) (E : Finset ℕ) : Prop :=
  j < N ∧ E.Nonempty ∧ E ⊆ H ∧ ∀ e ∈ E, e ≤ prefSum b j ∧ prefSum b j - e ∉ prefixSums b N

/-- A normalized state is either distinct (`b j < b (N - 1)`) or constant (`b j = b (N - 1)`)
and starts at the beginning of its constant block (`j = 0 ∨ b (j - 1) < b j`). -/
def IsNormState (b : ℕ → ℕ) (H : Finset ℕ) (j N : ℕ) (E : Finset ℕ) : Prop :=
  IsState b H j N E ∧ (b j < b (N - 1) ∨ (b j = b (N - 1) ∧ (j = 0 ∨ b (j - 1) < b j)))

/-- Potential of a state `(j, N, E)` with parameter `h` (the maximum of `H`):
`(h + 1) * (E.card + 1)` if distinct, and `(h + 1) * E.card + E.min'` if constant. -/
def statePot (b : ℕ → ℕ) (h j N : ℕ) (E : Finset ℕ) : ℕ :=
  if b j < b (N - 1) then (h + 1) * (E.card + 1)
  else (h + 1) * E.card + if hE : E.Nonempty then E.min' hE else 0

/-- Monotonicity of prefix sums for `ℕ`-valued sequences. -/
private lemma prefSum_mono (b : ℕ → ℕ) : Monotone (prefSum b) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-- Recurrence for prefix sums: `prefSum b (j + 1) = prefSum b j + b j`. -/
private lemma prefSum_succ (b : ℕ → ℕ) (j : ℕ) : prefSum b (j + 1) = prefSum b j + b j :=
  Finset.sum_range_succ b j

/-- Monotonicity of `prefixSums` in the cutoff index. -/
private lemma prefixSums_mono {b : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) :
    prefixSums b i ⊆ prefixSums b j := by
  rintro x ⟨U, hU, rfl⟩
  exact ⟨U, hU.trans (Finset.range_mono hij), rfl⟩

/-- Cut lemma (`lem:cut`): if `b` is monotone and represents every integer `≥ T`, then any
`x ∈ [T, prefSum b N - T]` missing from `prefixSums b N` has the form `x + u = prefSum b j`
for some `j < N` and `u < T`. -/
lemma central_cut {b : ℕ → ℕ} {T N x : ℕ} (hb : Monotone b)
    (hT : ∀ y, T ≤ y → y ∈ subseqSums' b) (hx_lo : T ≤ x) (hx_hi : x + T ≤ prefSum b N)
    (hx_not : x ∉ prefixSums b N) :
    ∃ j < N, ∃ u < T, x + u = prefSum b j := by
  have _ := hx_lo
  have hex : ∃ k, x ≤ prefSum b k := ⟨N, by omega⟩
  let j := Nat.find hex
  have hj_le : j ≤ N := Nat.find_min' hex (by omega)
  have hj_ge : x ≤ prefSum b j := Nat.find_spec hex
  have hj_min : ∀ k < j, prefSum b k < x := fun k hk => lt_of_not_ge (Nat.find_min hex hk)
  have hj_pos : 0 < j := by
    by_contra hj0
    have h0 : j = 0 := by omega
    rw [h0, prefSum, Finset.range_zero, Finset.sum_empty] at hj_ge
    have hx0 : x = 0 := by omega
    exact hx_not ⟨∅, Finset.empty_subset _, by simp [hx0]⟩
  have hj_lt : j < N := by
    by_contra hj_geN
    have hjN : j = N := by omega
    have hN_pos : 0 < N := by omega
    have hprev : prefSum b (N - 1) < x := hj_min (N - 1) (by omega)
    have hN_eq := prefSum_succ b (N - 1)
    rw [Nat.sub_add_cancel hN_pos] at hN_eq
    set y := prefSum b N - x
    have hy_lt : y < b N := by
      have hmono := hb (show N - 1 ≤ N by omega)
      omega
    have hy_ge : T ≤ y := by omega
    have hy_mem : y ∈ prefixSums b N := mem_prefixSums_of_lt hb (hT y hy_ge) hy_lt
    have hx_mem : x ∈ prefixSums b N :=
      (mem_prefixSums_iff_compl b N x).mpr ⟨by omega, hy_mem⟩
    exact hx_not hx_mem
  set u := prefSum b j - x
  have hu_lt : u < T := by
    by_contra hu_ge
    have hu_ge' : T ≤ u := Nat.le_of_not_lt hu_ge
    have hj_prev : prefSum b (j - 1) < x := hj_min (j - 1) (by omega)
    have hj_eq := prefSum_succ b (j - 1)
    rw [Nat.sub_add_cancel hj_pos] at hj_eq
    have hu_lt_bj : u < b j := by
      have hmono := hb (show j - 1 ≤ j by omega)
      omega
    have hu_mem : u ∈ prefixSums b j := mem_prefixSums_of_lt hb (hT u hu_ge') hu_lt_bj
    have hx_mem_j : x ∈ prefixSums b j :=
      (mem_prefixSums_iff_compl b j x).mpr ⟨hj_ge, hu_mem⟩
    exact hx_not (prefixSums_mono (le_of_lt hj_lt) hx_mem_j)
  exact ⟨j, hj_lt, u, hu_lt, by omega⟩

/-- State normalization: any constant state `(j, N, E)` whose block start `p` (least index with
`b p = b j`) satisfies `∀ e ∈ E, e ≤ prefSum b p` normalizes to `(p, p + 1, E)`, preserving `E`
and `statePot`. -/
lemma state_normalize {b : ℕ → ℕ} {H : Finset ℕ} {j N : ℕ} {E : Finset ℕ}
    (hb : Monotone b) (hst : IsState b H j N E) (_hconst : b j = b (N - 1)) :
    let p := Nat.find (⟨j, rfl⟩ : ∃ r, b r = b j)
    (∀ e ∈ E, e ≤ prefSum b p) →
      IsNormState b H p (p + 1) E ∧ b p = b j ∧ p ≤ j := by
  dsimp only [IsNormState, IsState]
  intro hp_le
  set p := Nat.find (⟨j, rfl⟩ : ∃ r, b r = b j)
  have hp_eq : b p = b j := Nat.find_spec (⟨j, rfl⟩ : ∃ r, b r = b j)
  have hp_le_j : p ≤ j := Nat.find_min' (⟨j, rfl⟩ : ∃ r, b r = b j) rfl
  have hp_start : p = 0 ∨ b (p - 1) < b p := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · exact Or.inl hp0
    · right
      have hne : b (p - 1) ≠ b j :=
        Nat.find_min (⟨j, rfl⟩ : ∃ r, b r = b j) (by omega)
      have hle : b (p - 1) ≤ b p := hb (by omega)
      omega
  refine ⟨⟨⟨Nat.lt_succ_self p, hst.2.1, hst.2.2.1, fun e he => ⟨hp_le e he, ?_⟩⟩,
    Or.inr ⟨rfl, hp_start⟩⟩, hp_eq, hp_le_j⟩
  rintro ⟨U, hU_sub, hU_eq⟩
  rcases hst with ⟨hjN, _, _, hst_e⟩
  obtain ⟨he_le_j, he_not⟩ := hst_e e he
  have hU_eq' : ∑ i ∈ U, b i = prefSum b p - e := hU_eq.symm
  have he_p : e ≤ prefSum b p := hp_le e he
  by_cases hpU : p ∈ U
  · have hU_erase : U.erase p ⊆ Finset.range p := by
      intro i hi
      rw [Finset.mem_erase] at hi
      have hir := Finset.mem_range.mp (hU_sub hi.2)
      exact Finset.mem_range.mpr (by omega)
    have hdisj : Disjoint (U.erase p) (Finset.Ico p (j + 1)) := by
      rw [Finset.disjoint_left]
      intro i hi hIco
      have hip := Finset.mem_range.mp (hU_erase hi)
      rw [Finset.mem_Ico] at hIco
      omega
    have hV_sub : U.erase p ∪ Finset.Ico p (j + 1) ⊆ Finset.range N := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiU | hiI
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hU_erase hiU)) (by omega))
      · rw [Finset.mem_Ico] at hiI
        exact Finset.mem_range.mpr (by omega)
    have herase := Finset.sum_erase_add U b hpU
    have hIco_sum := Finset.sum_range_add_sum_Ico b (show p ≤ j + 1 by omega)
    change prefSum b p + ∑ i ∈ Finset.Ico p (j + 1), b i = prefSum b (j + 1) at hIco_sum
    have hsucc := prefSum_succ b j
    have hV_sum : ∑ i ∈ U.erase p ∪ Finset.Ico p (j + 1), b i = prefSum b j - e := by
      rw [Finset.sum_union hdisj]
      omega
    exact he_not ⟨U.erase p ∪ Finset.Ico p (j + 1), hV_sub, hV_sum.symm⟩
  · have hU_range : U ⊆ Finset.range p := by
      intro i hi
      have hir := Finset.mem_range.mp (hU_sub hi)
      have hne : i ≠ p := fun h => hpU (h ▸ hi)
      exact Finset.mem_range.mpr (by omega)
    have hdisj : Disjoint U (Finset.Ico p j) := by
      rw [Finset.disjoint_left]
      intro i hi hIco
      have hip := Finset.mem_range.mp (hU_range hi)
      rw [Finset.mem_Ico] at hIco
      omega
    have hV_sub : U ∪ Finset.Ico p j ⊆ Finset.range N := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiU | hiI
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hU_range hiU)) (by omega))
      · rw [Finset.mem_Ico] at hiI
        exact Finset.mem_range.mpr (by omega)
    have hIco_sum := Finset.sum_range_add_sum_Ico b hp_le_j
    change prefSum b p + ∑ i ∈ Finset.Ico p j, b i = prefSum b j at hIco_sum
    have hV_sum : ∑ i ∈ U ∪ Finset.Ico p j, b i = prefSum b j - e := by
      rw [Finset.sum_union hdisj]
      omega
    exact he_not ⟨U ∪ Finset.Ico p j, hV_sub, hV_sum.symm⟩

/-- Next-distinct gap bound (`lem:close`): for an unbounded monotone sequence `b` complete from
`T`, with `H = (range T).filter (· ∉ subseqSums' b)`, any state `(j, N, E)` with `T ≤ b j`
satisfies `b k - b j ≤ e` for every `e ∈ E`, where `k` is the least index with `b j < b k`. -/
lemma state_close {b : ℕ → ℕ} {T j N : ℕ} {E : Finset ℕ}
    (hb : Monotone b) (hunb : ∀ B, ∃ i, B < b i)
    (hT : ∀ y, T ≤ y → y ∈ subseqSums' b)
    (hH_sub : ∀ e ∈ E, e ∉ subseqSums' b)
    (hst : IsState b ((Finset.range T).filter (fun u => u ∉ subseqSums' b)) j N E)
    (hbj : T ≤ b j) :
    let k := Nat.find (hunb (b j))
    b j < b k ∧ ∀ e ∈ E, b k - b j ≤ e := by
  dsimp only
  set k := Nat.find (hunb (b j))
  have hjk_val : b j < b k := Nat.find_spec (hunb (b j))
  refine ⟨hjk_val, fun e he => ?_⟩
  by_contra hlt
  have hlt' : b j + e < b k := by omega
  set x := b j + e
  have hx_ge : T ≤ x := by omega
  obtain ⟨U, hU_sub, hU_eq⟩ := mem_prefixSums_of_lt hb (hT x hx_ge) hlt'
  by_cases hex : ∃ i ∈ U, b i = b j
  · rcases hex with ⟨i, hiU, hibj⟩
    have herase := Finset.sum_erase_add U b hiU
    have he_eq : e = ∑ t ∈ U.erase i, b t := by omega
    exact hH_sub e he ⟨U.erase i, he_eq⟩
  · push Not at hex
    have hU_j : U ⊆ Finset.range j := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp (hU_sub hi)
      have hle : b i ≤ b j := not_lt.mp (Nat.find_min (hunb (b j)) hik)
      have hlt_bj : b i < b j := lt_of_le_of_ne hle (hex i hi)
      rw [Finset.mem_range]
      by_contra hij
      exact absurd (hb (Nat.le_of_not_lt hij)) (not_le.mpr hlt_bj)
    have hx_pref_j : x ∈ prefixSums b j := ⟨U, hU_j, hU_eq⟩
    obtain ⟨hx_le, V, hV_sub, hV_eq⟩ := (mem_prefixSums_iff_compl b j x).mp hx_pref_j
    have hj_not_V : j ∉ V := fun hjV => Nat.lt_irrefl j (Finset.mem_range.mp (hV_sub hjV))
    have hV_ins : insert j V ⊆ Finset.range N := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiV
      · exact Finset.mem_range.mpr hst.1
      · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hV_sub hiV)) hst.1)
    have hsum_ins : ∑ i ∈ insert j V, b i = prefSum b j - e := by
      rw [Finset.sum_insert hj_not_V]
      omega
    exact (hst.2.2.2 e he).2 ⟨insert j V, hV_ins, hsum_ins.symm⟩

/-- Common-cut grouping (`lem:common`): if `J` covers all representable `u < T` and satisfies
`3 * h < b J`, then any nonempty `R` disjoint from `prefixSums b j` with
`max T (prefSum b J) < R.min'`, `R.max' + T ≤ prefSum b j`, and diameter `≤ 2 * h` aligns on a
single cut `l` (`J < l < j`) as `R = prefSum b l - E'` with `E' ⊆ H`, `E'.card = R.card`,
`R.min' ≤ prefSum b l`, and `IsState b H l j E'`. -/
lemma common_cut {b : ℕ → ℕ} {T h J j : ℕ} {R : Finset ℕ}
    (hb : Monotone b) (hT : ∀ y, T ≤ y → y ∈ subseqSums' b)
    (hH_le : ∀ u < T, u ∉ subseqSums' b → u ≤ h)
    (hJ_cov : ∀ u < T, u ∈ subseqSums' b → u ∈ prefixSums b J)
    (hJ_big : 3 * h < b J)
    (hR : R.Nonempty) (hR_miss : ∀ x ∈ R, x ∉ prefixSums b j)
    (hR_lo : max T (prefSum b J) < R.min' hR)
    (hR_hi : R.max' hR + T ≤ prefSum b j)
    (hR_diam : R.max' hR - R.min' hR ≤ 2 * h) :
    ∃ l, J < l ∧ l < j ∧ ∃ E' : Finset ℕ,
      IsState b ((Finset.range T).filter (fun u => u ∉ subseqSums' b)) l j E' ∧
      E'.card = R.card ∧ R.min' hR ≤ prefSum b l ∧
      (∀ x, x ∈ R ↔ ∃ e ∈ E', e ≤ prefSum b l ∧ prefSum b l - e = x) := by
  have hcut : ∀ x ∈ R, ∃ l u, l < j ∧ u < T ∧ u ∉ subseqSums' b ∧ J < l ∧ x + u = prefSum b l := by
    intro x hx
    have hx_min := Finset.min'_le R x hx
    have hx_max := Finset.le_max' R x hx
    obtain ⟨l, hlj, u, huT, hxu⟩ :=
      central_cut hb hT (by omega : T ≤ x) (by omega : x + T ≤ prefSum b j) (hR_miss x hx)
    have hJl : J < l := by
      have hlt : prefSum b J < prefSum b l := by omega
      by_contra hle
      exact absurd (prefSum_mono b (Nat.le_of_not_lt hle)) (not_le.mpr hlt)
    have hu_not : u ∉ subseqSums' b := by
      intro hu_sub
      have hu_prefl : u ∈ prefixSums b l :=
        prefixSums_mono (le_of_lt hJl) (hJ_cov u huT hu_sub)
      have hx_prefl : x ∈ prefixSums b l :=
        (mem_prefixSums_iff_compl b l x).mpr ⟨by omega, by rwa [show prefSum b l - x = u by omega]⟩
      exact hR_miss x hx (prefixSums_mono (le_of_lt hlj) hx_prefl)
    exact ⟨l, u, hlj, huT, hu_not, hJl, hxu⟩
  set x₀ := R.min' hR
  have hx₀ : x₀ ∈ R := Finset.min'_mem R hR
  obtain ⟨l, u₀, hlj, hu₀T, hu₀_not, hJl, hx₀_eq⟩ := hcut x₀ hx₀
  have hdiff_gt : ∀ {a c : ℕ}, J < a → a < c → 3 * h < prefSum b c - prefSum b a := by
    intro a c hJa hac
    have hsum := Finset.sum_range_add_sum_Ico b (le_of_lt hac)
    have ha_mem : a ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨le_rfl, hac⟩
    have hle := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) ha_mem
    change prefSum b a + ∑ i ∈ Finset.Ico a c, b i = prefSum b c at hsum
    have hba : 3 * h < b a := lt_of_lt_of_le hJ_big (hb (le_of_lt hJa))
    omega
  have h_same : ∀ y ∈ R, ∃ u < T, u ∉ subseqSums' b ∧ y + u = prefSum b l := by
    intro y hy
    obtain ⟨l', u', _, hu'T, hu'_not, hJl', hy_eq⟩ := hcut y hy
    have hl'l : l' = l := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap := hdiff_gt hJl' hlt
        have hu₀_le := hH_le u₀ hu₀T hu₀_not
        have hy_ge := Finset.min'_le R y hy
        omega
      · have hgap := hdiff_gt hJl hgt
        have hu'_le := hH_le u' hu'T hu'_not
        have hy_ge := Finset.min'_le R y hy
        have hy_le := Finset.le_max' R y hy
        omega
    exact ⟨u', hu'T, hu'_not, hl'l ▸ hy_eq⟩
  let E' := R.image (fun x => prefSum b l - x)
  refine ⟨l, hJl, hlj, E', ⟨hlj, hR.image _, ?_, ?_⟩, ?_, by omega, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hxR, rfl⟩
    obtain ⟨u, huT, hu_not, hxu⟩ := h_same x hxR
    rw [Finset.mem_filter, Finset.mem_range]
    have heu : prefSum b l - x = u := by omega
    rw [heu]
    exact ⟨huT, hu_not⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨x, hxR, rfl⟩
    obtain ⟨u, _, _, hxu⟩ := h_same x hxR
    refine ⟨by omega, ?_⟩
    rw [show prefSum b l - (prefSum b l - x) = x by omega]
    exact hR_miss x hxR
  · refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
    obtain ⟨u₁, _, _, h₁⟩ := h_same x₁ hx₁
    obtain ⟨u₂, _, _, h₂⟩ := h_same x₂ hx₂
    omega
  · intro x
    constructor
    · intro hxR
      obtain ⟨u, _, _, hxu⟩ := h_same x hxR
      exact ⟨prefSum b l - x, Finset.mem_image_of_mem _ hxR, by omega, by omega⟩
    · rintro ⟨e, he, _, rfl⟩
      rcases Finset.mem_image.mp he with ⟨y, hyR, rfl⟩
      obtain ⟨u, _, _, hyu⟩ := h_same y hyR
      rwa [show prefSum b l - (prefSum b l - y) = y by omega]

/-- One state transition (distinct or normalized constant): given any target cutoff `M₁`, there
exists `M` such that every normalized state `(j, N, E)` with `j ≥ M` transitions to a normalized
state `(j', N', E')` with `j' ≥ M₁` and strictly larger `statePot`. -/
lemma state_transition {b : ℕ → ℕ} {T : ℕ}
    (hb : Monotone b) (hpos : ∀ i, 0 < b i) (hunb : ∀ B, ∃ i, B < b i)
    (hT : ∀ y, T ≤ y → y ∈ subseqSums' b)
    (hslack : ∀ C, ∃ K, ∀ j ≥ K, C + b j ≤ prefSum b j)
    (hH : ((Finset.range T).filter (fun u => u ∉ subseqSums' b)).Nonempty)
    (M₁ : ℕ) :
    let H := (Finset.range T).filter (fun u => u ∉ subseqSums' b)
    let h := H.max' hH
    ∃ M, ∀ j ≥ M, ∀ N E, IsNormState b H j N E →
      ∃ j' ≥ M₁, ∃ N' E', IsNormState b H j' N' E' ∧
        statePot b h j N E < statePot b h j' N' E' := by
  sorry

/-- Central-Interval Theorem (`thm:central`, unbounded positive monotone case): if `b` is
monotone, positive, unbounded, complete from `T`, and has diverging prefix slack
`prefSum b j - b j → ∞`, then `[T, prefSum b N - T] ⊆ prefixSums b N` for all sufficiently
large `N`. -/
lemma central_interval_of_unbounded {b : ℕ → ℕ} {T : ℕ}
    (hb : Monotone b) (hpos : ∀ i, 0 < b i) (hunb : ∀ B, ∃ i, B < b i)
    (hT : ∀ y, T ≤ y → y ∈ subseqSums' b)
    (hslack : ∀ C, ∃ K, ∀ j ≥ K, C + b j ≤ prefSum b j) :
    ∃ J, ∀ N ≥ J, ∀ x, T ≤ x → x + T ≤ prefSum b N → x ∈ prefixSums b N := by
  sorry

/- ### Section 4: Impossibility of $m \ge 2$ & main theorem `erdos_348` -/

/-- Any monotone sequence that is complete (survives some deletion) yet becomes incomplete after
every `n`-deletion must be unbounded. -/
lemma unbounded_of_complete_and_all_del_incomplete {a : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hcomp : IsAddCompleteNatSeq' a)
    (hfail : ∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    ∀ B, ∃ i, B < a i := by
  sorry

/-- Diverging prefix slack (`lem:slack`): if `a` is monotone, unbounded, and remains complete
after deleting any single index, then `prefSum a j - a j → ∞`. -/
lemma prefix_slack_unbounded {a : ℕ → ℕ} (ha : Monotone a) (hunb : ∀ B, ∃ i, B < a i)
    (h1 : ∀ r : ℕ, IsAddCompleteNatSeq' (Function.updateFinset a {r} 0)) :
    ∀ C, ∃ K, ∀ j ≥ K, C + a j ≤ prefSum a j := by
  sorry

/-- Enlarging a surviving deletion (`prop:extension`): if `a` is monotone, positive, unbounded,
and survives every 2-deletion, then any finite deleted set `D` leaving `a` complete can be
enlarged by a new index `r ∉ D` while preserving completeness. -/
lemma exists_complete_enlarge_del {a : ℕ → ℕ} (ha : Monotone a) (hpos : ∀ i, 0 < a i)
    (hunb : ∀ B, ∃ i, B < a i)
    (h2 : ∀ s : Finset ℕ, s.card = 2 → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
    (D : Finset ℕ) (hD : IsAddCompleteNatSeq' (Function.updateFinset a D 0)) :
    ∃ r, r ∉ D ∧ IsAddCompleteNatSeq' (Function.updateFinset a (insert r D) 0) := by
  sorry

/-- Impossibility of `m ≥ 2`: if `a` is monotone, survives every `m`-deletion, and fails every
`n`-deletion with `m < n`, then `m ≤ 1`. -/
lemma erdos348_m_le_one {m n : ℕ} (hmn : m < n) {a : ℕ → ℕ} (ha : Monotone a)
    (hm : ∀ s : Finset ℕ, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
    (hn : ∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    m ≤ 1 := by
  sorry

/-- Main theorem: Erdős Problem 348 (`Erdos348.erdos_348`). -/
theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
      (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    Erdos348.erdos_348.answer := by
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred, Erdos348.erdos_348.answer, Prod.mk.injEq]
  constructor
  · rintro ⟨m', n', hmn, a, ha, hm, hn, rfl, rfl⟩
    exact ⟨hmn, erdos348_m_le_one hmn ha hm hn⟩
  · rintro ⟨hmn, hm1⟩
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · obtain ⟨a, ha, h0, hn⟩ := erdos348_zero_exists hmn
      exact ⟨0, n, hmn, a, ha, h0, hn, rfl, rfl⟩
    · obtain ⟨a, ha, h1, hn⟩ := erdos348_one_exists hmn
      exact ⟨1, n, hmn, a, ha, h1, hn, rfl, rfl⟩

end Erdos348Work
