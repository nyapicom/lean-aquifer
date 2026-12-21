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

/-- For any `T : ℕ`, there exists `J₀ : ℕ` such that every representable `u < T` lies in
`prefixSums b J₀`. -/
private lemma exists_prefix_cover_lt (b : ℕ → ℕ) (T : ℕ) :
    ∃ J₀, ∀ u < T, u ∈ subseqSums' b → u ∈ prefixSums b J₀ := by
  let S := (Finset.range T).filter (fun u => u ∈ subseqSums' b)
  let f : ℕ → ℕ := fun u =>
    if h : u ∈ subseqSums' b then (Classical.choose h).sup (fun i => i + 1) else 0
  refine ⟨S.sup f, fun u huT hu => ?_⟩
  refine ⟨Classical.choose hu, fun i hi => Finset.mem_range.mpr ?_, Classical.choose_spec hu⟩
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huT, hu⟩
  have h1 : i + 1 ≤ (Classical.choose hu).sup (fun k => k + 1) :=
    Finset.le_sup (f := fun k => k + 1) hi
  have h2 : (Classical.choose hu).sup (fun k => k + 1) = f u := by simp [f, hu]
  have h3 : f u ≤ S.sup f := Finset.le_sup huS
  omega

/-- If `b` is everywhere positive, then `n ≤ prefSum b n` for all `n`. -/
private lemma le_prefSum_of_pos {b : ℕ → ℕ} (hpos : ∀ i, 0 < b i) (n : ℕ) :
    n ≤ prefSum b n := by
  induction n with
  | zero => simp [prefSum]
  | succ n ih =>
      rw [prefSum_succ]
      have := hpos n
      omega

/-- `0` is always a subsequence sum (the empty sum), so every element of `H` is at least `1`. -/
private lemma one_le_of_mem_H {b : ℕ → ℕ} {T e : ℕ}
    (he : e ∈ (Finset.range T).filter (fun u => u ∉ subseqSums' b)) : 1 ≤ e := by
  rw [Finset.mem_filter] at he
  by_contra h0
  have he0 : e = 0 := by omega
  subst he0
  exact he.2 ⟨∅, by simp⟩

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
  dsimp only
  set H := (Finset.range T).filter (fun u => u ∉ subseqSums' b)
  set h := H.max' hH
  have hH_le : ∀ e ∈ H, 1 ≤ e ∧ e ≤ h := fun e he =>
    ⟨one_le_of_mem_H he, Finset.le_max' H e he⟩
  have hH_not : ∀ u < T, u ∉ subseqSums' b → u ≤ h := fun u huT hu_not =>
    Finset.le_max' H u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huT, hu_not⟩)
  obtain ⟨J₀, hJ₀⟩ := exists_prefix_cover_lt b T
  set J_base := max (max J₀ M₁) h
  obtain ⟨J, hJ⟩ := hunb (max (max (3 * h) T) (b J_base))
  have hJ_3h : 3 * h < b J := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hJ
  have hJ_T : T ≤ b J :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hJ)
  have hJ_base_b : b J_base < b J := lt_of_le_of_lt (le_max_right _ _) hJ
  have hJ_base : J_base < J := by
    by_contra hle
    exact absurd (hb (Nat.le_of_not_lt hle)) (not_le.mpr hJ_base_b)
  have hJ_cov : ∀ u < T, u ∈ subseqSums' b → u ∈ prefixSums b J := fun u huT hu_sub =>
    prefixSums_mono (le_of_lt (by omega : J₀ < J)) (hJ₀ u huT hu_sub)
  have hnorm_ge : ∀ {l : ℕ} {E' : Finset ℕ}, J < l → E' ⊆ H →
      let p := Nat.find (⟨l, rfl⟩ : ∃ r, b r = b l)
      M₁ ≤ p ∧ ∀ e ∈ E', e ≤ prefSum b p := by
    intro l E' hJl hE'H
    dsimp only
    set p := Nat.find (⟨l, rfl⟩ : ∃ r, b r = b l)
    have hp_eq : b p = b l := Nat.find_spec (⟨l, rfl⟩ : ∃ r, b r = b l)
    have hp_b : b J_base < b p := by
      have h1 : b J ≤ b l := hb (le_of_lt hJl)
      omega
    have hp_gt : J_base < p := by
      by_contra hle
      exact absurd (hb (Nat.le_of_not_lt hle)) (not_le.mpr hp_b)
    have hp_pref := le_prefSum_of_pos hpos p
    refine ⟨by omega, fun e he => ?_⟩
    have := (hH_le e (hE'H he)).2
    omega
  obtain ⟨K, hK⟩ := hslack (max T (prefSum b J) + 2 * h + 1)
  refine ⟨max K (J + 1), fun j hj N E hnorm => ?_⟩
  have hslack_j : max T (prefSum b J) + 2 * h + 1 + b j ≤ prefSum b j :=
    hK j (le_trans (le_max_left _ _) hj)
  have hjJ : J < j := by omega
  have hbj_T : T ≤ b j := le_trans hJ_T (hb (le_of_lt hjJ))
  have hbj_3h : 3 * h < b j := lt_of_lt_of_le hJ_3h (hb (le_of_lt hjJ))
  rcases hnorm with ⟨hst, hnorm_case⟩
  rcases hst with ⟨hjN, hE, hEH, hst_e⟩
  have hE_bounds : ∀ e ∈ E, 1 ≤ e ∧ e ≤ h := fun e he => hH_le e (hEH he)
  have hE_min_mem : E.min' hE ∈ E := Finset.min'_mem E hE
  have hE_max_mem : E.max' hE ∈ E := Finset.max'_mem E hE
  have hE_min_pos : 1 ≤ E.min' hE := (hE_bounds _ hE_min_mem).1
  have hE_max_le : E.max' hE ≤ h := (hE_bounds _ hE_max_mem).2
  by_cases hb_lt : b j < b (N - 1)
  · have hpot_eq : statePot b h j N E = (h + 1) * (E.card + 1) := by
      simp [statePot, hb_lt]
    have hclose := state_close hb hunb hT
      (fun e he => (Finset.mem_filter.mp (hEH he)).2) ⟨hjN, hE, hEH, hst_e⟩ hbj_T
    dsimp only at hclose
    set k := Nat.find (hunb (b j))
    change b j < b k ∧ ∀ e ∈ E, b k - b j ≤ e at hclose
    obtain ⟨hbk_gt, hbk_gap⟩ := hclose
    have hE_min_le : E.min' hE ≤ h := (hE_bounds _ hE_min_mem).2
    have hbk_le : b k ≤ b j + E.min' hE := by
      have := hbk_gap (E.min' hE) hE_min_mem
      omega
    have hbk_le_h : b k ≤ b j + h := by omega
    have hk_lt_N : k < N := by
      have hk_le : k ≤ N - 1 := Nat.find_min' (hunb (b j)) hb_lt
      omega
    have hj_lt_k : j < k := by
      by_contra hle
      exact absurd (hb (Nat.le_of_not_lt hle)) (not_le.mpr hbk_gt)
    let A := E.image (fun e => prefSum b j - b j - e)
    let B := E.image (fun e => prefSum b j - b k - e)
    let R := A ∪ B
    have hR : R.Nonempty := (hE.image _).mono Finset.subset_union_left
    have hR_miss : ∀ x ∈ R, x ∉ prefixSums b j := by
      intro x hx hx_pref
      rcases hx_pref with ⟨U, hU_sub, hx_eq⟩
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨e, he, rfl⟩
        have he_le := (hE_bounds e he).2
        have hj_not_U : j ∉ U := fun hjU => Nat.lt_irrefl j (Finset.mem_range.mp (hU_sub hjU))
        have hU_ins : insert j U ⊆ Finset.range N := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiU
          · exact Finset.mem_range.mpr hjN
          · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hU_sub hiU)) hjN)
        have hsum : ∑ i ∈ insert j U, b i = prefSum b j - e := by
          rw [Finset.sum_insert hj_not_U, ← hx_eq]
          omega
        exact (hst_e e he).2 ⟨insert j U, hU_ins, hsum.symm⟩
      · rcases Finset.mem_image.mp hxB with ⟨e, he, rfl⟩
        have he_le := (hE_bounds e he).2
        have hk_not_U : k ∉ U := fun hkU => by
          have := Finset.mem_range.mp (hU_sub hkU)
          omega
        have hU_ins : insert k U ⊆ Finset.range N := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiU
          · exact Finset.mem_range.mpr hk_lt_N
          · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hU_sub hiU)) hjN)
        have hsum : ∑ i ∈ insert k U, b i = prefSum b j - e := by
          rw [Finset.sum_insert hk_not_U, ← hx_eq]
          omega
        exact (hst_e e he).2 ⟨insert k U, hU_ins, hsum.symm⟩
    set y₀ := prefSum b j - b k - E.max' hE
    set y₁ := prefSum b j - b j - E.min' hE
    have hy₀_le : ∀ x ∈ R, y₀ ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨e, he, rfl⟩
        have he_max : e ≤ E.max' hE := Finset.le_max' E e he
        omega
      · rcases Finset.mem_image.mp hxB with ⟨e, he, rfl⟩
        have he_max : e ≤ E.max' hE := Finset.le_max' E e he
        omega
    have hR_min_ge : y₀ ≤ R.min' hR := Finset.le_min' R hR y₀ hy₀_le
    have hR_lo : max T (prefSum b J) < R.min' hR := by omega
    have hy₁_ge : ∀ x ∈ R, x ≤ y₁ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases Finset.mem_image.mp hxA with ⟨e, he, rfl⟩
        have he_min : E.min' hE ≤ e := Finset.min'_le E e he
        omega
      · rcases Finset.mem_image.mp hxB with ⟨e, he, rfl⟩
        have he_min : E.min' hE ≤ e := Finset.min'_le E e he
        omega
    have hR_max_le : R.max' hR ≤ y₁ := Finset.max'_le R hR y₁ hy₁_ge
    have hR_hi : R.max' hR + T ≤ prefSum b j := by omega
    have hR_diam : R.max' hR - R.min' hR ≤ 2 * h := by omega
    have hA_card : A.card = E.card := by
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have h1 := (hE_bounds e₁ he₁).2
      have h2 := (hE_bounds e₂ he₂).2
      omega
    have hy₀_mem : y₀ ∈ R := Finset.mem_union_right A (Finset.mem_image_of_mem _ hE_max_mem)
    have hy₀_not_A : y₀ ∉ A := by
      intro hy₀A
      rcases Finset.mem_image.mp hy₀A with ⟨e, he, heq⟩
      have he_max : e ≤ E.max' hE := Finset.le_max' E e he
      have he_le := (hE_bounds e he).2
      omega
    have hR_card : E.card + 1 ≤ R.card := by
      rw [← hA_card, ← Finset.card_insert_of_notMem hy₀_not_A]
      refine Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hy₀_mem, Finset.subset_union_left⟩)
    obtain ⟨l, hJl, hlj, E', hst', hE'card, _, _⟩ :=
      common_cut hb hT hH_not hJ_cov hJ_3h hR hR_miss hR_lo hR_hi hR_diam
    have hE' : E'.Nonempty := hst'.2.1
    have hbl_le : b l ≤ b (j - 1) := hb (by omega)
    rcases lt_or_eq_of_le hbl_le with hbl_lt | hbl_eq
    · refine ⟨l, by omega, j, E', ⟨hst', Or.inl hbl_lt⟩, ?_⟩
      rw [hpot_eq]
      simp only [statePot, hbl_lt, ↓reduceIte]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos h)
    · have hnorm_step := hnorm_ge hJl hst'.2.2.1
      dsimp only at hnorm_step
      have hsn := state_normalize hb hst' hbl_eq
      dsimp only at hsn
      set p := Nat.find (⟨l, rfl⟩ : ∃ r, b r = b l)
      obtain ⟨hnorm', _, _⟩ := hsn hnorm_step.2
      refine ⟨p, hnorm_step.1, p + 1, E', hnorm', ?_⟩
      have hnot : ¬ (b p < b ((p + 1) - 1)) := by simp
      have hE'_min_pos : 1 ≤ E'.min' hE' := (hH_le _ (hst'.2.2.1 (Finset.min'_mem E' hE'))).1
      rw [hpot_eq]
      simp only [statePot, hnot, ↓reduceIte, hE', ↓reduceDIte]
      have hmul : (h + 1) * (E.card + 1) ≤ (h + 1) * E'.card :=
        Nat.mul_le_mul_left (h + 1) (by omega)
      omega
  · rcases hnorm_case with hlt_absurd | ⟨_, hj_start⟩
    · exact absurd hlt_absurd hb_lt
    have hj_prev : b (j - 1) < b j := by
      rcases hj_start with rfl | hj_prev
      · omega
      · exact hj_prev
    have hpot_eq : statePot b h j N E = (h + 1) * E.card + E.min' hE := by
      simp [statePot, hb_lt, hE]
    let R := E.image (fun e => prefSum b j - b j - e)
    have hR : R.Nonempty := hE.image _
    have hR_miss : ∀ x ∈ R, x ∉ prefixSums b j := by
      intro x hx hx_pref
      rcases hx_pref with ⟨U, hU_sub, hx_eq⟩
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      have he_le := (hE_bounds e he).2
      have hj_not_U : j ∉ U := fun hjU => Nat.lt_irrefl j (Finset.mem_range.mp (hU_sub hjU))
      have hU_ins : insert j U ⊆ Finset.range N := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiU
        · exact Finset.mem_range.mpr hjN
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hU_sub hiU)) hjN)
      have hsum : ∑ i ∈ insert j U, b i = prefSum b j - e := by
        rw [Finset.sum_insert hj_not_U, ← hx_eq]
        omega
      exact (hst_e e he).2 ⟨insert j U, hU_ins, hsum.symm⟩
    set y₀ := prefSum b j - b j - E.max' hE
    set y₁ := prefSum b j - b j - E.min' hE
    have hR_min_ge : y₀ ≤ R.min' hR := by
      refine Finset.le_min' R hR y₀ fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      have he_max : e ≤ E.max' hE := Finset.le_max' E e he
      omega
    have hR_lo : max T (prefSum b J) < R.min' hR := by omega
    have hR_max_le : R.max' hR ≤ y₁ := by
      refine Finset.max'_le R hR y₁ fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      have he_min : E.min' hE ≤ e := Finset.min'_le E e he
      omega
    have hy₁_mem : y₁ ∈ R := Finset.mem_image_of_mem _ hE_min_mem
    have hR_max_j : R.max' hR = y₁ :=
      le_antisymm hR_max_le (Finset.le_max' R y₁ hy₁_mem)
    have hR_hi : R.max' hR + T ≤ prefSum b j := by omega
    have hR_diam : R.max' hR - R.min' hR ≤ 2 * h := by omega
    have hR_card : R.card = E.card := by
      refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
      have h1 := (hE_bounds e₁ he₁).2
      have h2 := (hE_bounds e₂ he₂).2
      omega
    obtain ⟨l, hJl, hlj, E', hst', hE'card, _, hbij⟩ :=
      common_cut hb hT hH_not hJ_cov hJ_3h hR hR_miss hR_lo hR_hi hR_diam
    have hE' : E'.Nonempty := hst'.2.1
    have hE'_card : E'.card = E.card := hE'card.trans hR_card
    have hbl_le : b l ≤ b (j - 1) := hb (by omega)
    rcases lt_or_eq_of_le hbl_le with hbl_lt | hbl_eq
    · refine ⟨l, by omega, j, E', ⟨hst', Or.inl hbl_lt⟩, ?_⟩
      rw [hpot_eq]
      simp only [statePot, hbl_lt, ↓reduceIte, hE'_card]
      have hmin_le : E.min' hE ≤ h := (hE_bounds _ hE_min_mem).2
      nlinarith
    · have hfind_j : Nat.find (hunb (b l)) = j := by
        have hk_le : Nat.find (hunb (b l)) ≤ j :=
          Nat.find_min' (hunb (b l)) (by omega : b l < b j)
        have hk_ge : j ≤ Nat.find (hunb (b l)) := by
          by_contra hlt
          have hspec := Nat.find_spec (hunb (b l))
          have hle : b (Nat.find (hunb (b l))) ≤ b (j - 1) := hb (by omega)
          omega
        omega
      have hbl_T : T ≤ b l := le_trans hJ_T (hb (le_of_lt hJl))
      have hclose := state_close hb hunb hT
        (fun e' he' => (Finset.mem_filter.mp (hst'.2.2.1 he')).2) hst' hbl_T
      dsimp only at hclose
      rw [hfind_j] at hclose
      have hE'_min_mem : E'.min' hE' ∈ E' := Finset.min'_mem E' hE'
      have hE'_min_le_h : E'.min' hE' ≤ h := (hH_le _ (hst'.2.2.1 hE'_min_mem)).2
      have hbj_gap : b j - b l ≤ E'.min' hE' := hclose.2 (E'.min' hE') hE'_min_mem
      have hbj_le_h : b j ≤ b l + h := by omega
      have hR_max_l : R.max' hR = prefSum b l - E'.min' hE' := by
        apply le_antisymm
        · obtain ⟨e', he', _, he'_eq⟩ := (hbij (R.max' hR)).mp (Finset.max'_mem R hR)
          have he'_min : E'.min' hE' ≤ e' := Finset.min'_le E' e' he'
          omega
        · have hle_pref : E'.min' hE' ≤ prefSum b l := (hst'.2.2.2 _ hE'_min_mem).1
          have hmem : prefSum b l - E'.min' hE' ∈ R :=
            (hbij (prefSum b l - E'.min' hE')).mpr ⟨E'.min' hE', hE'_min_mem, hle_pref, rfl⟩
          exact Finset.le_max' R _ hmem
      have hE'_min_le_pref : E'.min' hE' ≤ prefSum b l := (hst'.2.2.2 _ hE'_min_mem).1
      have hE_min_le_h : E.min' hE ≤ h := (hE_bounds _ hE_min_mem).2
      have hid : prefSum b l + b j + E.min' hE = prefSum b j + E'.min' hE' := by
        dsimp only [y₁] at hR_max_j
        omega
      have hIco_sum := Finset.sum_range_add_sum_Ico b (le_of_lt hlj)
      change prefSum b l + ∑ i ∈ Finset.Ico l j, b i = prefSum b j at hIco_sum
      have hIco_const : ∑ i ∈ Finset.Ico l j, b i = (j - l) * b l := by
        have hconst := Finset.sum_const_nat (s := Finset.Ico l j) (m := b l) (f := b) fun i hi => by
          rw [Finset.mem_Ico] at hi
          have h1 : b l ≤ b i := hb hi.1
          have h2 : b i ≤ b (j - 1) := hb (by omega)
          omega
        rwa [Nat.card_Ico] at hconst
      have hdiff_eq : (j - l) * b l + E'.min' hE' = b j + E.min' hE := by omega
      have hjl_le : j - l < 2 := by
        by_contra hge
        have hge2 : 2 ≤ j - l := Nat.le_of_not_lt hge
        have hmul : 2 * b l ≤ (j - l) * b l := Nat.mul_le_mul_right (b l) hge2
        have hbl_big : 3 * h < b l := lt_of_lt_of_le hJ_3h (hb (le_of_lt hJl))
        omega
      have hjl_eq1 : j - l = 1 := by omega
      rw [hjl_eq1, one_mul] at hdiff_eq
      have hmin_lt : E.min' hE < E'.min' hE' := by omega
      have hnorm_step := hnorm_ge hJl hst'.2.2.1
      dsimp only at hnorm_step
      have hsn := state_normalize hb hst' hbl_eq
      dsimp only at hsn
      set p := Nat.find (⟨l, rfl⟩ : ∃ r, b r = b l)
      obtain ⟨hnorm', _, _⟩ := hsn hnorm_step.2
      refine ⟨p, hnorm_step.1, p + 1, E', hnorm', ?_⟩
      have hnot : ¬ (b p < b ((p + 1) - 1)) := by simp
      rw [hpot_eq]
      simp only [statePot, hnot, ↓reduceIte, hE', ↓reduceDIte, hE'_card]
      omega

/-- Central-Interval Theorem (`thm:central`, unbounded positive monotone case): if `b` is
monotone, positive, unbounded, complete from `T`, and has diverging prefix slack
`prefSum b j - b j → ∞`, then `[T, prefSum b N - T] ⊆ prefixSums b N` for all sufficiently
large `N`. -/
lemma central_interval_of_unbounded {b : ℕ → ℕ} {T : ℕ}
    (hb : Monotone b) (hpos : ∀ i, 0 < b i) (hunb : ∀ B, ∃ i, B < b i)
    (hT : ∀ y, T ≤ y → y ∈ subseqSums' b)
    (hslack : ∀ C, ∃ K, ∀ j ≥ K, C + b j ≤ prefSum b j) :
    ∃ J, ∀ N ≥ J, ∀ x, T ≤ x → x + T ≤ prefSum b N → x ∈ prefixSums b N := by
  set H := (Finset.range T).filter (fun u => u ∉ subseqSums' b)
  by_cases hH : H.Nonempty
  · set h := H.max' hH
    set B := (h + 1) * (H.card + 1)
    have hpot_le : ∀ j N E, IsNormState b H j N E → statePot b h j N E ≤ B := by
      intro j N E hnorm
      rcases hnorm with ⟨hst, _⟩
      rcases hst with ⟨_, hE, hEH, _⟩
      have hcard : E.card ≤ H.card := Finset.card_le_card hEH
      by_cases hb_lt : b j < b (N - 1)
      · simp only [statePot, hb_lt, ↓reduceIte]
        exact Nat.mul_le_mul_left (h + 1) (Nat.add_le_add_right hcard 1)
      · simp only [statePot, hb_lt, ↓reduceIte, hE, ↓reduceDIte]
        have hmin_le : E.min' hE ≤ h := Finset.le_max' H _ (hEH (Finset.min'_mem E hE))
        have hmul : (h + 1) * E.card + (h + 1) ≤ (h + 1) * (H.card + 1) := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left (h + 1) (Nat.add_le_add_right hcard 1)
        omega
    have hdesc : ∀ d : ℕ, ∃ M, ∀ j ≥ M, ∀ N E,
        IsNormState b H j N E → statePot b h j N E + d ≤ B := by
      intro d
      induction d with
      | zero =>
          refine ⟨0, fun j _ N E hnorm => ?_⟩
          simpa using hpot_le j N E hnorm
      | succ d ih =>
          rcases ih with ⟨M₁, hM₁⟩
          obtain ⟨M, hM⟩ := state_transition hb hpos hunb hT hslack hH M₁
          refine ⟨M, fun j hj N E hnorm => ?_⟩
          obtain ⟨j', hj', N', E', hnorm', hlt⟩ := hM j hj N E hnorm
          change IsNormState b H j' N' E' at hnorm'
          change statePot b h j N E < statePot b h j' N' E' at hlt
          have hle' := hM₁ j' hj' N' E' hnorm'
          omega
    obtain ⟨M_star, hM_star⟩ := hdesc (B + 1)
    have hno_norm : ∀ j ≥ M_star, ∀ N E, ¬ IsNormState b H j N E := by
      intro j hj N E hnorm
      have := hM_star j hj N E hnorm
      omega
    obtain ⟨J₀, hJ₀⟩ := exists_prefix_cover_lt b T
    set M_base := max (max M_star J₀) h
    obtain ⟨J₁, hJ₁⟩ := hunb (b M_base)
    have hM_base_lt_J₁ : M_base < J₁ := by
      by_contra hle
      exact absurd (hb (Nat.le_of_not_lt hle)) (not_le.mpr hJ₁)
    obtain ⟨J₂, hJ₂⟩ := hunb (prefSum b J₁)
    refine ⟨max J₂ (J₁ + 1), fun N hN x hx_lo hx_hi => ?_⟩
    by_contra hx_not
    obtain ⟨j, hjN, u, huT, hxu⟩ := central_cut hb hT hx_lo hx_hi hx_not
    have hJ₁_lt_j : J₁ < j := by
      by_contra hj_le
      have hx_le_J₁ : x ≤ prefSum b J₁ := by
        have := prefSum_mono b (Nat.le_of_not_lt hj_le)
        omega
      have hx_lt_bN : x < b N := by
        have hbN : b J₂ ≤ b N := hb (le_trans (le_max_left _ _) hN)
        omega
      exact hx_not (mem_prefixSums_of_lt hb (hT x hx_lo) hx_lt_bN)
    have huH : u ∈ H := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨huT, fun hu_sub => ?_⟩
      have hu_prefJ₀ := hJ₀ u huT hu_sub
      have hu_prefj : u ∈ prefixSums b j :=
        prefixSums_mono (by omega : J₀ ≤ j) hu_prefJ₀
      have hx_prefj : x ∈ prefixSums b j :=
        (mem_prefixSums_iff_compl b j x).mpr
          ⟨by omega, by rwa [show prefSum b j - x = u by omega]⟩
      exact hx_not (prefixSums_mono (le_of_lt hjN) hx_prefj)
    have hst : IsState b H j N {u} := by
      refine ⟨hjN, Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr huH, ?_⟩
      intro e he
      rw [Finset.mem_singleton] at he
      rw [he]
      refine ⟨by omega, ?_⟩
      rwa [show prefSum b j - u = x by omega]
    rcases lt_or_eq_of_le (hb (by omega : j ≤ N - 1)) with hbj_lt | hbj_eq
    · exact hno_norm j (by omega) N {u} ⟨hst, Or.inl hbj_lt⟩
    · have hsn := state_normalize hb hst hbj_eq
      dsimp only at hsn
      set p := Nat.find (⟨j, rfl⟩ : ∃ r, b r = b j)
      have hp_eq : b p = b j := Nat.find_spec (⟨j, rfl⟩ : ∃ r, b r = b j)
      have hp_b : b M_base < b p := by
        have := hb (le_of_lt hJ₁_lt_j)
        omega
      have hp_gt : M_base < p := by
        by_contra hle
        exact absurd (hb (Nat.le_of_not_lt hle)) (not_le.mpr hp_b)
      have hp_le_pref := le_prefSum_of_pos hpos p
      have hu_le_h : u ≤ h := Finset.le_max' H u huH
      have hp_all : ∀ e ∈ ({u} : Finset ℕ), e ≤ prefSum b p := by
        intro e he
        rw [Finset.mem_singleton] at he
        rw [he]
        omega
      obtain ⟨hnorm', _, _⟩ := hsn hp_all
      exact hno_norm p (by omega) (p + 1) {u} hnorm'
  · have hall : ∀ y : ℕ, y ∈ subseqSums' b := by
      intro y
      by_cases hy : T ≤ y
      · exact hT y hy
      · by_contra hy_not
        exact hH ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy_not⟩⟩
    have hb_le : ∀ k, b k ≤ prefSum b k + 1 := by
      intro k
      by_contra hlt
      have hlt' : prefSum b k + 1 < b k := Nat.lt_of_not_le hlt
      obtain ⟨U, hU_sub, hU_eq⟩ := mem_prefixSums_of_lt hb (hall (prefSum b k + 1)) hlt'
      have hsum_le : ∑ i ∈ U, b i ≤ ∑ i ∈ Finset.range k, b i :=
        Finset.sum_le_sum_of_subset hU_sub
      change ∑ i ∈ U, b i ≤ prefSum b k at hsum_le
      omega
    have hcov : ∀ N x, x ≤ prefSum b N → x ∈ prefixSums b N := by
      intro N
      induction N with
      | zero =>
          intro x hx
          simp only [prefSum, Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hx
          subst hx
          exact ⟨∅, Finset.Subset.rfl, by simp⟩
      | succ N ih =>
          intro x hx
          have hx' : x ≤ ∑ i ∈ insert N (Finset.range N), b i := by
            rwa [← Finset.range_add_one]
          have ih' : ∀ n ≤ ∑ i ∈ Finset.range N, b i,
              ∃ t ⊆ Finset.range N, ∑ i ∈ t, b i = n := fun n hn => by
            obtain ⟨t, ht, hteq⟩ := ih n hn
            exact ⟨t, ht, hteq.symm⟩
          obtain ⟨t, ht, hteq⟩ :=
            AquiferMemo.subsetSum_insert_covers Finset.notMem_range_self b ih' (hb_le N) x hx'
          exact ⟨t, by rwa [Finset.range_add_one], hteq.symm⟩
    exact ⟨0, fun N _ x _ hx_hi => hcov N x (by omega)⟩

/- ### Section 4: Impossibility of $m \ge 2$ & main theorem `erdos_348` -/

/-- Any monotone sequence that is complete (survives some deletion) yet becomes incomplete after
every `n`-deletion must be unbounded. -/
lemma unbounded_of_complete_and_all_del_incomplete {a : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hcomp : IsAddCompleteNatSeq' a)
    (hfail : ∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    ∀ B, ∃ i, B < a i := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨B, hB⟩
  set S := (Finset.range (B + 1)).filter (fun v => ∃ i, a i = v)
  have hS : S.Nonempty :=
    ⟨a 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB 0)), ⟨0, rfl⟩⟩⟩
  set c := S.max' hS
  have hc_mem : c ∈ S := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hc_mem
  rcases hc_mem.2 with ⟨i₀, hi₀⟩
  have ha_ge : ∀ i ≥ i₀, a i = c := by
    intro i hi
    have h1 : c ≤ a i := hi₀ ▸ ha hi
    have h2 : a i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB i)), ⟨i, rfl⟩⟩
    have h3 : a i ≤ c := Finset.le_max' S (a i) h2
    omega
  rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      rcases le_total i i₀ with hle | hge
      · have := ha hle
        omega
      · rw [ha_ge i hge, hc0]
    rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at hcomp
    rcases hcomp with ⟨T, hT⟩
    obtain ⟨U, hU⟩ := hT (max T 1) (le_max_left T 1)
    have hsum0 : ∑ i ∈ U, a i = 0 := Finset.sum_eq_zero fun i _ => ha0 i
    omega
  · set t := Finset.Ico i₀ (i₀ + n)
    have ht_card : t.card = n := by simp [t]
    refine hfail t ht_card ?_
    refine hcomp.mono fun k hk => ?_
    rw [mem_subseqSums'_updateFinset_zero_iff]
    rcases hk with ⟨U, rfl⟩
    set U₁ := U ∩ t
    set M := max (i₀ + n) (U.sup id + 1)
    set U₂ := Finset.Ico M (M + U₁.card)
    have hU₁_sum : ∑ i ∈ U₁, a i = U₁.card * c := by
      exact Finset.sum_const_nat (s := U₁) (m := c) (f := a) fun i hi => by
        rw [Finset.mem_inter, Finset.mem_Ico] at hi
        exact ha_ge i hi.2.1
    have hU₂_sum : ∑ j ∈ U₂, a j = U₁.card * c := by
      have hconst := Finset.sum_const_nat (s := U₂) (m := c) (f := a) fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact ha_ge j (by omega)
      rwa [Nat.card_Ico, show M + U₁.card - M = U₁.card by omega] at hconst
    have hdisj_sdiff_U₂ : Disjoint (U \ t) U₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_sdiff] at hi₁
      rw [Finset.mem_Ico] at hi₂
      have hi_le : i ≤ U.sup id := Finset.le_sup (f := id) hi₁.1
      omega
    have hdisj_res : Disjoint ((U \ t) ∪ U₂) t := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_Ico] at hi₂
      rcases Finset.mem_union.mp hi₁ with hleft | hright
      · exact (Finset.mem_sdiff.mp hleft).2 (Finset.mem_Ico.mpr hi₂)
      · rw [Finset.mem_Ico] at hright
        omega
    refine ⟨(U \ t) ∪ U₂, hdisj_res, ?_⟩
    rw [Finset.sum_union hdisj_sdiff_U₂, hU₂_sum, ← hU₁_sum]
    have hpart := Finset.sum_sdiff (Finset.inter_subset_left : U₁ ⊆ U) (f := a)
    have hsdiff_eq : U \ U₁ = U \ t := by
      ext i
      simp only [U₁, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsdiff_eq] at hpart
    exact hpart.symm

/-- Diverging prefix slack (`lem:slack`): if `a` is monotone, unbounded, and remains complete
after deleting any single index, then `prefSum a j - a j → ∞`. -/
lemma prefix_slack_unbounded {a : ℕ → ℕ} (ha : Monotone a) (hunb : ∀ B, ∃ i, B < a i)
    (h1 : ∀ r : ℕ, IsAddCompleteNatSeq' (Function.updateFinset a {r} 0)) :
    ∀ C, ∃ K, ∀ j ≥ K, C + a j ≤ prefSum a j := by
  intro C
  obtain ⟨r, hr⟩ := hunb C
  have h1r := h1 r
  rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at h1r
  rcases h1r with ⟨T, hT⟩
  obtain ⟨i₀, hi₀⟩ := hunb (T + a r)
  refine ⟨max (r + 1) (i₀ + 1), fun j hj => ?_⟩
  have hrj : r < j := by omega
  have hi₀j : i₀ < j := by omega
  have hi₀_le : a i₀ ≤ prefSum a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi₀j)
  have hr_le : a r ≤ prefSum a j :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hrj)
  set x := prefSum a j - a r + 1
  have hx_ge : T ≤ x := by omega
  have hx_mem := hT x hx_ge
  rw [mem_subseqSums'_updateFinset_zero_iff] at hx_mem
  rcases hx_mem with ⟨B, hBr, hx_eq⟩
  have hle_x : a j ≤ x := by
    by_contra hlt
    have hlt' : x < a j := Nat.lt_of_not_le hlt
    have hB_sub : B ⊆ (Finset.range j).erase r := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨fun hir => Finset.disjoint_left.mp hBr hi (hir ▸ Finset.mem_singleton_self r), ?_⟩
      by_contra hij
      have hji : j ≤ i := Nat.le_of_not_lt hij
      have hle1 : a j ≤ a i := ha hji
      have hle2 : a i ≤ ∑ k ∈ B, a k :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
      omega
    have hsum_le : ∑ i ∈ B, a i ≤ ∑ i ∈ (Finset.range j).erase r, a i :=
      Finset.sum_le_sum_of_subset hB_sub
    have herase := Finset.sum_erase_add (Finset.range j) a (Finset.mem_range.mpr hrj)
    change ∑ i ∈ (Finset.range j).erase r, a i + a r = prefSum a j at herase
    omega
  omega

/-- Enlarging a surviving deletion (`prop:extension`): if `a` is monotone, positive, unbounded,
and survives every 2-deletion, then any finite deleted set `D` leaving `a` complete can be
enlarged by a new index `r ∉ D` while preserving completeness. -/
lemma exists_complete_enlarge_del {a : ℕ → ℕ} (ha : Monotone a) (hpos : ∀ i, 0 < a i)
    (hunb : ∀ B, ∃ i, B < a i)
    (h2 : ∀ s : Finset ℕ, s.card = 2 → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
    (D : Finset ℕ) (hD : IsAddCompleteNatSeq' (Function.updateFinset a D 0)) :
    ∃ r, r ∉ D ∧ IsAddCompleteNatSeq' (Function.updateFinset a (insert r D) 0) := by
  have h1 : ∀ r : ℕ, IsAddCompleteNatSeq' (Function.updateFinset a {r} 0) := by
    intro r
    have hsub : ({r} : Finset ℕ) ⊆ {r, r + 1} := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_insert_self _ _
    exact isAddCompleteNatSeq'_updateFinset_anti hsub
      (h2 {r, r + 1} (Finset.card_pair (by omega)))
  have hslack_a := prefix_slack_unbounded ha hunb h1
  rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at hD
  rcases hD with ⟨T, hT⟩
  set W := ∑ i ∈ D, a i
  set M_D := D.sup id + 1
  have hD_lt : ∀ d ∈ D, d < M_D := fun d hd => Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)
  have hD_range : ∀ N, M_D ≤ N → D ⊆ Finset.range N := fun N hN d hd =>
    Finset.mem_range.mpr (lt_of_lt_of_le (hD_lt d hd) hN)
  obtain ⟨i_star, hi_star⟩ := hunb (max (W + 2 * T) (a M_D))
  have hi_star_ge : W + 2 * T ≤ a i_star := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hi_star)
  have hi_star_gt : M_D < i_star := by
    by_contra hle
    have := ha (Nat.le_of_not_lt hle)
    have := lt_of_le_of_lt (le_max_right _ _) hi_star
    omega
  have hp_inf : (Set.ofPred (fun i => i ∉ D)).Infinite :=
    Set.infinite_of_forall_exists_gt fun n =>
      ⟨max (n + 1) M_D, fun h => by have := hD_lt _ h; omega, by omega⟩
  set f := Nat.nth (fun i => i ∉ D)
  set b : ℕ → ℕ := fun k => a (f k)
  have hf_strictMono : StrictMono f := Nat.nth_strictMono hp_inf
  have hf_mem : ∀ k, f k ∉ D := Nat.nth_mem_of_infinite hp_inf
  have hf_range : Set.range f = Set.ofPred (fun i => i ∉ D) := Nat.range_nth_of_infinite hp_inf
  have hf_id_le : ∀ k, k ≤ f k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (hf_strictMono (Nat.lt_succ_self k))
  have hf_image : ∀ N, (Finset.range N).image f = Finset.range (f N) \ D := by
    intro N
    ext i
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hf_strictMono hk, hf_mem k⟩
    · rintro ⟨hi_lt, hi_notD⟩
      have hi_mem : i ∈ Set.range f := by
        rw [hf_range]
        exact hi_notD
      rcases hi_mem with ⟨k, rfl⟩
      exact ⟨k, (Nat.nth_lt_nth hp_inf).mp hi_lt, rfl⟩
  have hb_prefSum : ∀ N, M_D ≤ f N → prefSum b N + W = prefSum a (f N) := by
    intro N hN
    have hsum_img : prefSum b N = ∑ i ∈ (Finset.range N).image f, a i := by
      rw [prefSum, Finset.sum_image (fun k₁ _ k₂ _ heq => hf_strictMono.injective heq)]
    rw [hsum_img, hf_image N]
    exact Finset.sum_sdiff (hD_range (f N) hN)
  have hb_mono : Monotone b := fun i j hij => ha (hf_strictMono.monotone hij)
  have hb_pos : ∀ k, 0 < b k := fun k => hpos (f k)
  have hb_unb : ∀ B, ∃ k, B < b k := by
    intro B
    obtain ⟨i, hi⟩ := hunb (max B (a M_D))
    have hi_gt : M_D < i := by
      by_contra hle
      have := ha (Nat.le_of_not_lt hle)
      have := lt_of_le_of_lt (le_max_right _ _) hi
      omega
    have hi_notD : i ∉ D := fun h => by have := hD_lt i h; omega
    have hi_mem : i ∈ Set.range f := by
      rw [hf_range]
      exact hi_notD
    rcases hi_mem with ⟨k, rfl⟩
    exact ⟨k, lt_of_le_of_lt (le_max_left _ _) hi⟩
  have hb_complete : ∀ y, T ≤ y → y ∈ subseqSums' b := by
    intro y hy
    have hy_mem := hT y hy
    rw [mem_subseqSums'_updateFinset_zero_iff] at hy_mem
    rcases hy_mem with ⟨B, hBD, rfl⟩
    set U := B.preimage f hf_strictMono.injective.injOn
    have hU_img : U.image f = B := by
      ext i
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact Finset.mem_preimage.mp hk
      · intro hiB
        have hi_notD : i ∉ D := Finset.disjoint_left.mp hBD hiB
        have hi_mem : i ∈ Set.range f := by
          rw [hf_range]
          exact hi_notD
        rcases hi_mem with ⟨k, rfl⟩
        exact ⟨k, Finset.mem_preimage.mpr hiB, rfl⟩
    refine ⟨U, ?_⟩
    have hsum_img : ∑ k ∈ U, b k = ∑ i ∈ U.image f, a i :=
      (Finset.sum_image (fun k₁ _ k₂ _ heq => hf_strictMono.injective heq)).symm
    rw [hsum_img, hU_img]
  have hb_slack : ∀ C, ∃ K, ∀ N ≥ K, C + b N ≤ prefSum b N := by
    intro C
    obtain ⟨K_a, hK_a⟩ := hslack_a (C + W)
    refine ⟨max K_a M_D, fun N hN => ?_⟩
    have hfN_ge : max K_a M_D ≤ f N := le_trans hN (hf_id_le N)
    have h1_a := hK_a (f N) (le_trans (le_max_left _ _) hfN_ge)
    have h2_b := hb_prefSum N (le_trans (le_max_right _ _) hfN_ge)
    change C + W + b N ≤ prefSum a (f N) at h1_a
    omega
  obtain ⟨J, hJ⟩ := central_interval_of_unbounded hb_mono hb_pos hb_unb hb_complete hb_slack
  set N := max (max J M_D) (i_star + 1)
  set r := f N
  have hr_notD : r ∉ D := hf_mem N
  have hr_ge_N : N ≤ r := hf_id_le N
  have hr_gt_i_star : i_star < r := by omega
  have hMD_le_r : M_D ≤ r := by omega
  have hpair_card : ({i_star, r} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have h2_comp := h2 {i_star, r} hpair_card
  rw [IsAddCompleteNatSeq', Filter.eventually_atTop] at h2_comp
  rcases h2_comp with ⟨T₂, hT₂⟩
  refine ⟨r, hr_notD, ?_⟩
  rw [IsAddCompleteNatSeq', Filter.eventually_atTop]
  refine ⟨T₂ + T, fun x hx => ?_⟩
  rw [mem_subseqSums'_updateFinset_zero_iff]
  have hx_sub := hT₂ (x - T) (by omega)
  rw [mem_subseqSums'_updateFinset_zero_iff] at hx_sub
  rcases hx_sub with ⟨A, hA_disj, hx_eq⟩
  set A_lo := A.filter (· < r)
  set A_hi := A.filter (r < ·)
  have hr_notA : r ∉ A := fun hrA => Finset.disjoint_left.mp hA_disj hrA (by simp)
  have hA_part : A = A_lo ∪ A_hi := by
    ext i
    simp only [A_lo, A_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hiA
      have hne : i ≠ r := fun h => hr_notA (h ▸ hiA)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hiA, hlt⟩
      · exact Or.inr ⟨hiA, hgt⟩
    · rintro (⟨hiA, _⟩ | ⟨hiA, _⟩) <;> exact hiA
  have hA_disj_lh : Disjoint A_lo A_hi := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    omega
  have hA_sum_split : ∑ i ∈ A, a i = ∑ i ∈ A_lo, a i + ∑ i ∈ A_hi, a i := by
    conv_lhs => rw [hA_part]
    exact Finset.sum_union hA_disj_lh
  have hA_lo_sub : A_lo ⊆ (Finset.range r).erase i_star := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨fun heq => Finset.disjoint_left.mp hA_disj hi.1 (heq ▸ by simp), hi.2⟩
  have hA_lo_le : ∑ i ∈ A_lo, a i ≤ prefSum a r - a i_star := by
    have hle := Finset.sum_le_sum_of_subset hA_lo_sub (f := a)
    have herase := Finset.sum_erase_add (Finset.range r) a (Finset.mem_range.mpr hr_gt_i_star)
    change ∑ i ∈ (Finset.range r).erase i_star, a i + a i_star = prefSum a r at herase
    omega
  have hi_star_le_pref : a i_star ≤ prefSum a r :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr_gt_i_star)
  set y := T + ∑ i ∈ A_lo, a i
  have hy_lo : T ≤ y := by omega
  have hy_hi : y + T ≤ prefSum b N := by
    have hpref_eq := hb_prefSum N hMD_le_r
    change prefSum b N + W = prefSum a r at hpref_eq
    omega
  obtain ⟨U, hU_sub, hy_eq⟩ := hJ N (by omega) y hy_lo hy_hi
  set B := U.image f
  have hB_sum : ∑ i ∈ B, a i = y := by
    rw [Finset.sum_image (fun k₁ _ k₂ _ heq => hf_strictMono.injective heq)]
    exact hy_eq.symm
  have hB_lt : ∀ i ∈ B, i < r := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hkU, rfl⟩
    exact hf_strictMono (Finset.mem_range.mp (hU_sub hkU))
  have hB_notD : ∀ i ∈ B, i ∉ D := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    exact hf_mem k
  have hA_hi_gt : ∀ i ∈ A_hi, r < i := fun i hi => (Finset.mem_filter.mp hi).2
  have hdisj_B_Ahi : Disjoint B A_hi := by
    rw [Finset.disjoint_left]
    intro i hiB hiA
    have := hB_lt i hiB
    have := hA_hi_gt i hiA
    omega
  have hdisj_union : Disjoint (B ∪ A_hi) (insert r D) := by
    rw [Finset.disjoint_left]
    intro i hi hiD
    rw [Finset.mem_insert] at hiD
    rcases Finset.mem_union.mp hi with hiB | hiA
    · have hlt := hB_lt i hiB
      have hnot := hB_notD i hiB
      rcases hiD with rfl | hiD
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hiD hnot
    · have hgt := hA_hi_gt i hiA
      rcases hiD with rfl | hiD
      · omega
      · have := hD_lt i hiD
        omega
  refine ⟨B ∪ A_hi, hdisj_union, ?_⟩
  rw [Finset.sum_union hdisj_B_Ahi, hB_sum]
  omega

/-- Impossibility of `m ≥ 2`: if `a` is monotone, survives every `m`-deletion, and fails every
`n`-deletion with `m < n`, then `m ≤ 1`. -/
lemma erdos348_m_le_one {m n : ℕ} (hmn : m < n) {a : ℕ → ℕ} (ha : Monotone a)
    (hm : ∀ s : Finset ℕ, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
    (hn : ∀ t : Finset ℕ, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) :
    m ≤ 1 := by
  have _ := hmn
  by_contra hm_gt
  have hm2 : 2 ≤ m := by omega
  have ha_comp : IsAddCompleteNatSeq' a := by
    have h := isAddCompleteNatSeq'_updateFinset_anti (Finset.empty_subset (Finset.range m))
      (hm (Finset.range m) (Finset.card_range m))
    rwa [Function.updateFinset_empty] at h
  have hunb := unbounded_of_complete_and_all_del_incomplete ha ha_comp hn
  set k₀ := Nat.find (hunb 0)
  have hk₀_pos : 0 < a k₀ := Nat.find_spec (hunb 0)
  have hk₀_zero : ∀ i < k₀, a i = 0 := fun i hi =>
    Nat.eq_zero_of_le_zero (not_lt.mp (Nat.find_min (hunb 0) hi))
  set a' : ℕ → ℕ := fun i => a (i + k₀)
  have ha'_mono : Monotone a' := fun i j hij => ha (Nat.add_le_add_right hij k₀)
  have ha'_pos : ∀ i, 0 < a' i := fun i => lt_of_lt_of_le hk₀_pos (ha (Nat.le_add_left k₀ i))
  have ha'_unb : ∀ B, ∃ i, B < a' i := by
    intro B
    obtain ⟨i, hi⟩ := hunb B
    have hi_ge : k₀ ≤ i := by
      by_contra hlt
      have := hk₀_zero i (Nat.lt_of_not_le hlt)
      omega
    refine ⟨i - k₀, ?_⟩
    dsimp only [a']
    rwa [Nat.sub_add_cancel hi_ge]
  have hshift_eq : ∀ s : Finset ℕ,
      subseqSums' (Function.updateFinset a' s 0) =
        subseqSums' (Function.updateFinset a (s.image (fun i : ℕ => i + k₀)) 0) := by
    intro s
    ext x
    rw [mem_subseqSums'_updateFinset_zero_iff, mem_subseqSums'_updateFinset_zero_iff]
    constructor
    · rintro ⟨B, hBs, rfl⟩
      refine ⟨B.image (fun i : ℕ => i + k₀), ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro j hjB hjS
        rcases Finset.mem_image.mp hjB with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_image.mp hjS with ⟨i₂, hi₂, heq⟩
        have heq' : i₁ = i₂ := Nat.add_right_cancel heq.symm
        exact Finset.disjoint_left.mp hBs hi₁ (heq' ▸ hi₂)
      · exact (Finset.sum_image (f := a) (fun i₁ _ i₂ _ heq => Nat.add_right_cancel heq)).symm
    · rintro ⟨B', hB's, rfl⟩
      set B := B'.preimage (fun i : ℕ => i + k₀) (fun _ _ _ _ h => Nat.add_right_cancel h)
      have hBs : Disjoint B s := by
        rw [Finset.disjoint_left]
        intro i hiB his
        have hiB' : i + k₀ ∈ B' := (Finset.mem_preimage (f := fun j : ℕ => j + k₀)).mp hiB
        exact Finset.disjoint_left.mp hB's hiB' (Finset.mem_image_of_mem _ his)
      refine ⟨B, hBs, ?_⟩
      have hB_img_sub : B.image (fun i : ℕ => i + k₀) ⊆ B' := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hiB, rfl⟩
        exact (Finset.mem_preimage (f := fun j : ℕ => j + k₀)).mp hiB
      have hsum_img : ∑ i ∈ B, a' i = ∑ j ∈ B.image (fun i : ℕ => i + k₀), a j :=
        (Finset.sum_image (f := a) (fun i₁ _ i₂ _ heq => Nat.add_right_cancel heq)).symm
      have hsum_diff : ∑ j ∈ B' \ B.image (fun i : ℕ => i + k₀), a j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_sdiff] at hj
        have hj_lt : j < k₀ := by
          by_contra hge
          have hge' : k₀ ≤ j := Nat.le_of_not_lt hge
          apply hj.2
          refine Finset.mem_image.mpr ⟨j - k₀, Finset.mem_preimage.mpr ?_, Nat.sub_add_cancel hge'⟩
          rw [Nat.sub_add_cancel hge']
          exact hj.1
        exact hk₀_zero j hj_lt
      have hsdiff := Finset.sum_sdiff hB_img_sub (f := a)
      omega
  have hshift_comp : ∀ s : Finset ℕ,
      IsAddCompleteNatSeq' (Function.updateFinset a' s 0) ↔
        IsAddCompleteNatSeq' (Function.updateFinset a (s.image (fun i : ℕ => i + k₀)) 0) := by
    intro s
    simp only [IsAddCompleteNatSeq', hshift_eq s]
  have h2' : ∀ s : Finset ℕ, s.card = 2 → IsAddCompleteNatSeq' (Function.updateFinset a' s 0) := by
    intro s hs
    rw [hshift_comp]
    set s' := s.image (fun i : ℕ => i + k₀)
    have hs'_card : s'.card = 2 := by
      rwa [Finset.card_image_of_injective s (fun _ _ h => Nat.add_right_cancel h)]
    set M := s'.sup id + 1
    set pad := Finset.Ico M (M + (m - 2))
    have hdisj : Disjoint s' pad := by
      rw [Finset.disjoint_left]
      intro j hjs hjp
      have h1 : j ≤ s'.sup id := Finset.le_sup (f := id) hjs
      rw [Finset.mem_Ico] at hjp
      omega
    have ht_card : (s' ∪ pad).card = m := by
      rw [Finset.card_union_of_disjoint hdisj, hs'_card, Nat.card_Ico]
      omega
    exact isAddCompleteNatSeq'_updateFinset_anti Finset.subset_union_left (hm (s' ∪ pad) ht_card)
  have h0' : IsAddCompleteNatSeq' (Function.updateFinset a' ∅ 0) := by
    rw [hshift_comp, Finset.image_empty]
    refine ha_comp.mono fun x hx => ?_
    rw [mem_subseqSums'_updateFinset_zero_iff]
    rcases hx with ⟨B, rfl⟩
    exact ⟨B, Finset.disjoint_empty_right B, rfl⟩
  have hex_del : ∀ k : ℕ, ∃ D : Finset ℕ,
      D.card = k ∧ IsAddCompleteNatSeq' (Function.updateFinset a' D 0) := by
    intro k
    induction k with
    | zero => exact ⟨∅, Finset.card_empty, h0'⟩
    | succ k ih =>
        rcases ih with ⟨D, hD_card, hD_comp⟩
        obtain ⟨r, hr_not, hr_comp⟩ := exists_complete_enlarge_del ha'_mono ha'_pos ha'_unb h2' D hD_comp
        exact ⟨insert r D, by rw [Finset.card_insert_of_notMem hr_not, hD_card], hr_comp⟩
  obtain ⟨D, hD_card, hD_comp⟩ := hex_del n
  rw [hshift_comp] at hD_comp
  have ht_card : (D.image (fun i : ℕ => i + k₀)).card = n := by
    rwa [Finset.card_image_of_injective D (fun _ _ h => Nat.add_right_cancel h)]
  exact hn (D.image (fun i : ℕ => i + k₀)) ht_card hD_comp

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
