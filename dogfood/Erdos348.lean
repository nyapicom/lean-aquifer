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

/- ### Section 1: Basic `updateFinset` API & $m = 0$ construction -/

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
          rw [hak, hsum, AquiferMemo.sum_range_fib_succ]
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
            rw [Finset.sum_erase_add _ _ hr_mem, AquiferMemo.sum_range_fib_succ]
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
    rw [Finset.sum_erase_add _ _ hr_mem, AquiferMemo.sum_range_fib_succ]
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
        have hrange := AquiferMemo.sum_range_fib_succ (s + 1)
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
          have hrange := AquiferMemo.sum_range_fib_succ k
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

/- ### Section 3: Central-Interval Theorem (imported from `AquiferMemo.CompleteSeq`) & Impossibility of $m \ge 2$ -/

/-- Prefix sum `S b j = ∑ i ∈ Finset.range j, b i`. -/
def prefSum (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, b i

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
  obtain ⟨J, hJ⟩ := AquiferMemo.exists_central_interval_covers_of_monotone_unbounded
    hb_mono hb_pos hb_unb
    (fun y hy => by obtain ⟨B, hB⟩ := hb_complete y hy; exact ⟨B, hB.symm⟩)
    hb_slack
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
    exact hy_eq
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
