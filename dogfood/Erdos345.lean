import Mathlib
import FormalConjectures.ErdosProblems.«345»
import AquiferMemo.CompleteSeq

/-!
# Erdős Problem 345 (`Erdos345.kthPowers_isAddComplete`)

次: Plan 完了（3 節・13 `sorry`、`kthPowers_isAddComplete` 本体は証明済み）。次セッションは Section 1（5 `sorry`）→ Section 2（2 `sorry`）→ Section 3（6 `sorry`）を `lean-worker`（`Model="flash"`）で順に証明し Finish へ。

Every set of positive $k$-th powers $\{n^k : n \ge 1\}$ ($k \ge 1$) is additively complete
(Sprague 1948; Graham 1964; Doyon Kim 2017, arXiv:1610.02439).

Proof sketch (elementary constructive proof following Kim 2017 / Graham 1964):
- For $k = 1$, every $m \ge 1$ is itself $m^1 \in \text{kthPowers } 1$, so singleton sums suffice.
- For $k \ge 2$, set $a = k! \cdot 2^{k^2}$ and $r = 2^{k^2 - k} a$, and partition positive bases into
  three pairwise disjoint sets:
  - `idxS k`: $\{\alpha a + \beta : 0 \le \alpha < 2^{k^2-k},\; 1 \le \beta \le 2^k\} \subset [1, r)$,
  - `idxT k`: $\{x \ge r : \text{Even } x\}$,
  - `Set.range (wIdx k)`: strictly increasing enumeration of $([1, r) \setminus \text{idxS } k) \cup \{x \ge r : \text{Odd } x\}$
    starting at $2^k + 1$, with step size $d \in \{1, 2^k + 1, 2\}$ always satisfying $2 k d \le x$.
1. **Section 1 (Graham gluing & doubling growth)**:
   - `exists_split_of_doubling_seq` / `isAddComplete_of_interval_and_doubling_seq`: using
     `AquiferMemo.subsetSum_insert_covers`, any interval $[d, d + K)$ in `subsetSums U` together
     with an injective positive sequence `w` in disjoint `W` satisfying $w_0 \le K$ and
     $w_{m+1} \le 2 w_m$ makes `U ∪ W` additively complete.
   - `add_pow_le_two_mul_pow`: $2 k d \le x \implies (x + d)^k \le 2 x^k$ via binomial expansion.
   - `paramA_bounds` and `wIdx_spec`: verify $(2^k + 1)^k \le a$, disjointness from `idxS k` and
     `idxT k`, and the doubling bound $(w_{m+1})^k \le 2 (w_m)^k$.
2. **Section 2 (Complete residue system mod $a$ in `subsetSums (powSet k (idxS k))`)**:
   - `sum_pow_Icc_ge_paramA`: power-mean inequality (`pow_sum_le_card_mul_sum_pow`) yields
     $a \le 2^{k^2 - k} \sum_{j=1}^{2^k} j^k$.
   - `exists_subsetSum_modEq_paramA`: `AquiferMemo.exists_subset_sum_of_brown_condition` on
     `Finset.range (2^(k^2 - k)) ×ˢ Finset.Icc 1 (2^k)` with weight `(α, β) ↦ β^k` represents every
     residue `rem < a` mod $a$ as a subset sum of `powSet k (idxS k)` bounded by `∑ x ∈ idxS k, x^k`.
3. **Section 3 (Iterated forward differences, long AP in `subsetSums (powSet k (idxT k))`, and gluing)**:
   - `polyFwdDiff_coeff_step` / `iterFwdDiff_X_pow_eval`: iterating $p(X + h_i) - p(X)$ on $X^k$ in
     $\mathbb{Z}[X]$ yields the constant polynomial $k! \prod_{i=0}^{k-1} h_i$.
   - `diffPos_diffNeg_spec` / `diffPos_sub_diffNeg_pow`: with steps $h_i = 2^{2i+1}$, recursive
     disjoint even shift sets `diffPos k`, `diffNeg k` satisfy
     $\sum_{u \in P_k} (m + u)^k = a + \sum_{v \in N_k} (m + v)^k$ for all $m \in \mathbb{N}$.
   - `exists_ap_subsetSums_idxT`: stacking $t$ disjoint shifted blocks inside `idxT k` produces an
     arithmetic progression $\{c + j a : 0 \le j \le t\} \subseteq \text{subsetSums}(\text{powSet } k (\text{idxT } k))$.
   - `exists_interval_subsetSums_union`: combining Section 2 and the AP covers $[d, d + a)$, and
     Section 1 glues `Set.range (wIdx k)` to conclude `kthPowers_isAddComplete`.
-/

namespace Erdos345Work

open Finset

/- ### Core definitions -/

/-- Modulus `a = k! * 2^(k^2)` used in Graham/Kim's partition of `k`-th powers. -/
def paramA (k : ℕ) : ℕ := k.factorial * 2 ^ (k ^ 2)

/-- Threshold `r = 2^(k^2 - k) * a` separating the finite residue block `idxS` from the tail. -/
def paramR (k : ℕ) : ℕ := 2 ^ (k ^ 2 - k) * paramA k

/-- Image of a set of base natural numbers under `x ↦ x ^ k`. -/
def powSet (k : ℕ) (I : Set ℕ) : Set ℕ := (fun x : ℕ => x ^ k) '' I

/-- Finite set of bases `α * a + β` (`0 ≤ α < 2^(k^2 - k)`, `1 ≤ β ≤ 2^k`) generating all
residues modulo `paramA k`. -/
def idxS (k : ℕ) : Finset ℕ :=
  ((Finset.range (2 ^ (k ^ 2 - k))) ×ˢ (Finset.Icc 1 (2 ^ k))).image
    (fun p => p.1 * paramA k + p.2)

/-- Infinite set of even bases `≥ paramR k`, used to build arbitrarily long APs of step `paramA k`. -/
def idxT (k : ℕ) : Set ℕ := {x : ℕ | paramR k ≤ x ∧ Even x}

/-- Successor function enumerating bases in `([1, r) \ idxS) ∪ {x ≥ r | Odd x}` starting from
`2^k + 1`. -/
def wStep (k x : ℕ) : ℕ :=
  if x + 1 < paramR k then
    if x % paramA k = 0 then x + 2 ^ k + 1 else x + 1
  else
    x + 2

/-- Strictly increasing sequence of bases for the doubling tail `W`. -/
def wIdx (k : ℕ) : ℕ → ℕ
  | 0 => 2 ^ k + 1
  | m + 1 => wStep k (wIdx k m)

/-- Single forward difference `(D_h p)(X) = p(X + h) - p(X)` on `ℤ[X]`. -/
noncomputable def polyFwdDiff (h : ℤ) (p : Polynomial ℤ) : Polynomial ℤ :=
  p.comp (Polynomial.X + Polynomial.C h) - p

/-- `m`-fold iterated forward difference with step sequence `h : ℕ → ℤ`. -/
noncomputable def iterFwdDiff (h : ℕ → ℤ) : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, p => p
  | m + 1, p => polyFwdDiff (h m) (iterFwdDiff h m p)

/-- Upper bound `∑_{i < m} 2^(2i + 1)` on the shifts in `diffPos m` and `diffNeg m`. -/
def diffBound : ℕ → ℕ
  | 0 => 0
  | i + 1 => diffBound i + 2 ^ (2 * i + 1)

/-- Pair `(diffPos m, diffNeg m)` of disjoint even shift finsets for the `m`-fold forward
difference with steps `2^(2i + 1)`. -/
def diffPair : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({0}, ∅)
  | i + 1 =>
    let p := diffPair i
    (p.1.image (· + 2 ^ (2 * i + 1)) ∪ p.2, p.2.image (· + 2 ^ (2 * i + 1)) ∪ p.1)

/-- Positive-sign shift finset for the `m`-fold forward difference with steps `2^(2i + 1)`. -/
abbrev diffPos (m : ℕ) : Finset ℕ := (diffPair m).1

/-- Negative-sign shift finset for the `m`-fold forward difference with steps `2^(2i + 1)`. -/
abbrev diffNeg (m : ℕ) : Finset ℕ := (diffPair m).2

/- ### Section 1: Graham gluing criterion & doubling growth bounds -/

/-- Sum of subset sums from disjoint sets `U` and `W` lies in `subsetSums (U ∪ W)`. -/
lemma add_mem_subsetSums_union {U W : Set ℕ} (hUW : Disjoint U W)
    {x y : ℕ} (hx : x ∈ subsetSums U) (hy : y ∈ subsetSums W) :
    x + y ∈ subsetSums (U ∪ W) := by
  rcases hx with ⟨A, hAU, rfl⟩
  rcases hy with ⟨B, hBW, rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    exact Set.disjoint_left.mp hUW (hAU ha) (hBW hb)
  refine ⟨A ∪ B, ?_, (Finset.sum_union hAB).symm⟩
  intro z hz
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hA | hB
  · exact Or.inl (hAU hA)
  · exact Or.inr (hBW hB)

/-- Every natural number up to `(K - 1) + ∑_{j < m} w j` splits as `r + ∑_{j ∈ t} w j` with
`r < K` and `t ⊆ Finset.range m`, whenever `w 0 ≤ K` and `w (j + 1) ≤ 2 * w j`
(via `AquiferMemo.subsetSum_insert_covers`). -/
lemma exists_split_of_doubling_seq {K : ℕ} (hK : 0 < K) {w : ℕ → ℕ}
    (hw0 : w 0 ≤ K) (hstep : ∀ m, w (m + 1) ≤ 2 * w m) (m : ℕ) :
    ∀ x ≤ (K - 1) + ∑ j ∈ Finset.range m, w j,
      ∃ r < K, ∃ t ⊆ Finset.range m, x = r + ∑ j ∈ t, w j := by
  have hw_le : ∀ n, w n ≤ K + ∑ j ∈ Finset.range n, w j := by
    intro n
    induction n with
    | zero => simpa using hw0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hstep n
      omega
  let w' : ℕ ⊕ Fin (K - 1) → ℕ := Sum.elim w (fun _ => 1)
  let s : ℕ → Finset (ℕ ⊕ Fin (K - 1)) := fun n =>
    (Finset.univ.image Sum.inr) ∪ ((Finset.range n).image Sum.inl)
  have hsum : ∀ n, ∑ i ∈ s n, w' i = (K - 1) + ∑ j ∈ Finset.range n, w j := by
    intro n
    have hdisj : Disjoint (Finset.univ.image (Sum.inr : Fin (K - 1) → ℕ ⊕ Fin (K - 1)))
        ((Finset.range n).image Sum.inl) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, h⟩
      cases h
    dsimp [s, w']
    rw [Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab),
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inl.inj hab)]
    simp
  have hcov : ∀ n, ∀ x ≤ ∑ i ∈ s n, w' i, ∃ T ⊆ s n, ∑ i ∈ T, w' i = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx' : x ≤ (Finset.univ : Finset (Fin (K - 1))).card := by
        simpa [hsum 0] using hx
      obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq hx'
      refine ⟨U.image Sum.inr, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_image, s, Finset.range_zero, Finset.image_empty,
          Finset.union_empty] at hz ⊢
        rcases hz with ⟨a, _, rfl⟩
        exact ⟨a, Finset.mem_univ a, rfl⟩
      · rw [Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab)]
        simpa [w'] using hUcard
    | succ n ih =>
      have hnot : Sum.inl n ∉ s n := by
        simp [s]
      have hs_eq : s (n + 1) = insert (Sum.inl n) (s n) := by
        ext z
        rcases z with j | a
        · simp [s, Finset.range_add_one]
        · simp [s]
      rw [hs_eq]
      refine AquiferMemo.subsetSum_insert_covers hnot w' ih ?_
      rw [hsum n]
      have := hw_le n
      dsimp [w']
      omega
  intro x hx
  rw [← hsum m] at hx
  obtain ⟨T, hTs, hTx⟩ := hcov m x hx
  let t : Finset ℕ := (Finset.range m).filter (fun j => Sum.inl j ∈ T)
  let u : Finset (Fin (K - 1)) := Finset.univ.filter (fun a => Sum.inr a ∈ T)
  have hT_eq : T = u.image Sum.inr ∪ t.image Sum.inl := by
    ext z
    rcases z with j | a
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, t, u]
      constructor
      · intro hz
        right
        have hzs := hTs hz
        simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_range] at hzs
        rcases hzs with ⟨_, h⟩ | ⟨j', hj', hj'eq⟩
        · cases h
        · obtain rfl := Sum.inl.inj hj'eq
          exact ⟨_, ⟨Finset.mem_range.mpr hj', hz⟩, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨j', ⟨_, hj'⟩, hj'eq⟩)
        · cases h
        · obtain rfl := Sum.inl.inj hj'eq
          exact hj'
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, t, u]
      constructor
      · intro hz
        left
        exact ⟨a, ⟨Finset.mem_univ a, hz⟩, rfl⟩
      · rintro (⟨a', ⟨_, ha'⟩, ha'eq⟩ | ⟨_, _, h⟩)
        · obtain rfl := Sum.inr.inj ha'eq
          exact ha'
        · cases h
  have hdisj_ut : Disjoint (u.image (Sum.inr : Fin (K - 1) → ℕ ⊕ Fin (K - 1))) (t.image Sum.inl) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨_, _, rfl⟩
    rcases hz2 with ⟨_, _, h⟩
    cases h
  refine ⟨u.card, ?_, t, Finset.filter_subset _ _, ?_⟩
  · have : u.card ≤ K - 1 := by simpa using Finset.card_le_univ u
    omega
  · rw [← hTx, hT_eq, Finset.sum_union hdisj_ut,
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inr.inj hab),
      Finset.sum_image (by intro a _ b _ hab; exact Sum.inl.inj hab)]
    simp [w']

/-- Graham's gluing criterion: if `subsetSums U` covers an interval `[d, d + K)` (`0 < K`) and
`W` (disjoint from `U`) contains the range of an injective positive sequence `w` with `w 0 ≤ K`
and `w (m + 1) ≤ 2 * w m`, then `U ∪ W` is additively complete. -/
lemma isAddComplete_of_interval_and_doubling_seq {U W : Set ℕ} (hUW : Disjoint U W)
    {d K : ℕ} (hK : 0 < K) (hU : ∀ r < K, d + r ∈ subsetSums U)
    {w : ℕ → ℕ} (hw_inj : Function.Injective w) (hw_mem : ∀ m, w m ∈ W)
    (hw_pos : ∀ m, 0 < w m) (hw0 : w 0 ≤ K) (hstep : ∀ m, w (m + 1) ≤ 2 * w m) :
    IsAddComplete (U ∪ W) := by
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨d, fun n hn => ?_⟩
  have hsum_ge : ∀ m, m ≤ ∑ j ∈ Finset.range m, w j := by
    intro m
    calc m = ∑ _j ∈ Finset.range m, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range m, w j := Finset.sum_le_sum fun j _ => hw_pos j
  have hx_le : n - d ≤ (K - 1) + ∑ j ∈ Finset.range (n - d), w j :=
    le_trans (hsum_ge (n - d)) (Nat.le_add_left _ _)
  obtain ⟨r, hrK, t, _, hsplit⟩ := exists_split_of_doubling_seq hK hw0 hstep (n - d) (n - d) hx_le
  have hn_eq : n = (d + r) + ∑ j ∈ t, w j := by omega
  rw [hn_eq]
  refine add_mem_subsetSums_union hUW (hU r hrK) ?_
  refine ⟨t.image w, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact hw_mem j
  · rw [Finset.sum_image (fun a _ b _ hab => hw_inj hab)]

/-- Binomial doubling bound: if `2 * k * d ≤ x`, then `(x + d) ^ k ≤ 2 * x ^ k`. -/
lemma add_pow_le_two_mul_pow {k x d : ℕ} (h : 2 * k * d ≤ x) :
    (x + d) ^ k ≤ 2 * x ^ k := by
  have hterm : ∀ i ≤ k, 2 ^ i * (k.choose i * x ^ (k - i) * d ^ i) ≤ x ^ k := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hik : i < k := hi
      have hih := ih (le_of_lt hik)
      have hmul : (i + 1) * (2 ^ (i + 1) * (k.choose (i + 1) * x ^ (k - (i + 1)) * d ^ (i + 1))) ≤
          x ^ k := by
        have hch : k.choose (i + 1) * (i + 1) = k.choose i * (k - i) :=
          Nat.choose_succ_right_eq k i
        have hpow_x : x ^ (k - i) = x ^ (k - (i + 1)) * x := by
          have hsub : k - i = (k - (i + 1)) + 1 := by omega
          rw [hsub, pow_succ]
        have hstep_d : 2 * (k - i) * d ≤ x :=
          le_trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (Nat.sub_le k i))) h
        calc (i + 1) * (2 ^ (i + 1) * (k.choose (i + 1) * x ^ (k - (i + 1)) * d ^ (i + 1)))
            = 2 ^ i * ((k.choose (i + 1) * (i + 1)) * x ^ (k - (i + 1)) * d ^ i) * (2 * d) := by
                rw [pow_succ, pow_succ]; ring
          _ = 2 ^ i * ((k.choose i * (k - i)) * x ^ (k - (i + 1)) * d ^ i) * (2 * d) := by
                rw [hch]
          _ = 2 ^ i * (k.choose i * x ^ (k - (i + 1)) * d ^ i) * (2 * (k - i) * d) := by ring
          _ ≤ 2 ^ i * (k.choose i * x ^ (k - (i + 1)) * d ^ i) * x :=
                Nat.mul_le_mul_left _ hstep_d
          _ = 2 ^ i * (k.choose i * (x ^ (k - (i + 1)) * x) * d ^ i) := by ring
          _ = 2 ^ i * (k.choose i * x ^ (k - i) * d ^ i) := by rw [hpow_x]
          _ ≤ x ^ k := hih
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)) hmul
  have hgeom : ∀ n, ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.reduceSubDiff]
      have : 2 ^ (n + 1) + 2 * 2 ^ n = 2 * 2 ^ (n + 1) := by rw [pow_succ']; ring
      omega
  have hscaled : 2 ^ k * (x + d) ^ k ≤ 2 ^ k * (2 * x ^ k) := by
    rw [add_comm x d, add_pow, Finset.mul_sum]
    calc ∑ i ∈ Finset.range (k + 1), 2 ^ k * (d ^ i * x ^ (k - i) * k.choose i)
        ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) * x ^ k := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h2 : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hik]
          calc 2 ^ k * (d ^ i * x ^ (k - i) * k.choose i)
              = 2 ^ (k - i) * (2 ^ i * (k.choose i * x ^ (k - i) * d ^ i)) := by rw [h2]; ring
            _ ≤ 2 ^ (k - i) * x ^ k := Nat.mul_le_mul_left _ (hterm i hik)
      _ = (∑ i ∈ Finset.range (k + 1), 2 ^ (k - i)) * x ^ k := by rw [← Finset.sum_mul]
      _ ≤ (2 * 2 ^ k) * x ^ k := Nat.mul_le_mul_right _ (hgeom k)
      _ = 2 ^ k * (2 * x ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (by positivity)

/-- Basic inequalities and parity properties for `paramA k` and `paramR k` when `k ≥ 2`. -/
lemma paramA_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 < paramA k ∧
    2 * k * (2 ^ k + 1) ≤ paramA k ∧
    (2 ^ k + 1) ^ k ≤ paramA k ∧
    Even (paramR k) ∧
    4 * k ≤ paramR k - 1 := by
  have h2k_le_pow : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [pow_succ']
      omega
  have hk_fact : k ≤ k.factorial := Nat.self_le_factorial k
  have h2_fact : 2 ≤ k.factorial := by
    calc 2 = Nat.factorial 2 := by norm_num
      _ ≤ k.factorial := Nat.factorial_le hk
  have hk2 : k + 2 ≤ k ^ 2 := by nlinarith
  have hA_pos : 0 < paramA k := by unfold paramA; positivity
  have h2k_bound : 2 * k * (2 ^ k + 1) ≤ paramA k := by
    have hpow1 : 2 ^ k + 1 ≤ 2 * 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hpow2 : 2 ^ (k + 2) ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) hk2
    calc 2 * k * (2 ^ k + 1)
        ≤ 2 * k.factorial * (2 * 2 ^ k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk_fact) hpow1
      _ = k.factorial * 2 ^ (k + 2) := by rw [pow_add]; ring
      _ ≤ k.factorial * 2 ^ (k ^ 2) := Nat.mul_le_mul_left _ hpow2
      _ = paramA k := rfl
  have hpow_bound : (2 ^ k + 1) ^ k ≤ paramA k := by
    have h1 : (2 ^ k + 1) ^ k ≤ 2 * (2 ^ k) ^ k :=
      add_pow_le_two_mul_pow (by simpa using h2k_le_pow)
    calc (2 ^ k + 1) ^ k
        ≤ 2 * (2 ^ k) ^ k := h1
      _ = 2 * 2 ^ (k ^ 2) := by rw [← pow_mul, sq]
      _ ≤ k.factorial * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ h2_fact
      _ = paramA k := rfl
  have hA_even : Even (paramA k) := by
    unfold paramA
    have hk2_pos : 0 < k ^ 2 := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk2_pos.ne'
    rw [hm, pow_succ']
    exact ⟨k.factorial * 2 ^ m, by ring⟩
  have hR_even : Even (paramR k) := by
    unfold paramR
    rcases hA_even with ⟨r, hr⟩
    exact ⟨2 ^ (k ^ 2 - k) * r, by rw [hr]; ring⟩
  have hA_le_R : paramA k ≤ paramR k := by
    unfold paramR
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h4k_R : 4 * k ≤ paramR k - 1 := by
    have h2k_ge : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 10 * k ≤ paramR k := by nlinarith
    omega
  exact ⟨hA_pos, h2k_bound, hpow_bound, hR_even, h4k_R⟩

/-- Structural invariants of the tail base sequence `wIdx k`: strictly increasing, starts at
`2^k + 1`, stays disjoint from `idxS k` and `idxT k`, and satisfies the doubling bound on `k`-th
powers. -/
lemma wIdx_spec {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (wIdx k) ∧
    (∀ m, 2 ^ k + 1 ≤ wIdx k m) ∧
    (∀ m, (wIdx k m < paramR k ∧
        (wIdx k m % paramA k = 0 ∨ 2 ^ k + 1 ≤ wIdx k m % paramA k)) ∨
      (paramR k ≤ wIdx k m ∧ Odd (wIdx k m))) ∧
    (∀ m, (wIdx k (m + 1)) ^ k ≤ 2 * (wIdx k m) ^ k) := by
  obtain ⟨hA_pos, h2k_bound, _, hR_even, h4k_R⟩ := paramA_bounds hk
  have h2k_le_pow_all : ∀ n, 2 ≤ n → 2 * n ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [pow_succ']
      omega
  have h2k_le_pow : 2 * k ≤ 2 ^ k := h2k_le_pow_all k hk
  have hA_le_R : paramA k ≤ paramR k := by
    unfold paramR
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h2k1_lt_A : 2 ^ k + 1 < paramA k := by
    have : 4 ≤ 2 * k := by omega
    nlinarith
  have hstep_inv : ∀ x,
      2 ^ k + 1 ≤ x →
      ((x < paramR k ∧ (x % paramA k = 0 ∨ 2 ^ k + 1 ≤ x % paramA k)) ∨
        (paramR k ≤ x ∧ Odd x)) →
      2 ^ k + 1 ≤ wStep k x ∧
      ((wStep k x < paramR k ∧
          (wStep k x % paramA k = 0 ∨ 2 ^ k + 1 ≤ wStep k x % paramA k)) ∨
        (paramR k ≤ wStep k x ∧ Odd (wStep k x))) := by
    intro x hge hcase
    unfold wStep
    split_ifs with hlt hmod
    · have hdvd_x : paramA k ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hdvd_R : paramA k ∣ paramR k := ⟨2 ^ (k ^ 2 - k), by unfold paramR; ring⟩
      have hxR : x < paramR k := by omega
      obtain ⟨q1, hq1⟩ := hdvd_x
      obtain ⟨q2, hq2⟩ := hdvd_R
      have hq_lt : q1 < q2 := by
        by_contra hle
        have : q2 ≤ q1 := by omega
        have : paramR k ≤ x := by rw [hq1, hq2]; exact Nat.mul_le_mul_left _ this
        omega
      have hxA_le_R : x + paramA k ≤ paramR k := by
        rw [hq1, hq2]
        have : q1 + 1 ≤ q2 := hq_lt
        calc paramA k * q1 + paramA k = paramA k * (q1 + 1) := by ring
          _ ≤ paramA k * q2 := Nat.mul_le_mul_left _ this
      have hlt_R : x + 2 ^ k + 1 < paramR k := by omega
      have hmod_eq : (x + 2 ^ k + 1) % paramA k = 2 ^ k + 1 := by
        rw [add_assoc, Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h2k1_lt_A]
      exact ⟨by omega, Or.inl ⟨hlt_R, Or.inr (by omega)⟩⟩
    · have hge_mod : 2 ^ k + 1 ≤ x % paramA k := by
        rcases hcase with ⟨_, hmod0 | hmodge⟩ | ⟨_, _⟩
        · exact absurd hmod0 hmod
        · exact hmodge
        · omega
      have hmod_lt : x % paramA k < paramA k := Nat.mod_lt x hA_pos
      have hmod_succ : (x + 1) % paramA k = 0 ∨ 2 ^ k + 1 ≤ (x + 1) % paramA k := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hmod_lt) with hlt1 | heq1
        · right
          have hmod1 : (x + 1) % paramA k = x % paramA k + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < paramA k), Nat.mod_eq_of_lt hlt1]
          omega
        · left
          have heq1' : x % paramA k + 1 = paramA k := heq1
          have : x + 1 = paramA k * (x / paramA k + 1) := by
            have hdiv := (Nat.div_add_mod x (paramA k)).symm
            calc x + 1 = paramA k * (x / paramA k) + (x % paramA k + 1) := by omega
              _ = paramA k * (x / paramA k) + paramA k := by rw [heq1']
              _ = paramA k * (x / paramA k + 1) := by ring
          rw [this, Nat.mul_mod_right]
      exact ⟨by omega, Or.inl ⟨hlt, hmod_succ⟩⟩
    · have hodd_x : Odd x := by
        rcases hcase with ⟨hxR, _⟩ | ⟨_, hodd⟩
        · have hx_eq : x + 1 = paramR k := by omega
          rcases hR_even with ⟨t, ht⟩
          have ht_pos : 1 ≤ t := by omega
          refine ⟨t - 1, ?_⟩
          omega
        · exact hodd
      rcases hodd_x with ⟨t, ht⟩
      exact ⟨by omega, Or.inr ⟨by omega, ⟨t + 1, by omega⟩⟩⟩
  have hinv : ∀ m, 2 ^ k + 1 ≤ wIdx k m ∧
      ((wIdx k m < paramR k ∧
          (wIdx k m % paramA k = 0 ∨ 2 ^ k + 1 ≤ wIdx k m % paramA k)) ∨
        (paramR k ≤ wIdx k m ∧ Odd (wIdx k m))) := by
    intro m
    induction m with
    | zero =>
      refine ⟨le_rfl, Or.inl ⟨lt_of_lt_of_le h2k1_lt_A hA_le_R, Or.inr ?_⟩⟩
      rw [wIdx, Nat.mod_eq_of_lt h2k1_lt_A]
    | succ m ih =>
      rw [wIdx]
      exact hstep_inv (wIdx k m) ih.1 ih.2
  refine ⟨strictMono_nat_of_lt_succ fun m => ?_, fun m => (hinv m).1, fun m => (hinv m).2, fun m => ?_⟩
  · rw [wIdx]
    unfold wStep
    split_ifs <;> omega
  · rw [wIdx]
    obtain ⟨hge, hcase⟩ := hinv m
    unfold wStep
    split_ifs with hlt hmod
    · rw [add_assoc]
      refine add_pow_le_two_mul_pow ?_
      have hdvd_x : paramA k ∣ wIdx k m := Nat.dvd_of_mod_eq_zero hmod
      have hx_pos : 0 < wIdx k m := by omega
      have hA_le_x : paramA k ≤ wIdx k m := Nat.le_of_dvd hx_pos hdvd_x
      exact le_trans h2k_bound hA_le_x
    · refine add_pow_le_two_mul_pow ?_
      omega
    · refine add_pow_le_two_mul_pow ?_
      have : 4 * k ≤ wIdx k m := by
        rcases hcase with ⟨hxR, _⟩ | ⟨hxR, _⟩
        · have : wIdx k m = paramR k - 1 := by omega
          omega
        · omega
      calc 2 * k * 2 = 4 * k := by ring
        _ ≤ wIdx k m := this

/- ### Section 2: Complete residue system mod `paramA k` in `subsetSums (powSet k (idxS k))` -/

/-- Power-mean lower bound: `paramA k ≤ 2^(k^2 - k) * ∑_{j=1}^{2^k} j^k` for `k ≥ 2`. -/
lemma sum_pow_Icc_ge_paramA {k : ℕ} (hk : 2 ≤ k) :
    paramA k ≤ 2 ^ (k ^ 2 - k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), j ^ k := by
  sorry

/-- Every residue `rem < paramA k` is realized modulo `paramA k` by a subset sum of
`powSet k (idxS k)` bounded above by `∑ x ∈ idxS k, x ^ k`
(via `AquiferMemo.exists_subset_sum_of_brown_condition`). -/
lemma exists_subsetSum_modEq_paramA {k : ℕ} (hk : 2 ≤ k) {rem : ℕ} (hrem : rem < paramA k) :
    ∃ s ∈ subsetSums (powSet k (idxS k : Set ℕ)),
      s ≡ rem [MOD paramA k] ∧ s ≤ ∑ x ∈ idxS k, x ^ k := by
  sorry

/- ### Section 3: Iterated forward differences, AP in `subsetSums (powSet k (idxT k))`, and gluing -/

/-- Applying `polyFwdDiff h` to a polynomial of degree at most `d` drops the degree bound by `1`
and multiplies the `d`-th coefficient by `d * h`. -/
lemma polyFwdDiff_coeff_step (h : ℤ) (p : Polynomial ℤ) (d : ℕ)
    (hdeg : ∀ j > d, p.coeff j = 0) :
    (∀ j > d - 1, (polyFwdDiff h p).coeff j = 0) ∧
    (0 < d → (polyFwdDiff h p).coeff (d - 1) = (d : ℤ) * h * p.coeff d) := by
  sorry

/-- The `k`-fold iterated forward difference of `X ^ k` with steps `h : ℕ → ℤ` is the constant
`k! * ∏_{i < k} h i`. -/
lemma iterFwdDiff_X_pow_eval (k : ℕ) (h : ℕ → ℤ) (m : ℤ) :
    (iterFwdDiff h k (Polynomial.X ^ k)).eval m =
      (k.factorial : ℤ) * ∏ i ∈ Finset.range k, h i := by
  sorry

/-- The shift finsets `diffPos k` and `diffNeg k` are disjoint and consist of even natural numbers
at most `diffBound k`. -/
lemma diffPos_diffNeg_spec (k : ℕ) :
    Disjoint (diffPos k) (diffNeg k) ∧
    (∀ u ∈ diffPos k, Even u ∧ u ≤ diffBound k) ∧
    (∀ v ∈ diffNeg k, Even v ∧ v ≤ diffBound k) := by
  sorry

/-- Exact `k`-th power difference identity: for every `k, m : ℕ`,
`∑_{u ∈ diffPos k} (m + u)^k = paramA k + ∑_{v ∈ diffNeg k} (m + v)^k`. -/
lemma diffPos_sub_diffNeg_pow (k m : ℕ) :
    ∑ u ∈ diffPos k, (m + u) ^ k = paramA k + ∑ v ∈ diffNeg k, (m + v) ^ k := by
  sorry

/-- Arbitrarily long arithmetic progression with step `paramA k` inside
`subsetSums (powSet k (idxT k))`. -/
lemma exists_ap_subsetSums_idxT {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    ∃ c : ℕ, ∀ j ≤ t, c + j * paramA k ∈ subsetSums (powSet k (idxT k)) := by
  sorry

/-- Combining the complete residue system in `idxS k` with the long AP in `idxT k` produces
`paramA k` consecutive subset sums `[d, d + paramA k)` in `powSet k (idxS k ∪ idxT k)`. -/
lemma exists_interval_subsetSums_union {k : ℕ} (hk : 2 ≤ k) :
    ∃ d : ℕ, ∀ off < paramA k,
      d + off ∈ subsetSums (powSet k ((idxS k : Set ℕ) ∪ idxT k)) := by
  sorry

/- ### Main theorem -/

/-- Every set of positive `k`-th powers (`k ≥ 1`) is additively complete
(`Erdos345.kthPowers_isAddComplete`). -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (Erdos345.kthPowers k) := by
  intro k hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk1
  · -- Case `k = 1`: every `m ≥ 1` is a singleton sum `{m}` in `kthPowers 1`.
    rw [IsAddComplete, Filter.eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    refine ⟨{m}, ?_, by simp⟩
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    exact ⟨x, by omega, by rw [pow_one]⟩
  · -- Case `k ≥ 2`: glue the `[d, d + paramA k)` block in `idxS ∪ idxT` with the doubling tail `wIdx`.
    have hk2 : 2 ≤ k := hk1
    obtain ⟨ha_pos, ha_gap, hw0_le, hr_even, hr_gap⟩ := paramA_bounds hk2
    obtain ⟨hw_mono, hw_ge, hw_inv, hw_dbl⟩ := wIdx_spec hk2
    obtain ⟨d, hd⟩ := exists_interval_subsetSums_union hk2
    set U : Set ℕ := powSet k ((idxS k : Set ℕ) ∪ idxT k)
    set W : Set ℕ := powSet k (Set.range (wIdx k))
    have hpow_inj : Function.Injective (fun x : ℕ => x ^ k) :=
      (Nat.pow_left_strictMono (by omega : k ≠ 0)).injective
    have hUW_idx : Disjoint ((idxS k : Set ℕ) ∪ idxT k) (Set.range (wIdx k)) := by
      rw [Set.disjoint_left]
      rintro x (hxS | hxT) ⟨m, rfl⟩
      · simp only [Finset.mem_coe, idxS, Finset.mem_image, Finset.mem_product,
          Finset.mem_range, Finset.mem_Icc] at hxS
        rcases hxS with ⟨⟨α, β⟩, ⟨hα, hβ1, hβ2⟩, hxeq⟩
        have hβlt : β < paramA k := by
          have : 2 ^ k + 1 ≤ paramA k := by
            have := ha_gap
            nlinarith
          omega
        have hxlt : wIdx k m < paramR k := by
          rw [← hxeq, paramR]
          have hα1 : α + 1 ≤ 2 ^ (k ^ 2 - k) := hα
          nlinarith
        have hmod : wIdx k m % paramA k = β := by
          rw [← hxeq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hβlt]
        rcases hw_inv m with ⟨_, h0 | hbig⟩ | ⟨hge, _⟩
        · omega
        · omega
        · omega
      · rcases hxT with ⟨hge, heven⟩
        rcases hw_inv m with ⟨hlt, _⟩ | ⟨_, hodd⟩
        · exact absurd hlt (not_lt.mpr hge)
        · exact (Nat.not_even_iff_odd.mpr hodd) heven
    have hUW : Disjoint U W := by
      rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hxz⟩
      have hxz' : x = z := hpow_inj hxz.symm
      subst hxz'
      exact Set.disjoint_left.mp hUW_idx hx hz
    have hcomp : IsAddComplete (U ∪ W) :=
      isAddComplete_of_interval_and_doubling_seq hUW ha_pos hd
        (w := fun m => (wIdx k m) ^ k)
        (hpow_inj.comp hw_mono.injective)
        (fun m => ⟨wIdx k m, ⟨m, rfl⟩, rfl⟩)
        (fun m => pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) (hw_ge m)) k)
        (by simpa [wIdx] using hw0_le)
        hw_dbl
    refine hcomp.mono ?_
    rintro y (⟨x, hxS | hxT, rfl⟩ | ⟨x, ⟨m, rfl⟩, rfl⟩)
    · simp only [Finset.mem_coe, idxS, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at hxS
      rcases hxS with ⟨⟨α, β⟩, ⟨_, hβ1, _⟩, rfl⟩
      exact ⟨α * paramA k + β, by omega, rfl⟩
    · refine ⟨x, ?_, rfl⟩
      have hr_pos : 0 < paramR k := by
        rw [paramR]
        exact Nat.mul_pos (by positivity) ha_pos
      exact lt_of_lt_of_le hr_pos hxT.1
    · exact ⟨wIdx k m, Nat.lt_of_lt_of_le (Nat.succ_pos _) (hw_ge m), rfl⟩

end Erdos345Work
