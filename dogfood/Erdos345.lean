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
  have hfact : k.factorial ≤ 2 ^ (k ^ 2 - k) := by
    clear hk
    induction k with
    | zero => norm_num
    | succ n ih =>
      have hle1 : n + 1 ≤ 2 ^ n := by
        clear ih
        induction n with
        | zero => norm_num
        | succ m ihm =>
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ']
          omega
      have hn2 : n ≤ n ^ 2 := by
        cases n with
        | zero => norm_num
        | succ m => nlinarith
      have hexp : n + (n ^ 2 - n) ≤ (n + 1) ^ 2 - (n + 1) := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      rw [Nat.factorial_succ]
      calc (n + 1) * n.factorial ≤ 2 ^ n * 2 ^ (n ^ 2 - n) := Nat.mul_le_mul hle1 ih
        _ = 2 ^ (n + (n ^ 2 - n)) := (pow_add 2 n (n ^ 2 - n)).symm
        _ ≤ 2 ^ ((n + 1) ^ 2 - (n + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  have hsum_id : 2 ^ (2 * k - 1) ≤ ∑ j ∈ Finset.Icc 1 (2 ^ k), j := by
    have hrange_eq : Finset.range (2 ^ k + 1) = insert 0 (Finset.Icc 1 (2 ^ k)) := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (2 ^ k) := by simp
    have hsum_eq : ∑ j ∈ Finset.range (2 ^ k + 1), j = ∑ j ∈ Finset.Icc 1 (2 ^ k), j := by
      rw [hrange_eq, Finset.sum_insert h0_not, zero_add]
    have hmul2 := Finset.sum_range_id_mul_two (2 ^ k + 1)
    rw [hsum_eq, Nat.add_sub_cancel] at hmul2
    have h2k_le : 2 ^ (2 * k - 1) * 2 ≤ (2 ^ k + 1) * 2 ^ k := by
      have hexp : 2 * k - 1 + 1 = 2 * k := by omega
      calc 2 ^ (2 * k - 1) * 2 = 2 ^ (2 * k - 1 + 1) := (pow_succ 2 (2 * k - 1)).symm
        _ = 2 ^ (2 * k) := by rw [hexp]
        _ = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
        _ ≤ (2 ^ k + 1) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    linarith
  have hk1 : 1 ≤ k := by omega
  have hpow_mean := pow_sum_le_card_mul_sum_pow (s := Finset.Icc 1 (2 ^ k))
    (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) (k - 1)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  have hcard : (Finset.Icc 1 (2 ^ k)).card = 2 ^ k := by simp
  simp only [hk_eq, hcard, Nat.cast_id] at hpow_mean
  have hcard_pow : (2 ^ k) ^ (k - 1) = 2 ^ (k ^ 2 - k) := by
    rw [← pow_mul]
    congr 1
    calc k * (k - 1) = k * k - k * 1 := Nat.mul_sub_left_distrib k k 1
      _ = k ^ 2 - k := by rw [sq, mul_one]
  rw [hcard_pow] at hpow_mean
  have hk2_le : k ≤ k ^ 2 := by nlinarith
  have hexp_eq : (2 * k - 1) * k = (k ^ 2 - k) + k ^ 2 := by
    have h1 : (2 * k - 1) * k = 2 * k * k - 1 * k := Nat.sub_mul (2 * k) 1 k
    have h2 : 2 * k * k = 2 * k ^ 2 := by ring
    omega
  calc paramA k = k.factorial * 2 ^ (k ^ 2) := rfl
    _ ≤ 2 ^ (k ^ 2 - k) * 2 ^ (k ^ 2) := Nat.mul_le_mul_right _ hfact
    _ = 2 ^ ((k ^ 2 - k) + k ^ 2) := (pow_add 2 (k ^ 2 - k) (k ^ 2)).symm
    _ = 2 ^ ((2 * k - 1) * k) := by rw [hexp_eq]
    _ = (2 ^ (2 * k - 1)) ^ k := pow_mul 2 (2 * k - 1) k
    _ ≤ (∑ j ∈ Finset.Icc 1 (2 ^ k), j) ^ k := Nat.pow_le_pow_left hsum_id k
    _ ≤ 2 ^ (k ^ 2 - k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), j ^ k := hpow_mean

/-- Every residue `rem < paramA k` is realized modulo `paramA k` by a subset sum of
`powSet k (idxS k)` bounded above by `∑ x ∈ idxS k, x ^ k`
(via `AquiferMemo.exists_subset_sum_of_brown_condition`). -/
lemma exists_subsetSum_modEq_paramA {k : ℕ} (hk : 2 ≤ k) {rem : ℕ} (hrem : rem < paramA k) :
    ∃ s ∈ subsetSums (powSet k (idxS k : Set ℕ)),
      s ≡ rem [MOD paramA k] ∧ s ≤ ∑ x ∈ idxS k, x ^ k := by
  let U : Finset (ℕ × ℕ) := Finset.range (2 ^ (k ^ 2 - k)) ×ˢ Finset.Icc 1 (2 ^ k)
  let w : ℕ × ℕ → ℕ := fun p => p.2 ^ k
  have hk_ne : k ≠ 0 := by omega
  have hbrown : ∀ x ∈ U, w x ≤ ∑ y ∈ U with w y < w x, w y + 1 := by
    intro ⟨α, β⟩ hmem
    simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
    rcases hmem with ⟨_, hβ1, hβ2⟩
    rcases eq_or_lt_of_le hβ1 with rfl | hβgt
    · simp [w]
    · have hβ0_mem : β - 1 ∈ Finset.Icc 1 (2 ^ k) := by
        simp only [Finset.mem_Icc]
        omega
      let S₀ : Finset (ℕ × ℕ) := Finset.range (2 ^ (k ^ 2 - k)) ×ˢ {β - 1}
      have hS₀_sub : S₀ ⊆ U.filter (fun y => w y < w (α, β)) := by
        intro ⟨α', β'⟩ hy
        simp only [S₀, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hy
        rcases hy with ⟨hα', rfl⟩
        simp only [Finset.mem_filter, U, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        refine ⟨⟨hα', by omega, by omega⟩, ?_⟩
        dsimp [w]
        exact Nat.pow_lt_pow_left (by omega : β - 1 < β) hk_ne
      have hsum_S₀ : ∑ y ∈ S₀, w y = 2 ^ (k ^ 2 - k) * (β - 1) ^ k := by
        simp [S₀, w]
      have hk_le : k ≤ k ^ 2 - k := by
        have : 2 * k ≤ k ^ 2 := by nlinarith
        omega
      have hβ_le : β ≤ 2 * (β - 1) := by omega
      have hpow_le : β ^ k ≤ 2 ^ (k ^ 2 - k) * (β - 1) ^ k := by
        calc β ^ k ≤ (2 * (β - 1)) ^ k := Nat.pow_le_pow_left hβ_le k
          _ = 2 ^ k * (β - 1) ^ k := Nat.mul_pow 2 (β - 1) k
          _ ≤ 2 ^ (k ^ 2 - k) * (β - 1) ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk_le)
      have hsum_le : ∑ y ∈ S₀, w y ≤ ∑ y ∈ U with w y < w (α, β), w y :=
        Finset.sum_le_sum_of_subset hS₀_sub
      exact calc w (α, β) = β ^ k := rfl
        _ ≤ 2 ^ (k ^ 2 - k) * (β - 1) ^ k := hpow_le
        _ = ∑ y ∈ S₀, w y := hsum_S₀.symm
        _ ≤ ∑ y ∈ U with w y < w (α, β), w y := hsum_le
        _ ≤ (∑ y ∈ U with w y < w (α, β), w y) + 1 := Nat.le_succ _
  have hsum_U : ∑ p ∈ U, w p = 2 ^ (k ^ 2 - k) * ∑ j ∈ Finset.Icc 1 (2 ^ k), j ^ k := by
    dsimp [U, w]
    rw [Finset.sum_product]
    simp [Finset.mul_sum]
  have hrem_le : rem ≤ ∑ p ∈ U, w p := by
    rw [hsum_U]
    exact le_trans (le_of_lt hrem) (sum_pow_Icc_ge_paramA hk)
  obtain ⟨T, hTU, hTsum⟩ := AquiferMemo.exists_subset_sum_of_brown_condition U w hbrown rem hrem_le
  let φ : ℕ × ℕ → ℕ := fun p => p.1 * paramA k + p.2
  let ψ : ℕ × ℕ → ℕ := fun p => (φ p) ^ k
  have h2k_lt_A : 2 ^ k < paramA k := by
    unfold paramA
    have hk2 : 2 ≤ k.factorial := by
      have : 2 = Nat.factorial 2 := by norm_num
      rw [this]
      exact Nat.factorial_le hk
    have hpow : 2 ^ k < 2 ^ (k ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    calc 2 ^ k < 2 ^ (k ^ 2) := hpow
      _ ≤ k.factorial * 2 ^ (k ^ 2) := Nat.le_mul_of_pos_left _ (by positivity)
  have hφ_inj : ∀ p₁ ∈ U, ∀ p₂ ∈ U, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
    dsimp [φ] at heq
    have hb1 : b₁ < paramA k := lt_of_le_of_lt h₁.2.2 h2k_lt_A
    have hb2 : b₂ < paramA k := lt_of_le_of_lt h₂.2.2 h2k_lt_A
    have hmod : b₁ = b₂ := by
      have := congrArg (· % paramA k) heq
      rw [mul_comm a₁ (paramA k), mul_comm a₂ (paramA k),
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
      exact this
    subst hmod
    have ha : a₁ = a₂ := by
      have hA_pos : 0 < paramA k := Nat.mul_pos (Nat.factorial_pos k) (by positivity)
      have h1 : a₁ * paramA k = a₂ * paramA k := by omega
      exact Nat.eq_of_mul_eq_mul_right hA_pos h1
    subst ha
    rfl
  have hψ_inj : ∀ p₁ ∈ U, ∀ p₂ ∈ U, ψ p₁ = ψ p₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    exact hφ_inj p₁ h₁ p₂ h₂ (Nat.pow_left_injective hk_ne heq)
  refine ⟨∑ z ∈ T.image ψ, z, ⟨T.image ψ, ?_, rfl⟩, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨p, hpT, rfl⟩
    refine ⟨φ p, ?_, rfl⟩
    simp only [Finset.mem_coe, idxS, Finset.mem_image]
    exact ⟨p, hTU hpT, rfl⟩
  · rw [Finset.sum_image (fun p₁ h₁ p₂ h₂ => hψ_inj p₁ (hTU h₁) p₂ (hTU h₂))]
    rw [← hTsum]
    refine Nat.ModEq.sum fun p _ => ?_
    refine Nat.ModEq.pow k ?_
    dsimp [φ]
    rw [Nat.ModEq, mul_comm p.1 (paramA k), Nat.mul_add_mod]
  · rw [Finset.sum_image (fun p₁ h₁ p₂ h₂ => hψ_inj p₁ (hTU h₁) p₂ (hTU h₂))]
    have h1 : ∑ p ∈ T, ψ p ≤ ∑ p ∈ U, ψ p := Finset.sum_le_sum_of_subset hTU
    have h2 : ∑ p ∈ U, ψ p = ∑ x ∈ idxS k, x ^ k := by
      change ∑ p ∈ U, (φ p) ^ k = ∑ x ∈ U.image φ, x ^ k
      exact (Finset.sum_image (f := fun x : ℕ => x ^ k)
        (fun p₁ h₁ p₂ h₂ => hφ_inj p₁ h₁ p₂ h₂)).symm
    omega

/- ### Section 3: Iterated forward differences, AP in `subsetSums (powSet k (idxT k))`, and gluing -/

/-- Applying `polyFwdDiff h` to a polynomial of degree at most `d` drops the degree bound by `1`
and multiplies the `d`-th coefficient by `d * h`. -/
lemma polyFwdDiff_coeff_step (h : ℤ) (p : Polynomial ℤ) (d : ℕ)
    (hdeg : ∀ j > d, p.coeff j = 0) :
    (∀ j > d - 1, (polyFwdDiff h p).coeff j = 0) ∧
    (0 < d → (polyFwdDiff h p).coeff (d - 1) = (d : ℤ) * h * p.coeff d) := by
  have hp_sum : p = ∑ n ∈ Finset.range (d + 1), Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    ext j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ d
    · have hjmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      rw [Finset.sum_eq_single j]
      · simp
      · intro n _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd hjmem hnot
    · have hjgt : d < j := by omega
      rw [hdeg j hjgt]
      symm
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hne : j ≠ n := by omega
      simp [hne]
  have hcoeff_eq : ∀ j, (polyFwdDiff h p).coeff j =
      ∑ n ∈ Finset.range (d + 1),
        p.coeff n * (((Polynomial.X + Polynomial.C h) ^ n).coeff j - (Polynomial.X ^ n).coeff j) := by
    intro j
    unfold polyFwdDiff
    conv_lhs => rw [hp_sum]
    rw [Polynomial.sum_comp, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.C_mul_comp, Polynomial.X_pow_comp, ← Polynomial.coeff_sub, ← mul_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  have hterm_zero : ∀ n j, n ≤ j →
      ((Polynomial.X + Polynomial.C h) ^ n).coeff j - (Polynomial.X ^ n).coeff j = 0 := by
    intro n j hnj
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hnj with rfl | hlt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hlt, ne_of_gt hlt]
  refine ⟨fun j hj => ?_, fun hd => ?_⟩
  · rw [hcoeff_eq]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnj : n ≤ j := by omega
    rw [hterm_zero n j hnj, mul_zero]
  · rw [hcoeff_eq]
    rw [Finset.sum_eq_single d]
    · rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow]
      have hne : d - 1 ≠ d := by omega
      have hsub : d - (d - 1) = 1 := by omega
      have hchoose : d.choose (d - 1) = d := by
        have hsym := Nat.choose_symm (by omega : 1 ≤ d)
        rw [hsym, Nat.choose_one_right]
      simp [hne, hsub, hchoose]
      ring
    · intro n hn hnd
      have hnle : n ≤ d - 1 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        omega
      rw [hterm_zero n (d - 1) hnle, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

/-- The `k`-fold iterated forward difference of `X ^ k` with steps `h : ℕ → ℤ` is the constant
`k! * ∏_{i < k} h i`. -/
lemma iterFwdDiff_X_pow_eval (k : ℕ) (h : ℕ → ℤ) (m : ℤ) :
    (iterFwdDiff h k (Polynomial.X ^ k)).eval m =
      (k.factorial : ℤ) * ∏ i ∈ Finset.range k, h i := by
  have hinv : ∀ r ≤ k,
      (∀ j > k - r, (iterFwdDiff h r (Polynomial.X ^ k)).coeff j = 0) ∧
      (iterFwdDiff h r (Polynomial.X ^ k)).coeff (k - r) =
        (∏ i ∈ Finset.range r, ((k - i : ℕ) : ℤ)) * ∏ i ∈ Finset.range r, h i := by
    intro r hr
    induction r with
    | zero =>
      simp only [iterFwdDiff, tsub_zero, Finset.range_zero, Finset.prod_empty, mul_one]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [Polynomial.coeff_X_pow]
        simp [ne_of_gt hj]
      · rw [Polynomial.coeff_X_pow]
        simp
    | succ r ih =>
      have hrk : r < k := hr
      obtain ⟨ih_deg, ih_lead⟩ := ih (le_of_lt hrk)
      have hstep := polyFwdDiff_coeff_step (h r) (iterFwdDiff h r (Polynomial.X ^ k)) (k - r) ih_deg
      have hsub_eq : (k - r) - 1 = k - (r + 1) := by omega
      change (∀ j > k - (r + 1), (polyFwdDiff (h r) (iterFwdDiff h r (Polynomial.X ^ k))).coeff j = 0) ∧
        (polyFwdDiff (h r) (iterFwdDiff h r (Polynomial.X ^ k))).coeff (k - (r + 1)) =
          (∏ i ∈ Finset.range (r + 1), ((k - i : ℕ) : ℤ)) * ∏ i ∈ Finset.range (r + 1), h i
      refine ⟨fun j hj => hstep.1 j (by omega), ?_⟩
      rw [← hsub_eq, hstep.2 (by omega), ih_lead, Finset.prod_range_succ, Finset.prod_range_succ]
      ring
  obtain ⟨hq_deg, hq_const⟩ := hinv k le_rfl
  rw [Nat.sub_self] at hq_deg hq_const
  set q := iterFwdDiff h k (Polynomial.X ^ k)
  have hq_C : q = Polynomial.C (q.coeff 0) := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      rw [Polynomial.coeff_C]
      simp [hq_deg (j + 1) (Nat.succ_pos j)]
  have hprod_fact : ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
    clear hq_deg hq_const q hq_C hinv
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero]
      simp only [Nat.succ_sub_succ_eq_sub]
      rw [ih, Nat.factorial_succ, mul_comm]
  have hprod_cast : (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℤ)) = (k.factorial : ℤ) := by
    rw [← Nat.cast_prod, hprod_fact]
  calc q.eval m = (Polynomial.C (q.coeff 0)).eval m := by rw [← hq_C]
    _ = q.coeff 0 := Polynomial.eval_C
    _ = (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℤ)) * ∏ i ∈ Finset.range k, h i := hq_const
    _ = (k.factorial : ℤ) * ∏ i ∈ Finset.range k, h i := by rw [hprod_cast]

/-- Strict upper bound `diffBound i < 2 ^ (2 * i + 1)` ensuring shift blocks remain disjoint. -/
lemma diffBound_lt (i : ℕ) : diffBound i < 2 ^ (2 * i + 1) := by
  induction i with
  | zero => norm_num [diffBound]
  | succ i ih =>
    rw [diffBound]
    have hpow : 2 * 2 ^ (2 * i + 1) < 2 ^ (2 * (i + 1) + 1) := by
      have hpos : 0 < 2 ^ (2 * i + 1) := by positivity
      have heq : 2 ^ (2 * (i + 1) + 1) = 4 * 2 ^ (2 * i + 1) := by
        have hexp : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by ring
        rw [hexp, pow_add]
        ring
      omega
    omega

/-- Every `diffBound i` is even. -/
lemma diffBound_even (i : ℕ) : Even (diffBound i) := by
  induction i with
  | zero => simp [diffBound]
  | succ i ih =>
    rw [diffBound]
    refine ih.add ⟨2 ^ (2 * i), ?_⟩
    rw [pow_succ']
    ring

/-- The shift finsets `diffPos k` and `diffNeg k` are disjoint and consist of even natural numbers
at most `diffBound k`. -/
lemma diffPos_diffNeg_spec (k : ℕ) :
    Disjoint (diffPos k) (diffNeg k) ∧
    (∀ u ∈ diffPos k, Even u ∧ u ≤ diffBound k) ∧
    (∀ v ∈ diffNeg k, Even v ∧ v ≤ diffBound k) := by
  induction k with
  | zero =>
    simp [diffPos, diffNeg, diffPair, diffBound]
  | succ i ih =>
    rcases ih with ⟨hdisj, hpos, hneg⟩
    set s := 2 ^ (2 * i + 1)
    have hs_even : Even s := ⟨2 ^ (2 * i), by dsimp [s]; rw [pow_succ]; ring⟩
    have hlt_s : diffBound i < s := diffBound_lt i
    have hinj : Function.Injective (fun x : ℕ => x + s) := add_left_injective s
    have hP_lt : ∀ u ∈ diffPos i, u < s := fun u hu => lt_of_le_of_lt (hpos u hu).2 hlt_s
    have hN_lt : ∀ v ∈ diffNeg i, v < s := fun v hv => lt_of_le_of_lt (hneg v hv).2 hlt_s
    have hdisj_Pi_N : Disjoint ((diffPos i).image (· + s)) (diffNeg i) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨u, _, rfl⟩
      have := hN_lt (u + s) hy2
      omega
    have hdisj_Pi_P : Disjoint ((diffPos i).image (· + s)) (diffPos i) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨u, _, rfl⟩
      have := hP_lt (u + s) hy2
      omega
    have hdisj_Ni_P : Disjoint ((diffNeg i).image (· + s)) (diffPos i) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨v, _, rfl⟩
      have := hP_lt (v + s) hy2
      omega
    have hdisj_Ni_N : Disjoint ((diffNeg i).image (· + s)) (diffNeg i) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨v, _, rfl⟩
      have := hN_lt (v + s) hy2
      omega
    have hdisj_img : Disjoint ((diffPos i).image (· + s)) ((diffNeg i).image (· + s)) :=
      (Finset.disjoint_image hinj).mpr hdisj
    refine ⟨?_, ?_, ?_⟩
    · show Disjoint ((diffPos i).image (· + s) ∪ diffNeg i) ((diffNeg i).image (· + s) ∪ diffPos i)
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_img, hdisj_Pi_P⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_Ni_N.symm, hdisj.symm⟩⟩
    · intro u hu
      change u ∈ (diffPos i).image (· + s) ∪ diffNeg i at hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · rcases Finset.mem_image.mp hu1 with ⟨u₀, hu₀, rfl⟩
        obtain ⟨hu₀_even, hu₀_le⟩ := hpos u₀ hu₀
        exact ⟨hu₀_even.add hs_even, by rw [diffBound]; omega⟩
      · obtain ⟨hu_even, hu_le⟩ := hneg u hu2
        exact ⟨hu_even, by rw [diffBound]; omega⟩
    · intro v hv
      change v ∈ (diffNeg i).image (· + s) ∪ diffPos i at hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_image.mp hv1 with ⟨v₀, hv₀, rfl⟩
        obtain ⟨hv₀_even, hv₀_le⟩ := hneg v₀ hv₀
        exact ⟨hv₀_even.add hs_even, by rw [diffBound]; omega⟩
      · obtain ⟨hv_even, hv_le⟩ := hpos v hv2
        exact ⟨hv_even, by rw [diffBound]; omega⟩

/-- Exact `k`-th power difference identity: for every `k, m : ℕ`,
`∑_{u ∈ diffPos k} (m + u)^k = paramA k + ∑_{v ∈ diffNeg k} (m + v)^k`. -/
lemma diffPos_sub_diffNeg_pow (k m : ℕ) :
    ∑ u ∈ diffPos k, (m + u) ^ k = paramA k + ∑ v ∈ diffNeg k, (m + v) ^ k := by
  let h : ℕ → ℤ := fun j => (2 : ℤ) ^ (2 * j + 1)
  have hdiff_eval : ∀ (i : ℕ) (p : Polynomial ℤ) (x : ℤ),
      (iterFwdDiff h i p).eval x =
        (∑ u ∈ diffPos i, p.eval (x + (u : ℤ))) -
        (∑ v ∈ diffNeg i, p.eval (x + (v : ℤ))) := by
    intro i p
    induction i with
    | zero =>
      intro x
      simp [iterFwdDiff, diffPos, diffNeg, diffPair]
    | succ i ih =>
      intro x
      have hstep : (iterFwdDiff h (i + 1) p).eval x =
          (iterFwdDiff h i p).eval (x + h i) - (iterFwdDiff h i p).eval x := by
        rw [iterFwdDiff, polyFwdDiff, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [hstep, ih (x + h i), ih x]
      have hspec := diffPos_diffNeg_spec i
      have hlt_s : diffBound i < 2 ^ (2 * i + 1) := diffBound_lt i
      have hinj : Function.Injective (fun u : ℕ => u + 2 ^ (2 * i + 1)) :=
        add_left_injective (2 ^ (2 * i + 1))
      have hdisj_pos : Disjoint ((diffPos i).image (· + 2 ^ (2 * i + 1))) (diffNeg i) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨u, _, rfl⟩
        have := (hspec.2.2 (u + 2 ^ (2 * i + 1)) hy2).2
        omega
      have hdisj_neg : Disjoint ((diffNeg i).image (· + 2 ^ (2 * i + 1))) (diffPos i) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨v, _, rfl⟩
        have := (hspec.2.1 (v + 2 ^ (2 * i + 1)) hy2).2
        omega
      have hsum_pos : ∑ u ∈ diffPos (i + 1), p.eval (x + (u : ℤ)) =
          (∑ u ∈ diffPos i, p.eval (x + h i + (u : ℤ))) +
          ∑ v ∈ diffNeg i, p.eval (x + (v : ℤ)) := by
        change ∑ u ∈ (diffPos i).image (· + 2 ^ (2 * i + 1)) ∪ diffNeg i, p.eval (x + (u : ℤ)) = _
        rw [Finset.sum_union hdisj_pos, Finset.sum_image (fun a _ b _ hab => hinj hab)]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        push_cast [h]
        ring
      have hsum_neg : ∑ v ∈ diffNeg (i + 1), p.eval (x + (v : ℤ)) =
          (∑ v ∈ diffNeg i, p.eval (x + h i + (v : ℤ))) +
          ∑ u ∈ diffPos i, p.eval (x + (u : ℤ)) := by
        change ∑ v ∈ (diffNeg i).image (· + 2 ^ (2 * i + 1)) ∪ diffPos i, p.eval (x + (v : ℤ)) = _
        rw [Finset.sum_union hdisj_neg, Finset.sum_image (fun a _ b _ hab => hinj hab)]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        push_cast [h]
        ring
      rw [hsum_pos, hsum_neg]
      ring
  have hsum_odd : ∑ j ∈ Finset.range k, (2 * j + 1) = k ^ 2 := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hprod_pow : ∏ j ∈ Finset.range k, h j = (2 : ℤ) ^ (k ^ 2) := by
    have hpow_sum : ∀ n, ∏ j ∈ Finset.range n, (2 : ℤ) ^ (2 * j + 1) =
        (2 : ℤ) ^ ∑ j ∈ Finset.range n, (2 * j + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, ihn, ← pow_add]
    rw [← hsum_odd]
    exact hpow_sum k
  have heq_int := (iterFwdDiff_X_pow_eval k h (m : ℤ)).symm.trans (hdiff_eval k (Polynomial.X ^ k) (m : ℤ))
  rw [hprod_pow] at heq_int
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at heq_int
  have hcast : ((paramA k : ℕ) : ℤ) =
      ((∑ u ∈ diffPos k, (m + u) ^ k : ℕ) : ℤ) - ((∑ v ∈ diffNeg k, (m + v) ^ k : ℕ) : ℤ) := by
    simpa [paramA] using heq_int
  omega

/-- Arbitrarily long arithmetic progression with step `paramA k` inside
`subsetSums (powSet k (idxT k))`. -/
lemma exists_ap_subsetSums_idxT {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    ∃ c : ℕ, ∀ j ≤ t, c + j * paramA k ∈ subsetSums (powSet k (idxT k)) := by
  have hk_ne : k ≠ 0 := by omega
  have hpow_inj : Function.Injective (fun x : ℕ => x ^ k) :=
    (Nat.pow_left_strictMono hk_ne).injective
  obtain ⟨_, _, _, hR_even, _⟩ := paramA_bounds hk
  obtain ⟨_, hpos_spec, hneg_spec⟩ := diffPos_diffNeg_spec k
  have hB_even : Even (diffBound k + 2) := (diffBound_even k).add ⟨1, by ring⟩
  set B : ℕ := diffBound k + 2
  have hlt_B : diffBound k < B := by omega
  let base : ℕ → ℕ := fun l => paramR k + l * B
  have hbase_inj : ∀ {l₁ l₂ u₁ u₂}, u₁ ≤ diffBound k → u₂ ≤ diffBound k →
      base l₁ + u₁ = base l₂ + u₂ → l₁ = l₂ ∧ u₁ = u₂ := by
    intro l₁ l₂ u₁ u₂ hu₁ hu₂ heq
    have hl : l₁ = l₂ := by
      rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
      · have h1 : l₁ + 1 ≤ l₂ := hlt
        have h2 : (l₁ + 1) * B ≤ l₂ * B := Nat.mul_le_mul_right B h1
        have h3 : l₁ * B + B ≤ l₂ * B := by simpa [Nat.add_mul] using h2
        dsimp [base] at heq
        omega
      · rfl
      · have h1 : l₂ + 1 ≤ l₁ := hgt
        have h2 : (l₂ + 1) * B ≤ l₁ * B := Nat.mul_le_mul_right B h1
        have h3 : l₂ * B + B ≤ l₁ * B := by simpa [Nat.add_mul] using h2
        dsimp [base] at heq
        omega
    subst hl
    exact ⟨rfl, by omega⟩
  have hmem_idxT : ∀ l u, (Even u ∧ u ≤ diffBound k) → base l + u ∈ idxT k := by
    intro l u ⟨hu_even, _⟩
    refine ⟨?_, ?_⟩
    · dsimp [base]; omega
    · exact (hR_even.add (hB_even.mul_left l)).add hu_even
  refine ⟨∑ l ∈ Finset.range t, ∑ v ∈ diffNeg k, (base l + v) ^ k, fun j hj => ?_⟩
  let fpos : ℕ → Finset ℕ := fun l => (diffPos k).image (fun u => base l + u)
  let fneg : ℕ → Finset ℕ := fun l => (diffNeg k).image (fun v => base l + v)
  let Apos : Finset ℕ := (Finset.range j).biUnion fpos
  let Aneg : Finset ℕ := (Finset.Ico j t).biUnion fneg
  have hdisj_pos : ((Finset.range j : Set ℕ)).PairwiseDisjoint fpos := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, heq⟩
    have := (hbase_inj (hpos_spec u₁ hu₁).2 (hpos_spec u₂ hu₂).2 heq.symm).1
    exact hne this
  have hdisj_neg : ((Finset.Ico j t : Set ℕ)).PairwiseDisjoint fneg := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨v₂, hv₂, heq⟩
    have := (hbase_inj (hneg_spec v₁ hv₁).2 (hneg_spec v₂ hv₂).2 heq.symm).1
    exact hne this
  have hdisj_pn : Disjoint Apos Aneg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Apos, Aneg, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico,
      fpos, fneg, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨l₁, hl₁, u, hu, rfl⟩
    rcases hx2 with ⟨l₂, hl₂, v, hv, heq⟩
    have hl := (hbase_inj (hneg_spec v hv).2 (hpos_spec u hu).2 heq).1
    omega
  refine ⟨(Apos ∪ Aneg).image (fun x => x ^ k), ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_union] at hy
    rcases hy with ⟨x, hx1 | hx2, rfl⟩
    · simp only [Apos, Finset.mem_biUnion, fpos, Finset.mem_image] at hx1
      rcases hx1 with ⟨l, _, u, hu, rfl⟩
      exact ⟨base l + u, hmem_idxT l u (hpos_spec u hu), rfl⟩
    · simp only [Aneg, Finset.mem_biUnion, fneg, Finset.mem_image] at hx2
      rcases hx2 with ⟨l, _, v, hv, rfl⟩
      exact ⟨base l + v, hmem_idxT l v (hneg_spec v hv), rfl⟩
  · rw [Finset.sum_image (fun x₁ _ x₂ _ heq => hpow_inj heq),
      Finset.sum_union hdisj_pn]
    have hsum_pos : ∑ x ∈ Apos, x ^ k =
        ∑ l ∈ Finset.range j, ∑ u ∈ diffPos k, (base l + u) ^ k := by
      dsimp [Apos]
      rw [Finset.sum_biUnion hdisj_pos]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [fpos]
      exact Finset.sum_image (fun u₁ _ u₂ _ heq => by omega)
    have hsum_neg : ∑ x ∈ Aneg, x ^ k =
        ∑ l ∈ Finset.Ico j t, ∑ v ∈ diffNeg k, (base l + v) ^ k := by
      dsimp [Aneg]
      rw [Finset.sum_biUnion hdisj_neg]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [fneg]
      exact Finset.sum_image (fun v₁ _ v₂ _ heq => by omega)
    rw [hsum_pos, hsum_neg]
    have hshift : ∑ l ∈ Finset.range j, ∑ u ∈ diffPos k, (base l + u) ^ k =
        j * paramA k + ∑ l ∈ Finset.range j, ∑ v ∈ diffNeg k, (base l + v) ^ k := by
      have hcongr : ∑ l ∈ Finset.range j, ∑ u ∈ diffPos k, (base l + u) ^ k =
          ∑ l ∈ Finset.range j, (paramA k + ∑ v ∈ diffNeg k, (base l + v) ^ k) :=
        Finset.sum_congr rfl fun l _ => diffPos_sub_diffNeg_pow k (base l)
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hshift]
    have hcomb : ∑ l ∈ Finset.range j, ∑ v ∈ diffNeg k, (base l + v) ^ k +
        ∑ l ∈ Finset.Ico j t, ∑ v ∈ diffNeg k, (base l + v) ^ k =
        ∑ l ∈ Finset.range t, ∑ v ∈ diffNeg k, (base l + v) ^ k := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact Finset.sum_Ico_consecutive (fun l => ∑ v ∈ diffNeg k, (base l + v) ^ k)
        (Nat.zero_le j) hj
    omega

/-- Combining the complete residue system in `idxS k` with the long AP in `idxT k` produces
`paramA k` consecutive subset sums `[d, d + paramA k)` in `powSet k (idxS k ∪ idxT k)`. -/
lemma exists_interval_subsetSums_union {k : ℕ} (hk : 2 ≤ k) :
    ∃ d : ℕ, ∀ off < paramA k,
      d + off ∈ subsetSums (powSet k ((idxS k : Set ℕ) ∪ idxT k)) := by
  have hk_ne : k ≠ 0 := by omega
  have hpow_inj : Function.Injective (fun x : ℕ => x ^ k) :=
    (Nat.pow_left_strictMono hk_ne).injective
  obtain ⟨ha_pos, ha_gap, _, _, _⟩ := paramA_bounds hk
  set M : ℕ := ∑ x ∈ idxS k, x ^ k
  obtain ⟨c, hc⟩ := exists_ap_subsetSums_idxT hk (M + 1)
  have hdisj : Disjoint (powSet k (idxS k : Set ℕ)) (powSet k (idxT k)) := by
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx_eq : x₁ = x₂ := hpow_inj heq.symm
    subst hx_eq
    simp only [Finset.mem_coe, idxS, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hx₁
    rcases hx₁ with ⟨⟨α, β⟩, ⟨hα, _, hβ2⟩, hxeq⟩
    have h2k_lt_A : 2 ^ k < paramA k := by nlinarith
    have hlt_R : x₁ < paramR k := by
      rw [← hxeq, paramR]
      have hα1 : α + 1 ≤ 2 ^ (k ^ 2 - k) := hα
      nlinarith
    have hge_R : paramR k ≤ x₁ := hx₂.1
    omega
  refine ⟨c + (M + 1) * paramA k, fun off hoff => ?_⟩
  obtain ⟨s, hs_mem, hs_mod, hs_le⟩ := exists_subsetSum_modEq_paramA hk hoff
  have hs_mod_eq : s % paramA k = off := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hoff] using hs_mod
  have hdiv_add : s = (s / paramA k) * paramA k + off := by
    have h := (Nat.div_add_mod s (paramA k)).symm
    rw [hs_mod_eq, mul_comm] at h
    exact h
  have hq_le : s / paramA k ≤ M + 1 := by
    have hq_le_s : s / paramA k ≤ s := Nat.div_le_self s (paramA k)
    omega
  set j : ℕ := M + 1 - s / paramA k
  have hj_le : j ≤ M + 1 := Nat.sub_le (M + 1) (s / paramA k)
  have hsum_eq : c + (M + 1) * paramA k + off = s + (c + j * paramA k) := by
    have hj_add : s / paramA k + j = M + 1 := Nat.add_sub_of_le hq_le
    calc c + (M + 1) * paramA k + off
        = c + (s / paramA k + j) * paramA k + off := by rw [hj_add]
      _ = ((s / paramA k) * paramA k + off) + (c + j * paramA k) := by ring
      _ = s + (c + j * paramA k) := by rw [← hdiv_add]
  rw [hsum_eq, powSet, Set.image_union]
  exact add_mem_subsetSums_union hdisj hs_mem (hc j hj_le)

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
