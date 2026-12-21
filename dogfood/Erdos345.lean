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
  sorry

/-- Graham's gluing criterion: if `subsetSums U` covers an interval `[d, d + K)` (`0 < K`) and
`W` (disjoint from `U`) contains the range of an injective positive sequence `w` with `w 0 ≤ K`
and `w (m + 1) ≤ 2 * w m`, then `U ∪ W` is additively complete. -/
lemma isAddComplete_of_interval_and_doubling_seq {U W : Set ℕ} (hUW : Disjoint U W)
    {d K : ℕ} (hK : 0 < K) (hU : ∀ r < K, d + r ∈ subsetSums U)
    {w : ℕ → ℕ} (hw_inj : Function.Injective w) (hw_mem : ∀ m, w m ∈ W)
    (hw_pos : ∀ m, 0 < w m) (hw0 : w 0 ≤ K) (hstep : ∀ m, w (m + 1) ≤ 2 * w m) :
    IsAddComplete (U ∪ W) := by
  sorry

/-- Binomial doubling bound: if `2 * k * d ≤ x`, then `(x + d) ^ k ≤ 2 * x ^ k`. -/
lemma add_pow_le_two_mul_pow {k x d : ℕ} (h : 2 * k * d ≤ x) :
    (x + d) ^ k ≤ 2 * x ^ k := by
  sorry

/-- Basic inequalities and parity properties for `paramA k` and `paramR k` when `k ≥ 2`. -/
lemma paramA_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 < paramA k ∧
    2 * k * (2 ^ k + 1) ≤ paramA k ∧
    (2 ^ k + 1) ^ k ≤ paramA k ∧
    Even (paramR k) ∧
    4 * k ≤ paramR k - 1 := by
  sorry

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
  sorry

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
