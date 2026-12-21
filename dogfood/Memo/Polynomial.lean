/-
Memo entries on polynomials and multivariate polynomial avoidance (Aquifer dogfooding, 2026-12).
-/
import Mathlib.Algebra.MvPolynomial.Funext

/-! Memo entries on univariate and multivariate polynomials over integral domains. -/

namespace AquiferMemo

/-- A finite family `fs` of multivariate polynomials over an infinite integral domain `K`, each
non-vanishing at some point, admits a single evaluation point `w : σ → K` where every polynomial in
`fs` is non-zero. Use in generic projection or algebraic avoidance arguments via
`MvPolynomial.funext`. -/
theorem exists_eval_ne_zero_of_finset {K σ : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (fs : Finset (MvPolynomial σ K))
    (h : ∀ f ∈ fs, ∃ w : σ → K, MvPolynomial.eval w f ≠ 0) :
    ∃ w : σ → K, ∀ f ∈ fs, MvPolynomial.eval w f ≠ 0 := by
  let P : MvPolynomial σ K := ∏ f ∈ fs, f
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro f hf hf0
    obtain ⟨w, hw⟩ := h f hf
    rw [hf0, map_zero] at hw
    exact hw rfl
  have hex : ∃ w : σ → K, MvPolynomial.eval w P ≠ 0 :=
    Classical.not_forall.mp fun hall => hP_ne <| MvPolynomial.funext fun w => by
      rw [hall w, map_zero]
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, fun f hf => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  exact hw f hf

/-- Single forward difference `(D_h p)(X) = p(X + h) - p(X)` on univariate polynomials `Polynomial R`.
Use with `iterFwdDiff` and `polyFwdDiff_coeff_step` to compute finite differences of polynomials
with varying step sizes. -/
noncomputable def polyFwdDiff {R : Type*} [CommRing R] (h : R) (p : Polynomial R) : Polynomial R :=
  p.comp (Polynomial.X + Polynomial.C h) - p

/-- `m`-fold iterated forward difference on `Polynomial R` with step sequence `h : ℕ → R`,
satisfying `iterFwdDiff h (m + 1) p = polyFwdDiff (h m) (iterFwdDiff h m p)`.
Use with `iterFwdDiff_X_pow_eval` to evaluate iterated forward differences of `X ^ k`. -/
noncomputable def iterFwdDiff {R : Type*} [CommRing R] (h : ℕ → R) : ℕ → Polynomial R → Polynomial R
  | 0, p => p
  | m + 1, p => polyFwdDiff (h m) (iterFwdDiff h m p)

/-- Degree-and-leading-coefficient step for polynomial forward differences: if `p : Polynomial R`
has all coefficients above `d` equal to `0`, then `polyFwdDiff h p` has all coefficients above
`d - 1` equal to `0`, and for `0 < d`, `(polyFwdDiff h p).coeff (d - 1) = (d : R) * h * p.coeff d`.
Use inductively to compute iterated forward differences of bounded-degree polynomials. -/
theorem polyFwdDiff_coeff_step {R : Type*} [CommRing R] (h : R) (p : Polynomial R) (d : ℕ)
    (hdeg : ∀ j > d, p.coeff j = 0) :
    (∀ j > d - 1, (polyFwdDiff h p).coeff j = 0) ∧
    (0 < d → (polyFwdDiff h p).coeff (d - 1) = (d : R) * h * p.coeff d) := by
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

/-- Evaluation of the `k`-fold iterated forward difference of `X ^ k` over any `CommRing R` with
arbitrary step sequence `h : ℕ → R`: `(iterFwdDiff h k (Polynomial.X ^ k)).eval m = k! * ∏ i < k, h i`.
Use to construct explicit polynomial/power linear combinations representing constants (e.g.
arithmetic progressions of `k`-th powers). -/
theorem iterFwdDiff_X_pow_eval {R : Type*} [CommRing R] (k : ℕ) (h : ℕ → R) (m : R) :
    (iterFwdDiff h k (Polynomial.X ^ k)).eval m =
      (k.factorial : R) * ∏ i ∈ Finset.range k, h i := by
  have hinv : ∀ r ≤ k,
      (∀ j > k - r, (iterFwdDiff h r (Polynomial.X ^ k)).coeff j = 0) ∧
      (iterFwdDiff h r (Polynomial.X ^ k)).coeff (k - r) =
        (∏ i ∈ Finset.range r, ((k - i : ℕ) : R)) * ∏ i ∈ Finset.range r, h i := by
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
          (∏ i ∈ Finset.range (r + 1), ((k - i : ℕ) : R)) * ∏ i ∈ Finset.range (r + 1), h i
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
  have hprod_cast : (∏ i ∈ Finset.range k, ((k - i : ℕ) : R)) = (k.factorial : R) := by
    rw [← Nat.cast_prod, hprod_fact]
  calc q.eval m = (Polynomial.C (q.coeff 0)).eval m := by rw [← hq_C]
    _ = q.coeff 0 := Polynomial.eval_C
    _ = (∏ i ∈ Finset.range k, ((k - i : ℕ) : R)) * ∏ i ∈ Finset.range k, h i := hq_const
    _ = (k.factorial : R) * ∏ i ∈ Finset.range k, h i := by rw [hprod_cast]

end AquiferMemo
