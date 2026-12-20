/-
Memo entries on squarefree numbers, canonical square-squarefree decomposition, and weighted
squarefree sums (Aquifer dogfooding, 2026-12).
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import AquiferMemo.AnalyticNT

/-! Squarefree decompositions and weighted sums: canonical `n = sqRootPart n ^ 2 * sqfreePart n`,
triple-squarefree factorization of `IsSquare (a * b * c)`, tail count for `sqRootPart n > K`, and
the Chebyshev–Euler upper bound on `∑_{u ≤ M, sqfree} α ^ ω(u)`. -/

namespace AquiferMemo

open scoped BigOperators

/-- Canonical squarefree part of `n`: the product of primes dividing `n` to an odd power.
Satisfies `sqRootPart n ^ 2 * sqfreePart n = n` for `n ≠ 0`. -/
noncomputable def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with Odd (n.factorization p), p

/-- Canonical square-root part of `n`: the product of `p ^ (v_p(n) / 2)` over `p ∣ n`.
Satisfies `sqRootPart n ^ 2 * sqfreePart n = n` for `n ≠ 0`. -/
noncomputable def sqRootPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- The product of a finite set of prime numbers is squarefree.
Use when constructing squarefree integers directly from a `Finset ℕ` of primes. -/
theorem squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  have hne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  refine Nat.squarefree_of_factorization_le_one hne fun q => ?_
  rw [Nat.factorization_prod_apply fun p hp => (hs p hp).ne_zero]
  have hcongr : ∑ p ∈ s, p.factorization q = ∑ p ∈ s, (if p = q then 1 else 0) :=
    Finset.sum_congr rfl fun p hp => by
      rw [(hs p hp).factorization, Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs <;> omega

/-- Canonical square-squarefree decomposition for `n ≠ 0`:
`sqRootPart n ^ 2 * sqfreePart n = n`, with `Squarefree (sqfreePart n)`,
`(sqfreePart n).primeFactors ⊆ n.primeFactors`, and positivity of both parts. -/
theorem sqRootPart_sq_mul_sqfreePart {n : ℕ} (hn : n ≠ 0) :
    sqRootPart n ^ 2 * sqfreePart n = n ∧
      Squarefree (sqfreePart n) ∧
      (sqfreePart n).primeFactors ⊆ n.primeFactors ∧
      1 ≤ sqRootPart n ∧
      1 ≤ sqfreePart n := by
  have h_prime : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hsr_ne : sqRootPart n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (h_prime p hp).ne_zero
  have hsf_ne : sqfreePart n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (h_prime p (Finset.mem_filter.mp hp).1).ne_zero
  have hsf_sq : Squarefree (sqfreePart n) :=
    squarefree_prod_primes fun p hp => h_prime p (Finset.mem_filter.mp hp).1
  have hsf_pf : (sqfreePart n).primeFactors ⊆ n.primeFactors := by
    rw [sqfreePart, Nat.primeFactors_prod fun p hp => h_prime p (Finset.mem_filter.mp hp).1]
    exact Finset.filter_subset _ _
  have h_eq : sqRootPart n ^ 2 * sqfreePart n = n := by
    refine Nat.factorization_inj (mul_ne_zero (pow_ne_zero 2 hsr_ne) hsf_ne) hn ?_
    ext q
    rw [Nat.factorization_mul (pow_ne_zero 2 hsr_ne) hsf_ne, Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (sqRootPart n).factorization q = n.factorization q / 2 := by
      rw [sqRootPart, Nat.factorization_prod_apply fun p hp => pow_ne_zero _ (h_prime p hp).ne_zero]
      have hcongr : ∑ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)).factorization q =
          ∑ p ∈ n.primeFactors, (if p = q then n.factorization p / 2 else 0) :=
        Finset.sum_congr rfl fun p hp => by
          rw [(h_prime p hp).factorization_pow, Finsupp.single_apply]
      rw [hcongr, Finset.sum_ite_eq']
      split_ifs with hq
      · rfl
      · have hzero : n.factorization q = 0 := by
          by_contra hne
          exact hq (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
        simp [hzero]
    have h2 : (sqfreePart n).factorization q = n.factorization q % 2 := by
      rw [sqfreePart,
        Nat.factorization_prod_apply fun p hp => (h_prime p (Finset.mem_filter.mp hp).1).ne_zero]
      have hcongr : ∑ p ∈ n.primeFactors with Odd (n.factorization p), p.factorization q =
          ∑ p ∈ n.primeFactors with Odd (n.factorization p), (if p = q then 1 else 0) :=
        Finset.sum_congr rfl fun p hp => by
          rw [(h_prime p (Finset.mem_filter.mp hp).1).factorization, Finsupp.single_apply]
      rw [hcongr, Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      split_ifs with hq
      · exact (Nat.odd_iff.mp hq.2).symm
      · by_cases hmem : q ∈ n.primeFactors
        · have hev : ¬ Odd (n.factorization q) := fun hodd => hq ⟨hmem, hodd⟩
          rw [Nat.not_odd_iff_even] at hev
          exact (Nat.even_iff.mp hev).symm
        · have hzero : n.factorization q = 0 := by
            by_contra hne
            exact hmem (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
          simp [hzero]
    rw [h1, h2]
    exact Nat.div_add_mod (n.factorization q) 2
  exact ⟨h_eq, hsf_sq, hsf_pf, Nat.one_le_iff_ne_zero.mpr hsr_ne, Nat.one_le_iff_ne_zero.mpr hsf_ne⟩

/-- If `a * b * c` is a square for nonzero naturals `a, b, c`, then their squarefree parts
decompose as `sqfreePart a = u * w`, `sqfreePart b = u * v`, `sqfreePart c = v * w` for
squarefree `u, v, w` with `u.Coprime w`. Use in multiplicative triple-square problems. -/
theorem exists_coprime_triple_of_isSquare_mul {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsq : IsSquare (a * b * c)) :
    ∃ u v w : ℕ, Squarefree u ∧ Squarefree v ∧ Squarefree w ∧ u.Coprime w ∧
      sqfreePart a = u * w ∧ sqfreePart b = u * v ∧ sqfreePart c = v * w := by
  obtain ⟨ha_eq, hsf_a, _, _, _⟩ := sqRootPart_sq_mul_sqfreePart ha
  obtain ⟨hb_eq, hsf_b, _, _, _⟩ := sqRootPart_sq_mul_sqfreePart hb
  obtain ⟨hc_eq, hsf_c, _, _, _⟩ := sqRootPart_sq_mul_sqfreePart hc
  have hsa_ne : sqfreePart a ≠ 0 := by
    intro h; rw [h, mul_zero] at ha_eq; exact ha ha_eq.symm
  have hsb_ne : sqfreePart b ≠ 0 := by
    intro h; rw [h, mul_zero] at hb_eq; exact hb hb_eq.symm
  have hsc_ne : sqfreePart c ≠ 0 := by
    intro h; rw [h, mul_zero] at hc_eq; exact hc hc_eq.symm
  have hprod_eq : a * b * c =
      (sqRootPart a * sqRootPart b * sqRootPart c) ^ 2 *
        (sqfreePart a * sqfreePart b * sqfreePart c) := by
    conv_lhs => rw [← ha_eq, ← hb_eq, ← hc_eq]
    ring
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hsq_part_ne : (sqRootPart a * sqRootPart b * sqRootPart c) ^ 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod_eq; exact habc_ne hprod_eq
  have hsf_prod_ne : sqfreePart a * sqfreePart b * sqfreePart c ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsa_ne hsb_ne) hsc_ne
  have h_even_sum : ∀ p, Nat.Prime p →
      Even ((sqfreePart a).factorization p + (sqfreePart b).factorization p +
        (sqfreePart c).factorization p) := by
    intro p hp
    have hev := (Nat.isSquare_iff_even_factorization.mp hsq) p hp
    rw [hprod_eq, Nat.factorization_mul hsq_part_ne hsf_prod_ne,
      Nat.factorization_pow, Nat.factorization_mul (mul_ne_zero hsa_ne hsb_ne) hsc_ne,
      Nat.factorization_mul hsa_ne hsb_ne] at hev
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
    obtain ⟨k, hk⟩ := hev
    rw [Nat.even_iff]
    omega
  have h_fac_eq : ∀ {m : ℕ}, Squarefree m → ∀ p,
      m.factorization p = if p ∈ m.primeFactors then 1 else 0 := by
    intro m hm p
    have hle := hm.natFactorization_le_one p
    split_ifs with hp
    · have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp)
      omega
    · by_contra hne
      exact hp (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
  set Pa := (sqfreePart a).primeFactors
  set Pb := (sqfreePart b).primeFactors
  set Pc := (sqfreePart c).primeFactors
  have hPc_eq : Pc = (Pb \ Pa) ∪ (Pa \ Pb) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hpc
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpc
      have hev := h_even_sum p hp
      rw [h_fac_eq hsf_a p, h_fac_eq hsf_b p, h_fac_eq hsf_c p, Nat.even_iff] at hev
      change ((if p ∈ Pa then 1 else 0) + (if p ∈ Pb then 1 else 0) +
        (if p ∈ Pc then 1 else 0)) % 2 = 0 at hev
      by_cases hpa : p ∈ Pa <;> by_cases hpb : p ∈ Pb
      · simp [hpa, hpb, hpc] at hev
      · exact Or.inr ⟨hpa, hpb⟩
      · exact Or.inl ⟨hpb, hpa⟩
      · simp [hpa, hpb, hpc] at hev
    · intro hmem
      have hp : Nat.Prime p := by
        rcases hmem with ⟨hpb, _⟩ | ⟨hpa, _⟩
        · exact Nat.prime_of_mem_primeFactors hpb
        · exact Nat.prime_of_mem_primeFactors hpa
      have hev := h_even_sum p hp
      rw [h_fac_eq hsf_a p, h_fac_eq hsf_b p, h_fac_eq hsf_c p, Nat.even_iff] at hev
      change ((if p ∈ Pa then 1 else 0) + (if p ∈ Pb then 1 else 0) +
        (if p ∈ Pc then 1 else 0)) % 2 = 0 at hev
      by_cases hpc : p ∈ Pc
      · exact hpc
      · rcases hmem with ⟨hpb, hpa⟩ | ⟨hpa, hpb⟩ <;> simp [hpa, hpb, hpc] at hev
  have hdisj_uw : Disjoint (Pa ∩ Pb) (Pa \ Pb) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj_uv : Disjoint (Pa ∩ Pb) (Pb \ Pa) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hdisj_vw : Disjoint (Pb \ Pa) (Pa \ Pb) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  refine ⟨∏ p ∈ Pa ∩ Pb, p, ∏ p ∈ Pb \ Pa, p, ∏ p ∈ Pa \ Pb, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
  · exact squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  · exact squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  · have hu_ne : ∏ p ∈ Pa ∩ Pb, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).ne_zero
    have hw_ne : ∏ p ∈ Pa \ Pb, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero
    rw [← Nat.disjoint_primeFactors hu_ne hw_ne,
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1,
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1]
    exact hdisj_uw
  · rw [← Nat.prod_primeFactors_of_squarefree hsf_a]
    change ∏ p ∈ Pa, p = _
    rw [← Finset.prod_union hdisj_uw]
    congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · rw [← Nat.prod_primeFactors_of_squarefree hsf_b]
    change ∏ p ∈ Pb, p = _
    rw [← Finset.prod_union hdisj_uv]
    congr 1
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · rw [← Nat.prod_primeFactors_of_squarefree hsf_c]
    change ∏ p ∈ Pc, p = _
    rw [hPc_eq, Finset.prod_union hdisj_vw]

/-- Tail bound on large square-root parts: for `K ≥ 1`, at most `N / K` integers
`n ∈ [1, N]` satisfy `K < sqRootPart n`. Use to discard numbers with large square divisors. -/
theorem card_filter_sqRootPart_gt_le (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun n => K < sqRootPart n) ⊆
      (Finset.Icc (K + 1) N).biUnion (fun r => (Finset.Icc 1 N).filter (fun n => r ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_ne : n ≠ 0 := by omega
    obtain ⟨hn_eq, _, _, _, h1sf⟩ := sqRootPart_sq_mul_sqfreePart hn_ne
    have hdvd : sqRootPart n ^ 2 ∣ n := ⟨sqfreePart n, hn_eq.symm⟩
    have hsr_le_sq : sqRootPart n ≤ sqRootPart n ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    have hsq_le_n : sqRootPart n ^ 2 ≤ n := by
      calc
        sqRootPart n ^ 2 = sqRootPart n ^ 2 * 1 := (mul_one _).symm
        _ ≤ sqRootPart n ^ 2 * sqfreePart n := Nat.mul_le_mul_left _ h1sf
        _ = n := hn_eq
    have hsr_le_N : sqRootPart n ≤ N := hsr_le_sq.trans (hsq_le_n.trans hn.1.2)
    refine Finset.mem_biUnion.mpr ⟨sqRootPart n, Finset.mem_Icc.mpr ⟨hn.2, hsr_le_N⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hdvd⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ) ≤
      ∑ r ∈ Finset.Icc (K + 1) N, (N : ℝ) / (r : ℝ) ^ 2 := by
    have h1 : ((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card ≤
        ∑ r ∈ Finset.Icc (K + 1) N, ((Finset.Icc 1 N).filter (fun n => r ^ 2 ∣ n)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ)
        ≤ ∑ r ∈ Finset.Icc (K + 1) N, (((Finset.Icc 1 N).filter (fun n => r ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast h1
      _ = ∑ r ∈ Finset.Icc (K + 1) N, ((N / r ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hflt : (Finset.Icc 1 N).filter (fun n => r ^ 2 ∣ n) =
              (Finset.Ioc 0 N).filter (fun n => r ^ 2 ∣ n) := by
            rw [hIcc]
          rw [hflt, Nat.Ioc_filter_dvd_card_eq_div N (r ^ 2)]
      _ ≤ ∑ r ∈ Finset.Icc (K + 1) N, (N : ℝ) / (r : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := N) (n := r ^ 2))
  have hsum_inv_sq : ∑ r ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
    by_cases hKN : K ≤ N
    · have hIoc : Finset.Icc (K + 1) N = Finset.Ioc K N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIoc]
      have h1 : ∑ r ∈ Finset.Ioc K N, ((r : ℝ) ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ - (N : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (by omega) hKN
      have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      simpa only [one_div] using h1.trans (sub_le_self _ hN_nn)
    · have hEmpty : Finset.Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmpty, Finset.sum_empty]
      positivity
  calc
    (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ)
      ≤ ∑ r ∈ Finset.Icc (K + 1) N, (N : ℝ) / (r : ℝ) ^ 2 := hcard
    _ = (N : ℝ) * ∑ r ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_sq (Nat.cast_nonneg N)
    _ = (N : ℝ) / (K : ℝ) := by ring

/-- Elementary Chebyshev–Euler upper bound on weighted squarefree sums: for `M ≥ 4` and
`0 ≤ α ≤ 1`,
`∑ u ∈ (Icc 1 M).filter Squarefree, α ^ ω(u) ≤ (2 + 4 * α * log 2) * (M / log M) * exp(α * ∑_{p ≤ M} 1/p)`.
Use for Rankin-style bounds on squarefree numbers with restricted prime-factor counts. -/
theorem sum_squarefree_pow_omega_le {M : ℕ} {α : ℝ} (hM : 4 ≤ M) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∑ u ∈ (Finset.Icc 1 M).filter Squarefree, α ^ u.primeFactors.card ≤
      (2 + 4 * α * Real.log 2) * (M : ℝ) / Real.log (M : ℝ) *
        Real.exp (α * ∑ p ∈ M.primesLE, (p : ℝ)⁻¹) := by
  classical
  let S_M := (Finset.Icc 1 M).filter Squarefree
  let S : ℝ := ∑ p ∈ M.primesLE, (p : ℝ)⁻¹
  have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hexp_ge_one : 1 ≤ Real.exp (α * S) := Real.one_le_exp (by positivity)
  have hsplit : ∑ u ∈ S_M, α ^ u.primeFactors.card =
      (∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card) +
      (∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h_small :
      ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card ≤
        2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) := by
    have hterm : ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card ≤
        ((S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card : ℝ) := by
      calc ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card
          ≤ ∑ _u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => pow_le_one₀ hα0 hα1
        _ = ((S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card : ℝ) := by simp
    have hcard_le : ((S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card : ℝ) ≤ √(M : ℝ) := by
      have hsub : S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)) ⊆ Finset.Icc 1 ⌊√(M : ℝ)⌋₊ := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hu_le⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp huS).1 with ⟨hu1, _⟩
        exact Finset.mem_Icc.mpr ⟨hu1, Nat.le_floor hu_le⟩
      have hc : (S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card ≤ ⌊√(M : ℝ)⌋₊ := by
        calc (S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card
            ≤ (Finset.Icc 1 ⌊√(M : ℝ)⌋₊).card := Finset.card_le_card hsub
          _ = ⌊√(M : ℝ)⌋₊ := by simp
      calc ((S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card : ℝ)
          ≤ (⌊√(M : ℝ)⌋₊ : ℝ) := by exact_mod_cast hc
        _ ≤ √(M : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsqrt_le : √(M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
      have hsqrt_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hlog_sqrt : Real.log (√(M : ℝ)) ≤ √(M : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      have hlogM_eq : Real.log (M : ℝ) = 2 * Real.log (√(M : ℝ)) := by
        have hsq : √(M : ℝ) * √(M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
        calc Real.log (M : ℝ) = Real.log (√(M : ℝ) * √(M : ℝ)) := by rw [hsq]
          _ = Real.log (√(M : ℝ)) + Real.log (√(M : ℝ)) :=
              Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne'
          _ = 2 * Real.log (√(M : ℝ)) := by ring
      have hle_mul : √(M : ℝ) * Real.log (M : ℝ) ≤ 2 * (M : ℝ) := by
        calc √(M : ℝ) * Real.log (M : ℝ) = √(M : ℝ) * (2 * Real.log (√(M : ℝ))) := by rw [hlogM_eq]
          _ ≤ √(M : ℝ) * (2 * √(M : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (by linarith) hsqrt_pos.le
          _ = 2 * (√(M : ℝ) * √(M : ℝ)) := by ring
          _ = 2 * (M : ℝ) := by rw [Real.mul_self_sqrt hM_pos.le]
      exact (le_div_iff₀ hlogM_pos).mpr hle_mul
    calc ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card
        ≤ √(M : ℝ) := hterm.trans hcard_le
      _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := hsqrt_le
      _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) := by
          exact le_mul_of_one_le_right (by positivity) hexp_ge_one
  let B : ℝ := ∑ u ∈ S_M, α ^ u.primeFactors.card * Real.log (u : ℝ)
  have hB_eq : B = ∑ p ∈ M.primesLE,
      ∑ u ∈ S_M.filter (fun u => p ∈ u.primeFactors),
        α ^ u.primeFactors.card * Real.log (p : ℝ) := by
    have hu_log : ∀ u ∈ S_M,
        α ^ u.primeFactors.card * Real.log (u : ℝ) =
          ∑ p ∈ M.primesLE,
            (if p ∈ u.primeFactors then α ^ u.primeFactors.card * Real.log (p : ℝ) else 0) := by
      intro u hu
      have hu_sf : Squarefree u := (Finset.mem_filter.mp hu).2
      have huM : u ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have hu0 : u ≠ 0 := by omega
      have hsub : u.primeFactors ⊆ M.primesLE := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hu0.bot_lt hp.2.1).trans huM, hp.1⟩
      have hprod : ((u : ℕ) : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hu_sf]
        push_cast
        rfl
      have hlog : Real.log (u : ℝ) = ∑ p ∈ u.primeFactors, Real.log (p : ℝ) := by
        rw [hprod, Real.log_prod]
        intro p hp
        exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [hlog, Finset.mul_sum, ← Finset.sum_filter]
      have hflt : M.primesLE.filter (fun p => p ∈ u.primeFactors) = u.primeFactors := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hflt]
    change ∑ u ∈ S_M, α ^ u.primeFactors.card * Real.log (u : ℝ) = _
    rw [Finset.sum_congr rfl hu_log, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.sum_filter (p := fun (u : ℕ) => p ∈ u.primeFactors)
      (f := fun (u : ℕ) => α ^ u.primeFactors.card * Real.log (p : ℝ))).symm
  have hB_le : B ≤ 2 * α * Real.log 2 * (M : ℝ) * Real.exp (α * S) := by
    have h_reindex : ∀ p ∈ M.primesLE,
        (∑ u ∈ S_M.filter (fun u => p ∈ u.primeFactors),
          α ^ u.primeFactors.card * Real.log (p : ℝ)) ≤
        α * ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          α ^ v.primeFactors.card * Real.log (p : ℝ) := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
      let T := S_M.filter (fun u => p ∈ u.primeFactors)
      have hinj : Set.InjOn (fun u => u / p) (T : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hp1 : p ∣ u₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hu₁).2
        have hp2 : p ∣ u₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hu₂).2
        have hmul := congrArg (p * ·) heq
        dsimp only at hmul
        rwa [Nat.mul_div_cancel' hp1, Nat.mul_div_cancel' hp2] at hmul
      have hsub : T.image (fun u => u / p) ⊆ S_M.filter (fun v => p ∈ (M / v).primesLE) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
        rcases Finset.mem_filter.mp huS with ⟨huIcc, hu_sf⟩
        rcases Finset.mem_Icc.mp huIcc with ⟨hu1, huM⟩
        have hpu_dvd : p ∣ u := Nat.dvd_of_mem_primeFactors hpu
        have hv_pos : 1 ≤ u / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpu_dvd) hp_prime.pos
        have hv_le : u / p ≤ M := (Nat.div_le_self u p).trans huM
        have hv_sf : Squarefree (u / p) := hu_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpu_dvd)
        have hp_le_Mv : p ≤ M / (u / p) :=
          (Nat.le_div_iff_mul_le hv_pos).mpr (by rw [Nat.mul_div_cancel' hpu_dvd]; exact huM)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩, hv_sf⟩,
          Nat.mem_primesLE.mpr ⟨hp_le_Mv, hp_prime⟩⟩
      have hterm_eq : ∀ u ∈ T,
          α ^ u.primeFactors.card * Real.log (p : ℝ) =
            α * (α ^ (u / p).primeFactors.card * Real.log (p : ℝ)) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
        have hu_sf : Squarefree u := (Finset.mem_filter.mp huS).2
        have hpu_dvd : p ∣ u := Nat.dvd_of_mem_primeFactors hpu
        have huv_eq : p * (u / p) = u := Nat.mul_div_cancel' hpu_dvd
        have hv0 : u / p ≠ 0 := by
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp huS).1).1
          have := Nat.div_pos (Nat.le_of_dvd hu1 hpu_dvd) hp_prime.pos
          omega
        have hp_not_dvd : ¬ p ∣ u / p := by
          intro hdvd
          have hsq_dvd : p * p ∣ u := by
            rw [← huv_eq]
            exact mul_dvd_mul_left p hdvd
          exact hp_prime.not_isUnit (hu_sf p hsq_dvd)
        have hpf : u.primeFactors = insert p (u / p).primeFactors := by
          conv_lhs => rw [← huv_eq]
          rw [Nat.primeFactors_mul hp_prime.ne_zero hv0, hp_prime.primeFactors]
          simp
        have hp_not_mem : p ∉ (u / p).primeFactors := fun hm =>
          hp_not_dvd (Nat.dvd_of_mem_primeFactors hm)
        have hcard : u.primeFactors.card = (u / p).primeFactors.card + 1 := by
          rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
        rw [hcard, pow_succ']
        ring
      have hsum_eq : ∑ u ∈ T, α ^ u.primeFactors.card * Real.log (p : ℝ) =
          α * ∑ v ∈ T.image (fun u => u / p),
            α ^ v.primeFactors.card * Real.log (p : ℝ) := by
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, Finset.sum_image hinj]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left ?_ hα0
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => ?_
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      positivity
    have hsum1 : B ≤ α * ∑ p ∈ M.primesLE,
        ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          α ^ v.primeFactors.card * Real.log (p : ℝ) := by
      rw [hB_eq, Finset.mul_sum]
      exact Finset.sum_le_sum h_reindex
    have hsum2 : (∑ p ∈ M.primesLE, ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          α ^ v.primeFactors.card * Real.log (p : ℝ)) =
        ∑ v ∈ S_M, α ^ v.primeFactors.card *
          ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) := by
      have hrewrite : ∀ p ∈ M.primesLE,
          (∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
            α ^ v.primeFactors.card * Real.log (p : ℝ)) =
          ∑ v ∈ S_M, (if p ∈ (M / v).primesLE then
            α ^ v.primeFactors.card * Real.log (p : ℝ) else 0) :=
        fun p _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv_le : M / v ≤ M := Nat.div_le_self M v
      have hsub : (M / v).primesLE ⊆ M.primesLE := Nat.primesLE_mono hv_le
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hflt : M.primesLE.filter (fun p => p ∈ (M / v).primesLE) = (M / v).primesLE := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hflt]
    have hsum3 : α * ∑ v ∈ S_M, α ^ v.primeFactors.card *
          ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) ≤
        2 * α * Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, α ^ v.primeFactors.card / (v : ℝ) := by
      have htheta : ∀ v ∈ S_M,
          α ^ v.primeFactors.card * ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) ≤
            (2 * Real.log 2 * (M : ℝ)) * (α ^ v.primeFactors.card / (v : ℝ)) := by
        intro v hv
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
        have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
        have hth : ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) ≤ 2 * Real.log 2 * ((M : ℝ) / (v : ℝ)) := by
          rw [← Chebyshev.theta_eq_sum_primesLE_log]
          have h1 := Chebyshev.theta_le_log4_mul_x (x := ((M / v : ℕ) : ℝ)) (Nat.cast_nonneg _)
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          have hdiv : ((M / v : ℕ) : ℝ) ≤ (M : ℝ) / (v : ℝ) := Nat.cast_div_le
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          rw [hlog4] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
        calc α ^ v.primeFactors.card * ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ)
            ≤ α ^ v.primeFactors.card * (2 * Real.log 2 * ((M : ℝ) / (v : ℝ))) :=
              mul_le_mul_of_nonneg_left hth (by positivity)
          _ = (2 * Real.log 2 * (M : ℝ)) * (α ^ v.primeFactors.card / (v : ℝ)) := by
              ring
      calc α * ∑ v ∈ S_M, α ^ v.primeFactors.card *
              ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ)
          ≤ α * ∑ v ∈ S_M, (2 * Real.log 2 * (M : ℝ)) *
              (α ^ v.primeFactors.card / (v : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum htheta) hα0
        _ = 2 * α * Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, α ^ v.primeFactors.card / (v : ℝ) := by
            rw [← Finset.mul_sum]; ring
    have h_euler : ∑ v ∈ S_M, α ^ v.primeFactors.card / (v : ℝ) ≤ Real.exp (α * S) := by
      let d : ℕ := ∏ p ∈ M.primesLE, p
      have hd_ne : d ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
      have hsub_div : S_M ⊆ d.divisors.filter Squarefree := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvIcc, hv_sf⟩
        rcases Finset.mem_Icc.mp hvIcc with ⟨hv1, hvM⟩
        have hv0 : v ≠ 0 := by omega
        have hpf_sub : v.primeFactors ⊆ M.primesLE := by
          intro p hp
          rw [Nat.mem_primeFactors] at hp
          exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hv0.bot_lt hp.2.1).trans hvM, hp.1⟩
        have hdvd : v ∣ d := by
          rw [← Nat.prod_primeFactors_of_squarefree hv_sf]
          exact Finset.prod_dvd_prod_of_subset _ _ id hpf_sub
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd_ne⟩, hv_sf⟩
      have hd_pf : d.primeFactors = M.primesLE :=
        Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primesLE hp
      calc ∑ v ∈ S_M, α ^ v.primeFactors.card / (v : ℝ)
          ≤ ∑ v ∈ d.divisors.filter Squarefree, α ^ v.primeFactors.card / (v : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun v _ _ => by positivity
        _ = ∏ p ∈ d.primeFactors, (1 + α / (p : ℝ)) :=
            (AnalyticNT.prod_primeFactors_one_add_div_eq_sum_filter_squarefree α hd_ne).symm
        _ = ∏ p ∈ M.primesLE, (1 + α * (p : ℝ)⁻¹) := by
            rw [hd_pf]
            refine Finset.prod_congr rfl fun p _ => by ring
        _ ≤ Real.exp (∑ p ∈ M.primesLE, α * (p : ℝ)⁻¹) :=
            Real.prod_one_add_le_exp_sum M.primesLE (f := fun p => α * (p : ℝ)⁻¹)
              fun p => by positivity
        _ = Real.exp (α * S) := by
            rw [← Finset.mul_sum]
    calc B
        ≤ α * ∑ p ∈ M.primesLE,
            ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
              α ^ v.primeFactors.card * Real.log (p : ℝ) := hsum1
      _ = α * ∑ v ∈ S_M, α ^ v.primeFactors.card *
            ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) := by rw [hsum2]
      _ ≤ 2 * α * Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, α ^ v.primeFactors.card / (v : ℝ) := hsum3
      _ ≤ 2 * α * Real.log 2 * (M : ℝ) * Real.exp (α * S) :=
          mul_le_mul_of_nonneg_left h_euler (by positivity)
  have h_large :
      ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card ≤
        4 * α * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) := by
    have hterm : ∀ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
        α ^ u.primeFactors.card ≤
          (2 / Real.log (M : ℝ)) * (α ^ u.primeFactors.card * Real.log (u : ℝ)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hu_gt⟩
      have hgt : √(M : ℝ) < (u : ℝ) := lt_of_not_ge hu_gt
      have hsqrt_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hlog_le : Real.log (M : ℝ) / 2 ≤ Real.log (u : ℝ) := by
        have hlogM_eq : Real.log (M : ℝ) = 2 * Real.log (√(M : ℝ)) := by
          have hsq : √(M : ℝ) * √(M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
          calc Real.log (M : ℝ) = Real.log (√(M : ℝ) * √(M : ℝ)) := by rw [hsq]
            _ = Real.log (√(M : ℝ)) + Real.log (√(M : ℝ)) :=
                Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne'
            _ = 2 * Real.log (√(M : ℝ)) := by ring
        have hlog_mono : Real.log (√(M : ℝ)) ≤ Real.log (u : ℝ) :=
          Real.log_le_log hsqrt_pos hgt.le
        linarith
      have hmul_one : 1 ≤ (2 / Real.log (M : ℝ)) * Real.log (u : ℝ) := by
        calc (1 : ℝ) = (2 / Real.log (M : ℝ)) * (Real.log (M : ℝ) / 2) := by
              field_simp [hlogM_pos.ne']
          _ ≤ (2 / Real.log (M : ℝ)) * Real.log (u : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      calc α ^ u.primeFactors.card
          = α ^ u.primeFactors.card * 1 := (mul_one _).symm
        _ ≤ α ^ u.primeFactors.card * ((2 / Real.log (M : ℝ)) * Real.log (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_one (by positivity)
        _ = (2 / Real.log (M : ℝ)) * (α ^ u.primeFactors.card * Real.log (u : ℝ)) := by
            ring
    have hsub_sum :
        ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
            α ^ u.primeFactors.card * Real.log (u : ℝ) ≤ B := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro u hu _
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have hlog_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu1)
      positivity
    calc ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card
        ≤ ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
            (2 / Real.log (M : ℝ)) * (α ^ u.primeFactors.card * Real.log (u : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 / Real.log (M : ℝ)) *
            ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
              α ^ u.primeFactors.card * Real.log (u : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / Real.log (M : ℝ)) * B :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ (2 / Real.log (M : ℝ)) * (2 * α * Real.log 2 * (M : ℝ) * Real.exp (α * S)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 4 * α * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) := by
          ring
  calc ∑ u ∈ S_M, α ^ u.primeFactors.card
      = (∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card) +
        (∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), α ^ u.primeFactors.card) := hsplit
    _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) +
        4 * α * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) :=
        add_le_add h_small h_large
    _ = (2 + 4 * α * Real.log 2) * (M : ℝ) / Real.log (M : ℝ) * Real.exp (α * S) := by
        ring

/-- For nonzero naturals `a, b`, their product `a * b` is a square iff they have the same
canonical squarefree part `sqfreePart a = sqfreePart b`. Use to reduce square-product avoidance
or equivalence problems to injectivity/equality of `sqfreePart`. -/
theorem isSquare_mul_iff_sqfreePart_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ sqfreePart a = sqfreePart b := by
  obtain ⟨ha_eq, ha_sq, _, ha_rpos, _⟩ := sqRootPart_sq_mul_sqfreePart ha
  obtain ⟨hb_eq, hb_sq, _, hb_rpos, _⟩ := sqRootPart_sq_mul_sqfreePart hb
  constructor
  · rintro ⟨r, hr⟩
    have hmul : (sqRootPart a * sqRootPart b) ^ 2 * (sqfreePart a * sqfreePart b) = r ^ 2 := by
      calc (sqRootPart a * sqRootPart b) ^ 2 * (sqfreePart a * sqfreePart b)
          = (sqRootPart a ^ 2 * sqfreePart a) * (sqRootPart b ^ 2 * sqfreePart b) := by ring
        _ = a * b := by rw [ha_eq, hb_eq]
        _ = r ^ 2 := by rw [hr, sq]
    have hdvd : sqRootPart a * sqRootPart b ∣ r := by
      rw [← Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)]
      exact ⟨sqfreePart a * sqfreePart b, hmul.symm⟩
    rcases hdvd with ⟨s, rfl⟩
    have hk0 : 0 < (sqRootPart a * sqRootPart b) ^ 2 := by
      have : 1 ≤ sqRootPart a * sqRootPart b := one_le_mul ha_rpos hb_rpos
      positivity
    have hxy : sqfreePart a * sqfreePart b = s * s := by
      apply Nat.mul_left_cancel hk0
      calc (sqRootPart a * sqRootPart b) ^ 2 * (sqfreePart a * sqfreePart b)
          = (sqRootPart a * sqRootPart b * s) ^ 2 := hmul
        _ = (sqRootPart a * sqRootPart b) ^ 2 * (s * s) := by ring
    exact associated_iff_eq.mp (ha_sq.associated_of_isSquare_mul hb_sq ⟨s, hxy⟩)
  · intro h
    refine ⟨sqRootPart a * sqRootPart b * sqfreePart a, ?_⟩
    calc a * b = (sqRootPart a ^ 2 * sqfreePart a) * (sqRootPart b ^ 2 * sqfreePart b) := by
          rw [ha_eq, hb_eq]
      _ = (sqRootPart a * sqRootPart b * sqfreePart a) *
            (sqRootPart a * sqRootPart b * sqfreePart a) := by
          rw [h]; ring

/-- Exact Möbius inversion formula for the count of squarefree integers in `{1, …, N}`:
`((Finset.Icc 1 N).filter Squarefree).card = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), μ(d) * ⌊N / d^2⌋`.
Use when estimating or computing the number of squarefree integers up to `N`. -/
theorem card_squarefree_Icc_eq_sum_moebius (N : ℕ) :
    (((Finset.Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        ArithmeticFunction.moebius d * ((N / d ^ 2 : ℕ) : ℤ) := by
  classical
  have hdvd_iff : ∀ {n d : ℕ}, n ≠ 0 → (d ^ 2 ∣ n ↔ d ∣ sqRootPart n) := by
    intro n d hn0
    obtain ⟨hn_eq, hsq, _, hrpos, hspos⟩ := sqRootPart_sq_mul_sqfreePart hn0
    have hr0 : sqRootPart n ≠ 0 := by omega
    have hs0 : sqfreePart n ≠ 0 := by omega
    constructor
    · intro hd2
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd2; exact hn0 hd2
      rw [← Nat.factorization_prime_le_iff_dvd hd0 hr0]
      intro p hp
      have hle := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hd0) hn0).mpr hd2 p hp
      rw [← hn_eq, Nat.factorization_mul (pow_ne_zero 2 hr0) hs0,
        Nat.factorization_pow, Nat.factorization_pow] at hle
      have hsp : (sqfreePart n).factorization p ≤ 1 := hsq.natFactorization_le_one p
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hle
      omega
    · rintro ⟨k, hk⟩
      refine ⟨k ^ 2 * sqfreePart n, ?_⟩
      calc n = sqRootPart n ^ 2 * sqfreePart n := hn_eq.symm
        _ = (d * k) ^ 2 * sqfreePart n := by rw [hk]
        _ = d ^ 2 * (k ^ 2 * sqfreePart n) := by ring
  have h_ind : ∀ n ∈ Finset.Icc 1 N,
      (if Squarefree n then (1 : ℤ) else 0) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    obtain ⟨hn_eq, hsq, _, hrpos, _⟩ := sqRootPart_sq_mul_sqfreePart hn0
    have hr0 : sqRootPart n ≠ 0 := by omega
    have h_sq_iff : Squarefree n ↔ sqRootPart n = 1 := by
      constructor
      · intro hn_sq
        have hunit : IsUnit (sqRootPart n) :=
          hn_sq (sqRootPart n) ⟨sqfreePart n, by rw [← sq, hn_eq]⟩
        exact Nat.isUnit_iff.mp hunit
      · intro hr1
        rw [← hn_eq, hr1, one_pow, one_mul]
        exact hsq
    have h_mob : (∑ d ∈ (sqRootPart n).divisors, ArithmeticFunction.moebius d) =
        if sqRootPart n = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    have h_set : (Finset.Icc 1 (Nat.sqrt N)).filter (fun d => d ^ 2 ∣ n) =
        (sqRootPart n).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd2⟩
        exact ⟨(hdvd_iff hn0).mp hd2, hr0⟩
      · rintro ⟨hd_dvd, _⟩
        have hd2 : d ^ 2 ∣ n := (hdvd_iff hn0).mpr hd_dvd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hrpos
        have hd_le : d ≤ Nat.sqrt N :=
          Nat.le_sqrt.mpr (by simpa [sq] using (Nat.le_of_dvd hn1 hd2).trans hnN)
        exact ⟨⟨hd1, hd_le⟩, hd2⟩
    simp only [h_sq_iff, ← h_mob, ← h_set, Finset.sum_filter]
  calc (((Finset.Icc 1 N).filter Squarefree).card : ℤ)
      = ∑ n ∈ Finset.Icc 1 N, if Squarefree n then (1 : ℤ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 :=
          Finset.sum_congr rfl h_ind
    _ = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), ∑ n ∈ Finset.Icc 1 N,
          if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          ArithmeticFunction.moebius d * ((N / d ^ 2 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd2_pos : 0 < d ^ 2 := by positivity
          have hcard : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card = N / d ^ 2 := by
            trans (Finset.Icc 1 (N / d ^ 2)).card
            · refine Finset.card_bij (fun n _ => n / d ^ 2) ?_ ?_ ?_
              · intro n hn
                simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
                rcases hn with ⟨⟨hn1, hnN⟩, hdvd⟩
                have hk_pos : 0 < n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd2_pos
                exact ⟨hk_pos, Nat.div_le_div_right hnN⟩
              · intro a ha b hb hab
                simp only [Finset.mem_filter] at ha hb
                rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                refine ⟨d ^ 2 * k, ?_, Nat.mul_div_right k hd2_pos⟩
                simp only [Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨one_le_mul hd2_pos hk.1, ?_⟩, dvd_mul_right _ _⟩
                exact (Nat.mul_le_mul_left _ hk.2).trans (Nat.mul_div_le N (d ^ 2))
            · simp
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]

/-- The Dirichlet series of the Möbius function at `s = 2` sums to `6 / π^2`:
`HasSum (fun d : ℕ => (μ d : ℝ) / d^2) (6 / Real.pi ^ 2)`.
Use for the asymptotic density of squarefree integers or coprime pairs. -/
theorem hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  have hre : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre
  have hhas : HasSum (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2)
      (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) :=
    hsum.LSeriesHasSum
  have hprod : LSeries 1 2 * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 :=
    LSeries_one_mul_Lseries_moebius hre
  rw [LSeries_one_eq_riemannZeta hre, riemannZeta_two] at hprod
  have hval : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    have hpi : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := by simp [Real.pi_ne_zero]
    rw [mul_comm] at hprod
    calc LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2
        = 1 / ((Real.pi : ℂ) ^ 2 / 6) := eq_div_of_mul_eq hpi hprod
      _ = 6 / (Real.pi : ℂ) ^ 2 := by ring
  rw [hval] at hhas
  have hre_has := Complex.hasSum_re hhas
  convert hre_has using 1
  · ext d
    by_cases hd : d = 0
    · subst hd
      simp
    · simp only [LSeries.term_def, hd, ↓reduceIte, Complex.cpow_ofNat]
      have hterm : (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) ^ 2 =
          (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hterm, Complex.ofReal_re]
  · have h6 : (6 / (Real.pi : ℂ) ^ 2) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h6, Complex.ofReal_re]

/-- Explicit `O(√N)` error bound between the number of squarefree integers in `{1, …, N}` and
the truncated Möbius main term `N * ∑_{1 ≤ d ≤ ⌊√N⌋} μ(d) / d^2`.
Use to derive the `6 / π^2` density of squarefree numbers. -/
theorem abs_card_squarefree_sub_mul_sum_moebius_le (N : ℕ) :
    |(((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤
      (Nat.sqrt N : ℝ) := by
  classical
  have hcast :
      (((Finset.Icc 1 N).filter Squarefree).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (card_squarefree_Icc_eq_sum_moebius N)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
    exact h
  have hdiff :
      (((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) := by
    rw [hcast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hdiff]
  calc
    |∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)|
      ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          |(ArithmeticFunction.moebius d : ℝ) *
            (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree d
          · have h1 : |ArithmeticFunction.moebius d| = 1 :=
              ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
            have h2 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
              exact_mod_cast h1
            linarith
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        have hfrac_le : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
          have h := Nat.cast_div_le (m := N) (n := d ^ 2) (α := ℝ)
          rw [Nat.cast_pow] at h
          exact h
        have hfrac_ge : (N : ℝ) / (d : ℝ) ^ 2 - 1 ≤ ((N / d ^ 2 : ℕ) : ℝ) := by
          have hd2_pos : 0 < d ^ 2 := by positivity
          have hlt : N < d ^ 2 * (N / d ^ 2 + 1) :=
            Nat.lt_mul_div_succ N hd2_pos
          have hlt' : (N : ℝ) < (d : ℝ) ^ 2 * (((N / d ^ 2 : ℕ) : ℝ) + 1) := by
            exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          linarith
        have hfrac : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        calc
          |(ArithmeticFunction.moebius d : ℝ)| *
              |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2|
            ≤ 1 * 1 := mul_le_mul hmu hfrac (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (Nat.sqrt N : ℝ) := by simp

/-- `(Nat.sqrt N : ℝ) / (N : ℝ) → 0` as `N → ∞`.
Use to show `O(√N)` error terms are `o(N)`. -/
theorem tendsto_nat_sqrt_div_atTop :
    Filter.Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨(K + 1) ^ 2, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hK1 : K + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hsq_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by
    have : 1 ≤ Nat.sqrt N := by omega
    positivity
  have hN_ge : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by nlinarith
    positivity
  have hinv : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / (Nat.sqrt N : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hsq_pos]
    nlinarith
  have hlt : 1 / (Nat.sqrt N : ℝ) < ε := by
    rw [div_lt_iff₀ hsq_pos]
    have hK_lt : 1 / ε < (Nat.sqrt N : ℝ) := by
      have : (K : ℝ) < (Nat.sqrt N : ℝ) := by
        exact_mod_cast (by omega : K < Nat.sqrt N)
      linarith
    have := (div_lt_iff₀ hε).mp hK_lt
    linarith
  linarith

/-- The natural density of squarefree integers in `{1, …, N}` tends to `6 / π^2` as `N → ∞`.
Use for asymptotic results involving the count of squarefree integers up to `N`. -/
theorem tendsto_card_squarefree_div_atTop :
    Filter.Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  classical
  have h_sum_lim :
      Filter.Tendsto (fun N : ℕ =>
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
    have h_range :
        Filter.Tendsto (fun m : ℕ =>
            ∑ d ∈ Finset.range m,
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
          Filter.atTop (nhds (6 / Real.pi ^ 2)) := hasSum_moebius_div_sq.tendsto_sum_nat
    have h_sqrt_top : Filter.Tendsto (fun N : ℕ => Nat.sqrt N + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b ^ 2, fun N hN => ?_⟩
      have hle : b ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
      omega
    refine (h_range.comp h_sqrt_top).congr fun N => ?_
    change ∑ d ∈ Finset.range (Nat.sqrt N + 1),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    rw [Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 (Nat.sqrt N + 1) = insert 0 (Finset.Icc 1 (Nat.sqrt N)) := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have h_err :
      Filter.Tendsto (fun N : ℕ =>
          (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) -
            ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ)) ?_
      tendsto_nat_sqrt_div_atTop
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrew :
        (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) -
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ((((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
          (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_card_squarefree_sub_mul_sum_moebius_le N) hN_pos.le
  have h := h_err.add h_sum_lim
  simpa using h

end AquiferMemo
