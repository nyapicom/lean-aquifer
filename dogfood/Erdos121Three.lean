/-
次: Work 節 1（`lean-worker`, `Model="flash"`）→ Work 節 2（`lean-worker`, `Model="flash"`）→ Finish（`memo-mover`, `Model="flash"` → 親で `memo_sync` + `verify`）。
作業ファイル: `dogfood/Erdos121Three.lean`（目標: `Erdos121.erdos_121.variants.three`、現在 `sorry` 10 件: 節 1 に 4 件・節 2 に 6 件）。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«121»
import AquiferMemo.AnalyticNT

/-!
# Erdős Problem 121 (`variants.three`): `F 3 N ~ N`

Proof sketch (Erdős–Sós–Sárközy [ESS95], elementary Hardy–Ramanujan / Rankin–Chebyshev–Mertens):
1. Write each `n ≥ 1` as `n = r(n)^2 * s(n)` with `s(n)` squarefree. If `a * b * c` is a square,
   then `s(a) = u * w`, `s(b) = u * v`, `s(c) = v * w` for pairwise coprime squarefree `u, v, w`.
2. Given `ε ∈ (0, 1/2]`, set `η = ε / 4`, `K = ⌈4 / ε⌉`, `δ = η / K^2`, `M = ⌊δ^(-1/2) * √N⌋`,
   and `S(N) = ∑_{p ≤ N} 1/p`. Remove from `{1, …, N}` four bad sets:
   - `B₁`: `n < η * N` (size `≤ η * N = (ε/4) N`);
   - `B₂`: `r(n) > K` (size `≤ N * ∑_{r > K} 1/r^2 ≤ N / K ≤ (ε/4) N`);
   - `B₃`: `ω(n) > (5/4) S(N)` (by Turán's second moment `∑ (ω(n) - S(N))^2 ≤ 3 N S(N)`,
     size `≤ 48 N / S(N) = o(N)` since `S(N) → ∞`);
   - `B₄`: `r(n) ≤ K`, `ω(s(n)) ≤ (5/4) S(N)`, and `s(n) = u * w` with coprime squarefree
     `u, w ∈ [1, M]`.
3. Any remaining triple `{a, b, c} ⊆ A` with `IsSquare (a * b * c)` has `s(a), s(b), s(c) ∈ [δ N, N]`,
   forcing `u^2 = s(a) s(b) / s(c) ≤ δ^(-1) N` and `w^2 ≤ δ^(-1) N`, hence `u, w ≤ M`, so `a ∈ B₄`,
   contradiction.
4. By Rankin's trick (`α = 1/2`), `|B₄| ≤ K * 2^((5/4) S(N)) * (∑_{u ≤ M, sqfree} (1/2)^ω(u))^2`.
   Log-weighting (`log u = ∑_{p ∣ u} log p`), Chebyshev's `θ(x) ≤ (log 4) x`, and the squarefree
   Euler product in `AquiferMemo.AnalyticNT` give `∑_{u ≤ M, sqfree} (1/2)^ω(u) ≤ 4 M / log M * exp(S(M)/2)`.
   With `Mertens` (`S(N) ≤ log log N + 6`) and `E = 1 + (5/4) log 2 < 15/8 < 2`,
   `|B₄| ≪_ε N * exp(E * S(N)) / (log N)^2 ≪ N / (log N)^(1/8) = o(N)`.
-/

open Filter Topology Finset
open scoped Asymptotics Classical

namespace Erdos121Three

/-- Squarefree part of `n`: the product of primes dividing `n` to an odd power. -/
noncomputable def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with Odd (n.factorization p), p

/-- Square-root part of `n`: the product of `p ^ (v_p(n) / 2)` over `p ∣ n`. -/
noncomputable def sqRootPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- Sum of reciprocals of primes `≤ N`. -/
noncomputable def primeInvSum (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesLE, (p : ℝ)⁻¹

/- ### Section 1: Squarefree-square decomposition, triple factorization, and `B₁`/`B₂` bounds -/

/-- The product of a finite set of primes is squarefree. -/
private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  have hne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  refine Nat.squarefree_of_factorization_le_one hne fun q => ?_
  rw [Nat.factorization_prod_apply fun p hp => (hs p hp).ne_zero]
  have hcongr : ∑ p ∈ s, p.factorization q = ∑ p ∈ s, (if p = q then 1 else 0) :=
    Finset.sum_congr rfl fun p hp => by
      rw [(hs p hp).factorization, Finsupp.single_apply]
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs <;> omega

/-- Canonical decomposition `n = sqRootPart n ^ 2 * sqfreePart n` for `n ≠ 0`, together with
`Squarefree (sqfreePart n)`, prime-factor inclusion, and positivity of both parts. -/
lemma sqRootPart_sq_mul_sqfreePart {n : ℕ} (hn : n ≠ 0) :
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

/-- If `a * b * c` is a square for positive `a, b, c`, then their squarefree parts decompose as
`u * w`, `u * v`, `v * w` for squarefree `u, v, w` with `u` and `w` coprime. -/
lemma exists_coprime_triple_of_isSquare_mul {a b c : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsq : IsSquare (a * b * c)) :
    ∃ u v w : ℕ, Squarefree u ∧ Squarefree v ∧ Squarefree w ∧ u.Coprime w ∧
      sqfreePart a = u * w ∧ sqfreePart b = u * v ∧ sqfreePart c = v * w := by
  obtain ⟨ha_eq, hsf_a, _, _, h1a⟩ := sqRootPart_sq_mul_sqfreePart ha
  obtain ⟨hb_eq, hsf_b, _, _, h1b⟩ := sqRootPart_sq_mul_sqfreePart hb
  obtain ⟨hc_eq, hsf_c, _, _, h1c⟩ := sqRootPart_sq_mul_sqfreePart hc
  have hsa_ne : sqfreePart a ≠ 0 := by omega
  have hsb_ne : sqfreePart b ≠ 0 := by omega
  have hsc_ne : sqfreePart c ≠ 0 := by omega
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

/-- Cardinality of `{n ∈ [1, N] : n < η * N}` is at most `η * N`. -/
lemma card_filter_lt_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ))).card : ℝ) ≤ η * (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ)) ⊆
      Finset.Icc 1 ⌊η * (N : ℝ)⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, Nat.le_floor hn.2.le⟩
  have hcard : ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ))).card ≤
      ⌊η * (N : ℝ)⌋₊ := by
    calc
      ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ))).card
        ≤ (Finset.Icc 1 ⌊η * (N : ℝ)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊η * (N : ℝ)⌋₊ := by simp
  calc
    (((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ))).card : ℝ)
      ≤ (⌊η * (N : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ η * (N : ℝ) := Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg N))

/-- Telescoping bound on `∑ r ∈ Icc (K + 1) N, 1 / r ^ 2 ≤ 1 / K` for `K ≥ 1`. -/
private lemma sum_Icc_inv_sq_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ r ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have htel : ∀ M : ℕ,
      ∑ r ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ)) ≤ 1 / (K : ℝ) := by
    have h_exact : ∀ M : ℕ, K ≤ M →
        ∑ r ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
          1 / (K : ℝ) - 1 / (M : ℝ) := by
      intro M hKM
      induction M with
      | zero =>
        have : K = 0 := by omega
        omega
      | succ M ih =>
        rcases eq_or_lt_of_le hKM with h_eq | h_lt
        · rw [← h_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · have hKM' : K ≤ M := by omega
          rw [Finset.sum_Icc_succ_top (by omega), ih hKM']
          push_cast
          ring
    intro M
    by_cases hKM : K ≤ M
    · rw [h_exact M hKM]
      have hM_nonneg : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
    · have hEmpty : Finset.Icc (K + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmpty, Finset.sum_empty]
      positivity
  refine le_trans (Finset.sum_le_sum fun r hr => ?_) (htel N)
  rw [Finset.mem_Icc] at hr
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  rw [div_sub_div _ _ hr1_pos.ne' hr_pos.ne']
  rw [div_le_div_iff₀ (pow_pos hr_pos 2) (mul_pos hr1_pos hr_pos)]
  nlinarith

/-- Cardinality of `{n ∈ [1, N] : K < sqRootPart n}` is at most `N / K` for `K ≥ 1`. -/
lemma card_filter_sqRootPart_gt_le (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun n => K < sqRootPart n) ⊆
      (Finset.Icc (K + 1) N).biUnion (fun r => (Finset.Icc 1 N).filter (fun n => r ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_ne : n ≠ 0 := by omega
    obtain ⟨hn_eq, _, _, h1sr, h1sf⟩ := sqRootPart_sq_mul_sqfreePart hn_ne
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
  calc
    (((Finset.Icc 1 N).filter (fun n => K < sqRootPart n)).card : ℝ)
      ≤ ∑ r ∈ Finset.Icc (K + 1) N, (N : ℝ) / (r : ℝ) ^ 2 := hcard
    _ = (N : ℝ) * ∑ r ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le K N hK) (Nat.cast_nonneg N)
    _ = (N : ℝ) / (K : ℝ) := by ring

/- ### Section 2: Turán variance, weighted squarefree sum, and Rankin/Mertens `B₄` bound -/

/-- The sum of reciprocals of primes `≤ N` diverges to `+∞`. -/
lemma tendsto_primeInvSum_atTop :
    Tendsto primeInvSum atTop atTop := by
  let f : ℕ → ℝ := {p : ℕ | Nat.Prime p}.indicator (fun n => (1 : ℝ) / n)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) n
  have hnot : ¬ Summable f := not_summable_one_div_on_primes
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, f i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nonneg).mp hnot
  have h_eq : ∀ N : ℕ, primeInvSum N = ∑ i ∈ Finset.range (N + 1), f i := by
    intro N
    rw [primeInvSum, Nat.primesLE_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Nat.Prime i
    · simp [f, hi, one_div]
    · simp [f, hi]
  have h_fn : primeInvSum = fun N : ℕ => ∑ i ∈ Finset.range (N + 1), f i := funext h_eq
  rw [h_fn]
  exact htend.comp (tendsto_add_atTop_nat 1)

/-- First moment of `ω(n)` over `1 ≤ n ≤ N`: `∑_{n=1}^N ω(n) = ∑_{p ≤ N} ⌊N / p⌋`. -/
private lemma sum_Icc_card_primeFactors_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) =
      ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      (n.primeFactors.card : ℝ) =
        ∑ p ∈ N.primesLE, (if p ∣ n then (1 : ℝ) else 0) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    have hn0 : n ≠ 0 := by omega
    have hflt : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2, h.2, hn0⟩,
        fun h => ⟨⟨(Nat.le_of_dvd hn0.bot_lt h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
    rw [← hflt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsum : (∑ n ∈ Finset.Icc 1 N, (if p ∣ n then (1 : ℝ) else 0)) =
      (((Finset.Ioc 0 N).filter (fun n => p ∣ n)).card : ℝ) := by
    rw [hIcc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [hsum, Nat.Ioc_filter_dvd_card_eq_div]

/-- Turán's second-moment variance bound: `∑_{n=1}^N (ω(n) - S(N))^2 ≤ 3 N S(N)`. -/
lemma turan_variance_bound (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 ≤
      3 * (N : ℝ) * primeInvSum N := by
  have hS_nonneg : 0 ≤ primeInvSum N :=
    Finset.sum_nonneg fun p _ => by positivity
  have h_first : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) =
      ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := sum_Icc_card_primeFactors_eq N
  have h_first_upper : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ≤
      (N : ℝ) * primeInvSum N := by
    rw [h_first, primeInvSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    linarith [show (N : ℝ) / (p : ℝ) = (N : ℝ) * (p : ℝ)⁻¹ by ring]
  have h_primes_card : (N.primesLE.card : ℝ) ≤ (N : ℝ) := by
    have hsub : N.primesLE ⊆ Finset.Icc 1 N := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.one_lt.le, hp.1⟩
    have hc : N.primesLE.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    exact_mod_cast (by omega : N.primesLE.card ≤ N)
  have h_first_lower : (N : ℝ) * primeInvSum N - (N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) := by
    rw [h_first]
    have hterm : ∀ p ∈ N.primesLE, (N : ℝ) * (p : ℝ)⁻¹ - 1 ≤ ((N / p : ℕ) : ℝ) := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hlt : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hp_prime.pos
      have hltR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add]
      have hdiv : (N : ℝ) * (p : ℝ)⁻¹ < ((N / p : ℕ) : ℝ) + 1 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hp_pos]
        linarith
      exact hdiv.le
    calc
      (N : ℝ) * primeInvSum N - (N : ℝ)
        ≤ (N : ℝ) * primeInvSum N - (N.primesLE.card : ℝ) := by linarith
      _ = ∑ p ∈ N.primesLE, ((N : ℝ) * (p : ℝ)⁻¹ - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, primeInvSum]
      _ ≤ ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have h_second : ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 ≤
      (N : ℝ) * primeInvSum N + (N : ℝ) * (primeInvSum N) ^ 2 := by
    have hsq_term : ∀ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2 =
        ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      have hn0 : n ≠ 0 := by omega
      have hcard : (n.primeFactors.card : ℝ) =
          ∑ p ∈ N.primesLE, (if p ∣ n then (1 : ℝ) else 0) := by
        have hsub : n.primeFactors ⊆ N.primesLE := by
          intro p hp
          rw [Nat.mem_primeFactors] at hp
          exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn0.bot_lt hp.2.1).trans hnN, hp.1⟩
        have hflt : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hn0⟩,
            fun h => ⟨⟨(Nat.le_of_dvd hn0.bot_lt h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
        rw [← hflt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hcard, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
    rw [Finset.sum_congr rfl hsq_term, Finset.sum_comm]
    have hswap : (∑ p ∈ N.primesLE, ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ N.primesLE,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)) =
        ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    have h_pair : ∀ p ∈ N.primesLE, ∀ q ∈ N.primesLE,
        ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
          (if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
            (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
      intro p hp q hq
      have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
          (((Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) := by
        rw [hIcc, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      rw [hsum_eq]
      by_cases hpq : p = q
      · subst hpq
        have hflt : (Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ p ∣ n) =
            (Finset.Ioc 0 N).filter (fun n => p ∣ n) := by
          ext n; simp [and_self]
        rw [hflt, Nat.Ioc_filter_dvd_card_eq_div]
        simp only [↓reduceIte]
        have hle : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) * (p : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact Nat.cast_div_le
        have hnn : 0 ≤ (N : ℝ) * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by positivity
        linarith
      · have hcop : p.Coprime q :=
          (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq
        have hflt : (Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n) =
            (Finset.Ioc 0 N).filter (fun n => p * q ∣ n) := by
          ext n
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hn, hp1, hq1⟩ => ⟨hn, hcop.mul_dvd_of_dvd_of_dvd hp1 hq1⟩,
            fun ⟨hn, hpq1⟩ => ⟨hn, (dvd_mul_right p q).trans hpq1, (dvd_mul_left q p).trans hpq1⟩⟩
        rw [hflt, Nat.Ioc_filter_dvd_card_eq_div]
        simp only [hpq, ↓reduceIte, zero_add]
        have hle : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
        calc
          ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := hle
          _ = (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by push_cast; ring
    calc
      ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
          ∑ n ∈ Finset.Icc 1 N, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
            ((if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
              (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => h_pair p hp q hq
      _ = (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE, if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) +
            (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE, (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ = (N : ℝ) * primeInvSum N + (N : ℝ) * (primeInvSum N) ^ 2 := by
          have hdiag : (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
              if p = q then (N : ℝ) * (p : ℝ)⁻¹ else 0) = (N : ℝ) * primeInvSum N := by
            rw [primeInvSum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_ite_eq]
            simp only [hp, ↓reduceIte]
          have hoff : (∑ p ∈ N.primesLE, ∑ q ∈ N.primesLE,
              (N : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹) = (N : ℝ) * (primeInvSum N) ^ 2 := by
            rw [primeInvSum, sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [hdiag, hoff]
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 =
        (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) ^ 2) -
          2 * primeInvSum N * (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) +
          (N : ℝ) * (primeInvSum N) ^ 2 := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 =
          (n.primeFactors.card : ℝ) ^ 2 - 2 * primeInvSum N * (n.primeFactors.card : ℝ) +
            (primeInvSum N) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hN : N + 1 - 1 = N := by omega
    rw [hN]
  rw [h_expand]
  have hmul : 2 * primeInvSum N * ((N : ℝ) * primeInvSum N - (N : ℝ)) ≤
      2 * primeInvSum N * ∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ) :=
    mul_le_mul_of_nonneg_left h_first_lower (by positivity)
  linarith

/-- By Chebyshev's inequality and Turán's variance bound, at most `48 N / S(N)` integers
`n ∈ [1, N]` have `ω(n) > (5 / 4) S(N)`. -/
lemma card_filter_omega_gt_le (N : ℕ) (hS : 0 < primeInvSum N) :
    (((Finset.Icc 1 N).filter
      (fun n => (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ))).card : ℝ) ≤
      48 * (N : ℝ) / primeInvSum N := by
  let F := (Finset.Icc 1 N).filter
    (fun n => (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ))
  have hF_le : (F.card : ℝ) * ((primeInvSum N) ^ 2 / 16) ≤
      ∑ n ∈ F, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ) :=
      (Finset.mem_filter.mp hn).2
    have hdiff : (1 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ) - primeInvSum N := by
      linarith
    have hsq : ((1 / 4 : ℝ) * primeInvSum N) ^ 2 ≤
        ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 := by
      nlinarith
    linarith
  have hF_sum : ∑ n ∈ F, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h_tot : (F.card : ℝ) * ((primeInvSum N) ^ 2 / 16) ≤ 3 * (N : ℝ) * primeInvSum N :=
    hF_le.trans (hF_sum.trans (turan_variance_bound N))
  have hpos : 0 < (primeInvSum N) ^ 2 / 16 := by positivity
  rw [le_div_iff₀ hS]
  have hmul : (F.card : ℝ) * ((primeInvSum N) ^ 2 / 16) * 16 ≤ 3 * (N : ℝ) * primeInvSum N * 16 :=
    mul_le_mul_of_nonneg_right h_tot (by norm_num)
  have hmul2 : (F.card : ℝ) * (primeInvSum N) ^ 2 ≤ 48 * (N : ℝ) * primeInvSum N := by
    linarith
  nlinarith

/-- Elementary Chebyshev–Euler upper bound on the half-weighted squarefree sum:
`∑_{u ≤ M, sqfree} (1/2)^ω(u) ≤ 4 M / log M * exp((1/2) S(M))` for `M ≥ 4`. -/
lemma sum_squarefree_half_pow_omega_le {M : ℕ} (hM : 4 ≤ M) :
    ∑ u ∈ (Finset.Icc 1 M).filter Squarefree, ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
      4 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
  let S_M := (Finset.Icc 1 M).filter Squarefree
  have hM_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hS_nonneg : 0 ≤ primeInvSum M := Finset.sum_nonneg fun _ _ => by positivity
  have hexp_ge_one : 1 ≤ Real.exp ((1 / 2 : ℝ) * primeInvSum M) :=
    Real.one_le_exp (by positivity)
  have hsplit : ∑ u ∈ S_M, ((1 / 2 : ℝ) ^ u.primeFactors.card) =
      (∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)) +
      (∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h_small :
      ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
        2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
    have hterm : ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
        ((S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ))).card : ℝ) := by
      calc ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)
          ≤ ∑ _u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => pow_le_one₀ (by norm_num) (by norm_num)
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
    calc ∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)
        ≤ √(M : ℝ) := hterm.trans hcard_le
      _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := hsqrt_le
      _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
          exact le_mul_of_one_le_right (by positivity) hexp_ge_one
  let B : ℝ := ∑ u ∈ S_M, ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ)
  have hB_eq : B = ∑ p ∈ M.primesLE,
      ∑ u ∈ S_M.filter (fun u => p ∈ u.primeFactors),
        ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ) := by
    have hu_log : ∀ u ∈ S_M,
        ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ) =
          ∑ p ∈ M.primesLE,
            (if p ∈ u.primeFactors then ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ) else 0) := by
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
    change ∑ u ∈ S_M, ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ) = _
    rw [Finset.sum_congr rfl hu_log, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.sum_filter (p := fun (u : ℕ) => p ∈ u.primeFactors)
      (f := fun (u : ℕ) => ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ))).symm
  have hB_le : B ≤ Real.log 2 * (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
    have h_reindex : ∀ p ∈ M.primesLE,
        (∑ u ∈ S_M.filter (fun u => p ∈ u.primeFactors),
          ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ) := by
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
          ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ) =
            (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (u / p).primeFactors.card) * Real.log (p : ℝ)) := by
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
      have hsum_eq : ∑ u ∈ T, ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (p : ℝ) =
          (1 / 2 : ℝ) * ∑ v ∈ T.image (fun u => u / p),
            ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ) := by
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, Finset.sum_image hinj]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => ?_
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      positivity
    have hsum1 : B ≤ (1 / 2 : ℝ) * ∑ p ∈ M.primesLE,
        ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ) := by
      rw [hB_eq, Finset.mul_sum]
      exact Finset.sum_le_sum h_reindex
    have hsum2 : (∑ p ∈ M.primesLE, ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
          ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ)) =
        ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) *
          ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) := by
      have hrewrite : ∀ p ∈ M.primesLE,
          (∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
            ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ)) =
          ∑ v ∈ S_M, (if p ∈ (M / v).primesLE then
            ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ) else 0) :=
        fun p _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_le : M / v ≤ M := Nat.div_le_self M v
      have hsub : (M / v).primesLE ⊆ M.primesLE := Nat.primesLE_mono hv_le
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hflt : M.primesLE.filter (fun p => p ∈ (M / v).primesLE) = (M / v).primesLE := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hflt]
    have hsum3 : (1 / 2 : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) *
          ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) ≤
        Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ) := by
      have htheta : ∀ v ∈ S_M,
          ((1 / 2 : ℝ) ^ v.primeFactors.card) * ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) ≤
            (2 * Real.log 2 * (M : ℝ)) * (((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ)) := by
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
        calc ((1 / 2 : ℝ) ^ v.primeFactors.card) * ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ)
            ≤ ((1 / 2 : ℝ) ^ v.primeFactors.card) * (2 * Real.log 2 * ((M : ℝ) / (v : ℝ))) :=
              mul_le_mul_of_nonneg_left hth (by positivity)
          _ = (2 * Real.log 2 * (M : ℝ)) * (((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ)) := by
              ring
      calc (1 / 2 : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) *
              ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ)
          ≤ (1 / 2 : ℝ) * ∑ v ∈ S_M, (2 * Real.log 2 * (M : ℝ)) *
              (((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum htheta) (by norm_num)
        _ = Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ) := by
            rw [← Finset.mul_sum]; ring
    have h_euler : ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ) ≤
        Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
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
      calc ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ)
          ≤ ∑ v ∈ d.divisors.filter Squarefree,
              ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun v _ _ => by positivity
        _ = ∏ p ∈ d.primeFactors, (1 + (1 / 2 : ℝ) / (p : ℝ)) :=
            (AquiferMemo.AnalyticNT.prod_primeFactors_one_add_div_eq_sum_filter_squarefree
              (1 / 2 : ℝ) hd_ne).symm
        _ = ∏ p ∈ M.primesLE, (1 + (1 / 2 : ℝ) * (p : ℝ)⁻¹) := by
            rw [hd_pf]
            refine Finset.prod_congr rfl fun p _ => by ring
        _ ≤ Real.exp (∑ p ∈ M.primesLE, (1 / 2 : ℝ) * (p : ℝ)⁻¹) :=
            Real.prod_one_add_le_exp_sum M.primesLE (f := fun p => (1 / 2 : ℝ) * (p : ℝ)⁻¹)
              fun p => by positivity
        _ = Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
            rw [← Finset.mul_sum, primeInvSum]
    calc B
        ≤ (1 / 2 : ℝ) * ∑ p ∈ M.primesLE,
            ∑ v ∈ S_M.filter (fun v => p ∈ (M / v).primesLE),
              ((1 / 2 : ℝ) ^ v.primeFactors.card) * Real.log (p : ℝ) := hsum1
      _ = (1 / 2 : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) *
            ∑ p ∈ (M / v).primesLE, Real.log (p : ℝ) := by rw [hsum2]
      _ ≤ Real.log 2 * (M : ℝ) * ∑ v ∈ S_M, ((1 / 2 : ℝ) ^ v.primeFactors.card) / (v : ℝ) := hsum3
      _ ≤ Real.log 2 * (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) :=
          mul_le_mul_of_nonneg_left h_euler (by positivity)
  have h_large :
      ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
        2 * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
    have hterm : ∀ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
        ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
          (2 / Real.log (M : ℝ)) * (((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ)) := by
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
      calc ((1 / 2 : ℝ) ^ u.primeFactors.card)
          = ((1 / 2 : ℝ) ^ u.primeFactors.card) * 1 := (mul_one _).symm
        _ ≤ ((1 / 2 : ℝ) ^ u.primeFactors.card) * ((2 / Real.log (M : ℝ)) * Real.log (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_one (by positivity)
        _ = (2 / Real.log (M : ℝ)) * (((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ)) := by
            ring
    have hsub_sum :
        ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
            ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ) ≤ B := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro u hu _
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have hlog_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu1)
      positivity
    calc ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)
        ≤ ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
            (2 / Real.log (M : ℝ)) * (((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 / Real.log (M : ℝ)) *
            ∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)),
              ((1 / 2 : ℝ) ^ u.primeFactors.card) * Real.log (u : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / Real.log (M : ℝ)) * B :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ (2 / Real.log (M : ℝ)) * (Real.log 2 * (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 2 * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
          ring
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  calc ∑ u ∈ S_M, ((1 / 2 : ℝ) ^ u.primeFactors.card)
      = (∑ u ∈ S_M.filter (fun u : ℕ => (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)) +
        (∑ u ∈ S_M.filter (fun u : ℕ => ¬ (u : ℝ) ≤ √(M : ℝ)), ((1 / 2 : ℝ) ^ u.primeFactors.card)) := hsplit
    _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) +
        2 * Real.log 2 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) :=
        add_le_add h_small h_large
    _ = (2 + 2 * Real.log 2) * ((M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M)) := by
        ring
    _ ≤ 4 * ((M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by ring

/-- Bad set `B₄`: integers `n ∈ [1, N]` with small square-root part (`≤ K`), normal
`ω(sqfreePart n) ≤ (5/4) S(N)`, and a balanced coprime squarefree factorization
`sqfreePart n = u * w` with `u, w ∈ [1, M]`. -/
noncomputable def badBalanced (N K M : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n : ℕ =>
    sqRootPart n ≤ K ∧
    ((sqfreePart n).primeFactors.card : ℝ) ≤ (5 / 4 : ℝ) * primeInvSum N ∧
    ∃ u ∈ Finset.Icc 1 M, ∃ w ∈ Finset.Icc 1 M,
      Squarefree u ∧ Squarefree w ∧ u.Coprime w ∧ sqfreePart n = u * w)
    (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)

private lemma mem_badBalanced {N K M n : ℕ} :
    n ∈ badBalanced N K M ↔
      n ∈ Finset.Icc 1 N ∧
      sqRootPart n ≤ K ∧
      ((sqfreePart n).primeFactors.card : ℝ) ≤ (5 / 4 : ℝ) * primeInvSum N ∧
      ∃ u ∈ Finset.Icc 1 M, ∃ w ∈ Finset.Icc 1 M,
        Squarefree u ∧ Squarefree w ∧ u.Coprime w ∧ sqfreePart n = u * w := by
  unfold badBalanced
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]

/-- Rankin bound on the bad set `badBalanced N K M`. -/
lemma card_bad_balanced_le {N K M : ℕ} (hM : 4 ≤ M) (hMN : M ≤ N) :
    ((badBalanced N K M).card : ℝ) ≤
      (K : ℝ) * (16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 *
        Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N)) := by
  let S_M := (Finset.Icc 1 M).filter Squarefree
  let uFn : ℕ → ℕ := fun n =>
    if h : n ∈ badBalanced N K M then Classical.choose (mem_badBalanced.mp h).2.2.2 else 0
  let wFn : ℕ → ℕ := fun n =>
    if h : n ∈ badBalanced N K M then
      Classical.choose (Classical.choose_spec (mem_badBalanced.mp h).2.2.2).2
    else 0
  let f : ℕ → ℕ × ℕ × ℕ := fun n => (sqRootPart n, uFn n, wFn n)
  have hf_spec : ∀ n ∈ badBalanced N K M,
      sqRootPart n ∈ Finset.Icc 1 K ∧ uFn n ∈ S_M ∧ wFn n ∈ S_M ∧
        (uFn n).Coprime (wFn n) ∧ sqfreePart n = uFn n * wFn n := by
    intro n hn
    have hmem := mem_badBalanced.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hmem.1).1
    have hn0 : n ≠ 0 := by omega
    have hsr1 : 1 ≤ sqRootPart n := (sqRootPart_sq_mul_sqfreePart hn0).2.2.2.1
    have hu_spec := Classical.choose_spec hmem.2.2.2
    have hw_spec := Classical.choose_spec hu_spec.2
    have hu_eq : uFn n = Classical.choose hmem.2.2.2 := by simp [uFn, hn]
    have hw_eq : wFn n = Classical.choose hu_spec.2 := by simp [wFn, hn]
    refine ⟨Finset.mem_Icc.mpr ⟨hsr1, hmem.2.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [hu_eq]
      exact Finset.mem_filter.mpr ⟨hu_spec.1, hw_spec.2.1⟩
    · rw [hw_eq]
      exact Finset.mem_filter.mpr ⟨hw_spec.1, hw_spec.2.2.1⟩
    · rw [hu_eq, hw_eq]
      exact hw_spec.2.2.2.1
    · rw [hu_eq, hw_eq]
      exact hw_spec.2.2.2.2
  have hf_inj : Set.InjOn f (badBalanced N K M : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hf_spec n₁ hn₁
    have h2 := hf_spec n₂ hn₂
    have hn10 : n₁ ≠ 0 := by
      have := (Finset.mem_Icc.mp (mem_badBalanced.mp hn₁).1).1; omega
    have hn20 : n₂ ≠ 0 := by
      have := (Finset.mem_Icc.mp (mem_badBalanced.mp hn₂).1).1; omega
    have hsr : sqRootPart n₁ = sqRootPart n₂ := congrArg Prod.fst heq
    have hu : uFn n₁ = uFn n₂ := congrArg (fun p => p.2.1) heq
    have hw : wFn n₁ = wFn n₂ := congrArg (fun p => p.2.2) heq
    have hsf : sqfreePart n₁ = sqfreePart n₂ := by
      rw [h1.2.2.2.2, h2.2.2.2.2, hu, hw]
    rw [← (sqRootPart_sq_mul_sqfreePart hn10).1, ← (sqRootPart_sq_mul_sqfreePart hn20).1, hsr, hsf]
  have hf_sub : (badBalanced N K M).image f ⊆ Finset.Icc 1 K ×ˢ (S_M ×ˢ S_M) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    have hs := hf_spec n hn
    exact Finset.mem_product.mpr ⟨hs.1, Finset.mem_product.mpr ⟨hs.2.1, hs.2.2.1⟩⟩
  have hterm_le : ∀ n ∈ badBalanced N K M,
      (1 : ℝ) ≤ Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
        ((1 / 2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card) := by
    intro n hn
    have hs := hf_spec n hn
    have hmem := mem_badBalanced.mp hn
    have hcard_eq : (sqfreePart n).primeFactors.card =
        (uFn n).primeFactors.card + (wFn n).primeFactors.card := by
      rw [hs.2.2.2.2, hs.2.2.2.1.primeFactors_mul]
      exact Finset.card_union_of_disjoint hs.2.2.2.1.disjoint_primeFactors
    have hle_omega : ((uFn n).primeFactors.card + (wFn n).primeFactors.card : ℝ) ≤
        (5 / 4 : ℝ) * primeInvSum N := by
      have h' := hmem.2.2.1
      rw [hcard_eq] at h'
      exact_mod_cast h'
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp_le : (2 : ℝ) ^ ((uFn n).primeFactors.card + (wFn n).primeFactors.card) ≤
        Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) := by
      have hpow_eq : (2 : ℝ) ^ ((uFn n).primeFactors.card + (wFn n).primeFactors.card) =
          Real.exp ((((uFn n).primeFactors.card + (wFn n).primeFactors.card : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hpow_eq, Real.exp_le_exp]
      have hle' : (((uFn n).primeFactors.card + (wFn n).primeFactors.card : ℕ) : ℝ) * Real.log 2 ≤
          ((5 / 4 : ℝ) * primeInvSum N) * Real.log 2 := by
        exact mul_le_mul_of_nonneg_right (by push_cast; exact hle_omega) hlog2_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_right hexp_le
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card)
    have hone : (2 : ℝ) ^ ((uFn n).primeFactors.card + (wFn n).primeFactors.card) *
        ((1 / 2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card) = 1 := by
      rw [pow_add]
      have h1 : (2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (uFn n).primeFactors.card = 1 := by
        rw [← mul_pow]; norm_num
      have h2 : (2 : ℝ) ^ (wFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card = 1 := by
        rw [← mul_pow]; norm_num
      calc ((2 : ℝ) ^ (uFn n).primeFactors.card * (2 : ℝ) ^ (wFn n).primeFactors.card) *
            ((1 / 2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card)
          = ((2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (uFn n).primeFactors.card) *
            ((2 : ℝ) ^ (wFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1
    linarith
  have hsum_card : ((badBalanced N K M).card : ℝ) ≤
      Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
        ∑ x ∈ Finset.Icc 1 K ×ˢ (S_M ×ˢ S_M),
          ((1 / 2 : ℝ) ^ x.2.1.primeFactors.card * (1 / 2 : ℝ) ^ x.2.2.primeFactors.card) := by
    calc ((badBalanced N K M).card : ℝ)
        = ∑ _n ∈ badBalanced N K M, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ badBalanced N K M,
            Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
              ((1 / 2 : ℝ) ^ (uFn n).primeFactors.card * (1 / 2 : ℝ) ^ (wFn n).primeFactors.card) :=
          Finset.sum_le_sum hterm_le
      _ = Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
            ∑ n ∈ badBalanced N K M,
              ((1 / 2 : ℝ) ^ (f n).2.1.primeFactors.card * (1 / 2 : ℝ) ^ (f n).2.2.primeFactors.card) := by
          rw [← Finset.mul_sum]
      _ = Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
            ∑ x ∈ (badBalanced N K M).image f,
              ((1 / 2 : ℝ) ^ x.2.1.primeFactors.card * (1 / 2 : ℝ) ^ x.2.2.primeFactors.card) := by
          rw [Finset.sum_image hf_inj]
      _ ≤ Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
            ∑ x ∈ Finset.Icc 1 K ×ˢ (S_M ×ˢ S_M),
              ((1 / 2 : ℝ) ^ x.2.1.primeFactors.card * (1 / 2 : ℝ) ^ x.2.2.primeFactors.card) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => by positivity)
            (Real.exp_pos _).le
  have hprod_sum :
      ∑ x ∈ Finset.Icc 1 K ×ˢ (S_M ×ˢ S_M),
          ((1 / 2 : ℝ) ^ x.2.1.primeFactors.card * (1 / 2 : ℝ) ^ x.2.2.primeFactors.card) =
        (K : ℝ) * (∑ u ∈ S_M, (1 / 2 : ℝ) ^ u.primeFactors.card) ^ 2 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hK : K + 1 - 1 = K := by omega
    rw [hK]
    have hS_sq :
        (∑ u ∈ S_M, ∑ w ∈ S_M, (1 / 2 : ℝ) ^ u.primeFactors.card * (1 / 2 : ℝ) ^ w.primeFactors.card) =
          (∑ u ∈ S_M, (1 / 2 : ℝ) ^ u.primeFactors.card) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    rw [hS_sq]
  have hS_bound := sum_squarefree_half_pow_omega_le hM
  have hS_sq_bound :
      (∑ u ∈ S_M, (1 / 2 : ℝ) ^ u.primeFactors.card) ^ 2 ≤
        (4 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M)) ^ 2 := by
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_bound 2
  have hmono : primeInvSum M ≤ primeInvSum N := by
    rw [primeInvSum, primeInvSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hMN) fun _ _ _ => by positivity
  have hexp_sq :
      (Real.exp ((1 / 2 : ℝ) * primeInvSum M)) ^ 2 ≤ Real.exp (primeInvSum N) := by
    rw [← Real.exp_nat_mul]
    have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * primeInvSum M) ≤ primeInvSum N := by linarith
    exact Real.exp_le_exp.mpr (by simpa using h2)
  calc ((badBalanced N K M).card : ℝ)
      ≤ Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
          ((K : ℝ) * (∑ u ∈ S_M, (1 / 2 : ℝ) ^ u.primeFactors.card) ^ 2) := by
        rw [← hprod_sum]; exact hsum_card
    _ ≤ Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N) *
          ((K : ℝ) * (4 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M)) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_sq_bound (Nat.cast_nonneg K))
          (Real.exp_pos _).le
    _ = (K : ℝ) * (16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 *
          ((Real.exp ((1 / 2 : ℝ) * primeInvSum M)) ^ 2 *
            Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N))) := by ring
    _ ≤ (K : ℝ) * (16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 *
          (Real.exp (primeInvSum N) * Real.exp (((5 / 4 : ℝ) * Real.log 2) * primeInvSum N))) := by
        have hM_nn : 0 ≤ 16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_sq (Real.exp_pos _).le) hM_nn)
          (Nat.cast_nonneg K)
    _ = (K : ℝ) * (16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 *
          Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N)) := by
        rw [← Real.exp_add]
        congr 3
        ring

/-- Since `S(N) ≤ log log N + 6` and `1 + (5/4) log 2 < 15/8 < 2`, the Rankin factor
`exp((1 + (5/4) log 2) S(N)) / (log N)^2` tends to `0`. -/
lemma tendsto_exp_primeInvSum_div_log_sq :
    Tendsto (fun N : ℕ =>
      Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N) / (Real.log (N : ℝ)) ^ 2)
      atTop (nhds 0) := by
  let E : ℝ := 1 + (5 / 4 : ℝ) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hE_lt : E < 2 := by
    have hlt := Real.log_two_lt_d9
    dsimp [E]
    linarith
  have hbound : ∀ᶠ N : ℕ in atTop,
      Real.exp (E * primeInvSum N) / (Real.log (N : ℝ)) ^ 2 ≤
        Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - 2) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN2 : 2 ≤ N := by omega
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      have h3 : (1 : ℝ) < Real.log 3 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      exact h3.trans_le (Real.log_le_log (by norm_num) hN_real)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hmertens : primeInvSum N ≤ Real.log (Real.log (N : ℝ)) + 6 :=
      AquiferMemo.AnalyticNT.sum_primesLE_inv_le hN2
    have hexp_le : Real.exp (E * primeInvSum N) ≤
        Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E := by
      have h1 : E * primeInvSum N ≤ 6 * E + E * Real.log (Real.log (N : ℝ)) := by
        calc E * primeInvSum N ≤ E * (Real.log (Real.log (N : ℝ)) + 6) :=
              mul_le_mul_of_nonneg_left hmertens hE_pos.le
          _ = 6 * E + E * Real.log (Real.log (N : ℝ)) := by ring
      calc Real.exp (E * primeInvSum N)
          ≤ Real.exp (6 * E + E * Real.log (Real.log (N : ℝ))) := Real.exp_le_exp.mpr h1
        _ = Real.exp (6 * E) * Real.exp (Real.log (Real.log (N : ℝ)) * E) := by
            rw [Real.exp_add, mul_comm E]
        _ = Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E := by
            rw [Real.rpow_def_of_pos hlogN_pos]
    have hpow2 : (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ (2 : ℝ) := by norm_cast
    rw [hpow2]
    calc Real.exp (E * primeInvSum N) / (Real.log (N : ℝ)) ^ (2 : ℝ)
        ≤ (Real.exp (6 * E) * (Real.log (N : ℝ)) ^ E) / (Real.log (N : ℝ)) ^ (2 : ℝ) :=
          div_le_div_of_nonneg_right hexp_le (Real.rpow_nonneg hlogN_pos.le _)
      _ = Real.exp (6 * E) * ((Real.log (N : ℝ)) ^ E / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by ring
      _ = Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - 2) := by
          rw [← Real.rpow_sub hlogN_pos]
  have hzero : Tendsto (fun N : ℕ => Real.exp (6 * E) * (Real.log (N : ℝ)) ^ (E - 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(2 - E))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h1' : Tendsto (fun x : ℝ => x ^ (E - 2)) atTop (nhds 0) := by
      simpa [show -(2 - E) = E - 2 by ring] using h1
    have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (E - 2)) atTop (nhds 0) :=
      h1'.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := Real.exp (6 * E))).mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hbound
  filter_upwards with N
  positivity

/- ### Main assembly (sorry-free modulo Sections 1 and 2) -/

private lemma F_le_self {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : Erdos121.F k N ≤ N := by
  unfold Erdos121.F
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro S hS hcard
    have hSe : S = ∅ := Finset.subset_empty.mp hS
    subst hSe
    simp at hcard
    omega
  · rintro m ⟨A, hA, -, rfl⟩
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp

private lemma le_F_of_exists {k N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) :
    A.card ≤ Erdos121.F k N := by
  unfold Erdos121.F
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro m ⟨B, hB, -, rfl⟩
    calc B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hB
      _ = N := by simp
  · exact ⟨A, hA, hfree, rfl⟩

/-- The good subset `A ⊆ [1, N]` obtained by removing the four bad sets `B₁, B₂, B₃, B₄`. -/
private noncomputable def goodSet (N K M : ℕ) (η : ℝ) : Finset ℕ :=
  Finset.Icc 1 N \
    ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ)) ∪
     (Finset.Icc 1 N).filter (fun n : ℕ => K < sqRootPart n) ∪
     (Finset.Icc 1 N).filter
       (fun n : ℕ => (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ)) ∪
     badBalanced N K M)

private lemma goodSet_no_square_triple {N K M : ℕ} {η δ : ℝ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hδ_def : δ = η / (K : ℝ) ^ 2) (hδ_pos : 0 < δ)
    (hM_def : M = ⌊Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ)⌋₊) :
    ∀ S ⊆ goodSet N K M η, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n) := by
  intro S hSA hScard hsq
  rcases Finset.card_eq_three.mp hScard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haA : a ∈ goodSet N K M η := hSA (by simp)
  have hbA : b ∈ goodSet N K M η := hSA (by simp)
  have hcA : c ∈ goodSet N K M η := hSA (by simp)
  have hprod : ∏ n ∈ ({a, b, c} : Finset ℕ), n = a * b * c := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton, mul_assoc]
  rw [hprod] at hsq
  have mem_bounds : ∀ x ∈ goodSet N K M η,
      1 ≤ x ∧ x ≤ N ∧ η * (N : ℝ) ≤ (x : ℝ) ∧ sqRootPart x ≤ K ∧
      ((x.primeFactors.card : ℝ) ≤ (5 / 4 : ℝ) * primeInvSum N) := by
    intro x hx
    unfold goodSet at hx
    have hxIcc : x ∈ Finset.Icc 1 N := (Finset.mem_sdiff.mp hx).1
    have hxBad := (Finset.mem_sdiff.mp hx).2
    have hx1 : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp hxIcc
    have hnot1 : ¬ ((x : ℝ) < η * (N : ℝ)) := by
      intro h; exact hxBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxIcc, h⟩))))
    have hnot2 : ¬ (K < sqRootPart x) := by
      intro h; exact hxBad (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxIcc, h⟩))))
    have hnot3 : ¬ ((5 / 4 : ℝ) * primeInvSum N < (x.primeFactors.card : ℝ)) := by
      intro h; exact hxBad (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxIcc, h⟩)))
    exact ⟨hx1.1, hx1.2, le_of_not_gt hnot1, le_of_not_gt hnot2, le_of_not_gt hnot3⟩
  have hsqfree_bounds : ∀ x ∈ goodSet N K M η,
      δ * (N : ℝ) ≤ (sqfreePart x : ℝ) ∧ (sqfreePart x : ℝ) ≤ (N : ℝ) := by
    intro x hx
    obtain ⟨hx1, hxN, hxη, hxK, -⟩ := mem_bounds x hx
    have hx0 : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hx1)
    obtain ⟨hdecomp, -, -, hr1, -⟩ := sqRootPart_sq_mul_sqfreePart hx0
    have hK_sq : ((sqRootPart x : ℝ) ^ 2) ≤ (K : ℝ) ^ 2 := by
      have h1 : (sqRootPart x : ℝ) ≤ (K : ℝ) := by exact_mod_cast hxK
      nlinarith [Nat.cast_nonneg (α := ℝ) (sqRootPart x)]
    have hmul : (sqRootPart x : ℝ) ^ 2 * (sqfreePart x : ℝ) = (x : ℝ) := by
      exact_mod_cast hdecomp
    have hlo : δ * (N : ℝ) ≤ (sqfreePart x : ℝ) := by
      rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : η * (N : ℝ) ≤ (K : ℝ) ^ 2 * (sqfreePart x : ℝ) := by
        calc η * (N : ℝ) ≤ (x : ℝ) := hxη
          _ = (sqRootPart x : ℝ) ^ 2 * (sqfreePart x : ℝ) := hmul.symm
          _ ≤ (K : ℝ) ^ 2 * (sqfreePart x : ℝ) :=
            mul_le_mul_of_nonneg_right hK_sq (Nat.cast_nonneg _)
      linarith
    have hhi : (sqfreePart x : ℝ) ≤ (N : ℝ) := by
      have h1 : sqfreePart x ≤ x := by
        have : 1 ≤ sqRootPart x ^ 2 := one_le_pow₀ hr1
        calc sqfreePart x = 1 * sqfreePart x := (one_mul _).symm
          _ ≤ sqRootPart x ^ 2 * sqfreePart x := Nat.mul_le_mul_right _ this
          _ = x := hdecomp
      exact_mod_cast le_trans h1 hxN
    exact ⟨hlo, hhi⟩
  obtain ⟨ha1, haN, -, haK, haω⟩ := mem_bounds a haA
  obtain ⟨hb1, -, -, -, -⟩ := mem_bounds b hbA
  obtain ⟨hc1, -, -, -, -⟩ := mem_bounds c hcA
  have ha0 : a ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ha1)
  have hb0 : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hb1)
  have hc0 : c ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hc1)
  obtain ⟨u, v, w, hu_sf, hv_sf, hw_sf, huw_cop, hsa, hsb, hsc⟩ :=
    exists_coprime_triple_of_isSquare_mul ha0 hb0 hc0 hsq
  obtain ⟨hsa_lo, hsa_hi⟩ := hsqfree_bounds a haA
  obtain ⟨hsb_lo, hsb_hi⟩ := hsqfree_bounds b hbA
  obtain ⟨hsc_lo, hsc_hi⟩ := hsqfree_bounds c hcA
  have hu_pos : 1 ≤ u := by
    have : 1 ≤ sqfreePart a := (sqRootPart_sq_mul_sqfreePart ha0).2.2.2.2
    rw [hsa] at this
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le Nat.zero_lt_one this)
  have hw_pos : 1 ≤ w := by
    have : 1 ≤ sqfreePart a := (sqRootPart_sq_mul_sqfreePart ha0).2.2.2.2
    rw [hsa] at this
    exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le Nat.zero_lt_one this)
  have factor_le_M : ∀ x s1 s2 s3 : ℕ,
      x ^ 2 * s3 = s1 * s2 →
      (s1 : ℝ) ≤ (N : ℝ) → (s2 : ℝ) ≤ (N : ℝ) → δ * (N : ℝ) ≤ (s3 : ℝ) → x ≤ M := by
    intro x s1 s2 s3 hmul hs1 hs2 hs3
    have hx2_mul : (x : ℝ) ^ 2 * (s3 : ℝ) = (s1 : ℝ) * (s2 : ℝ) := by exact_mod_cast hmul
    have hx2_le : (x : ℝ) ^ 2 ≤ δ⁻¹ * (N : ℝ) := by
      have h1 : (x : ℝ) ^ 2 * (δ * (N : ℝ)) ≤ (N : ℝ) * (N : ℝ) := by
        calc (x : ℝ) ^ 2 * (δ * (N : ℝ))
            ≤ (x : ℝ) ^ 2 * (s3 : ℝ) := mul_le_mul_of_nonneg_left hs3 (sq_nonneg _)
          _ = (s1 : ℝ) * (s2 : ℝ) := hx2_mul
          _ ≤ (N : ℝ) * (N : ℝ) :=
              mul_le_mul hs1 hs2 (Nat.cast_nonneg _) (le_of_lt hN_pos)
      rw [inv_mul_eq_div, le_div_iff₀ hδ_pos]
      have h2 : (x : ℝ) ^ 2 * δ * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by linarith
      exact le_of_mul_le_mul_right h2 hN_pos
    have hx_le : (x : ℝ) ≤ Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have := Real.sqrt_le_sqrt hx2_le
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    rw [hM_def]
    exact Nat.le_floor hx_le
  have hu_le_M : u ≤ M :=
    factor_le_M u (sqfreePart a) (sqfreePart b) (sqfreePart c)
      (by rw [hsa, hsb, hsc]; ring) hsa_hi hsb_hi hsc_lo
  have hw_le_M : w ≤ M :=
    factor_le_M w (sqfreePart a) (sqfreePart c) (sqfreePart b)
      (by rw [hsa, hsb, hsc]; ring) hsa_hi hsc_hi hsb_lo
  have hsa_ω : ((sqfreePart a).primeFactors.card : ℝ) ≤ (5 / 4 : ℝ) * primeInvSum N := by
    have hsub := (sqRootPart_sq_mul_sqfreePart ha0).2.2.1
    have hcard : (sqfreePart a).primeFactors.card ≤ a.primeFactors.card :=
      Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast hcard) haω
  have haB4 : a ∈ badBalanced N K M :=
    mem_badBalanced.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, haK, hsa_ω,
      u, Finset.mem_Icc.mpr ⟨hu_pos, hu_le_M⟩,
      w, Finset.mem_Icc.mpr ⟨hw_pos, hw_le_M⟩, hu_sf, hw_sf, huw_cop, hsa⟩
  unfold goodSet at haA
  exact (Finset.mem_sdiff.mp haA).2 (Finset.mem_union_right _ haB4)

/-- For every `ε > 0`, eventually in `N` there exists `A ⊆ [1, N]` with no 3-element square
product and `|A| ≥ (1 - ε) N`. -/
lemma exists_good_subset_of_eps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = 3 → ¬ IsSquare (∏ n ∈ S, n)) ∧
      (1 - ε) * (N : ℝ) ≤ (A.card : ℝ) := by
  set ε' : ℝ := min ε (1 / 2) with hε'_def
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  set η : ℝ := ε' / 4 with hη_def
  have hη_pos : 0 < η := by positivity
  set K : ℕ := max 2 ⌈4 / ε'⌉₊ with hK_def
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_ge1 : 1 ≤ K := le_trans (by norm_num) hK_ge2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK_ge1)
  have hK_inv : 1 / (K : ℝ) ≤ ε' / 4 := by
    have h4 : 4 / ε' ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    rw [div_le_iff₀ hK_pos]
    have h4' : 4 ≤ (K : ℝ) * ε' := (div_le_iff₀ hε'_pos).mp h4
    linarith
  set δ : ℝ := η / (K : ℝ) ^ 2 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
      nlinarith
    have hη_le : η ≤ 1 := by linarith
    rw [hδ_def, div_le_iff₀ (by positivity)]
    linarith
  have h_inv_sqrt_ge2 : (2 : ℝ) ≤ Real.sqrt δ⁻¹ := by
    have h4 : (4 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ_pos]
      linarith
    have := Real.sqrt_le_sqrt h4
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using this
  have hS_large : ∀ᶠ N : ℕ in atTop, 192 / ε' ≤ primeInvSum N :=
    (tendsto_atTop.mp tendsto_primeInvSum_atTop) (192 / ε')
  set C : ℝ := 64 * (K : ℝ) * δ⁻¹ with hC_def
  have hC_pos : 0 < C := by positivity
  have hR_small : ∀ᶠ N : ℕ in atTop,
      Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N) / (Real.log (N : ℝ)) ^ 2 ≤
        ε' / (4 * C) := by
    have hpos : 0 < ε' / (4 * C) := by positivity
    exact ((tendsto_order.mp tendsto_exp_primeInvSum_div_log_sq).2 (ε' / (4 * C)) hpos).mono
      (fun _ h => le_of_lt h)
  have hN_large : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ δ⁻¹ ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 16 ⌈δ⁻¹⌉₊)] with N hN
    refine ⟨le_trans (le_max_left _ _) hN, ?_⟩
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  filter_upwards [hS_large, hR_small, hN_large] with N hS hR ⟨hN16, hNδ⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (by norm_num) hN16
    exact_mod_cast this
  have hS_pos : 0 < primeInvSum N := lt_of_lt_of_le (by positivity) hS
  set M : ℕ := ⌊Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ)⌋₊ with hM_def
  have hsqrtN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have := Real.sqrt_le_sqrt h16
    simpa [show (16 : ℝ) = 4 ^ 2 by norm_num] using this
  have hM_ge_sqrtN : Real.sqrt (N : ℝ) ≤ (M : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) + 1 ≤ Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ) := by nlinarith
    have h2 : Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ))
      linarith
    linarith
  have hM_ge4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ (M : ℝ) := le_trans hsqrtN_ge4 hM_ge_sqrtN
    exact_mod_cast this
  have hM_le_real : (M : ℝ) ≤ Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ) :=
    Nat.floor_le (by positivity)
  have hM_le_N : M ≤ N := by
    have hsq : Real.sqrt δ⁻¹ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNδ
    have hprod : Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      calc Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ)
          ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
    have : (M : ℝ) ≤ (N : ℝ) := le_trans hM_le_real hprod
    exact_mod_cast this
  refine ⟨goodSet N K M η, Finset.sdiff_subset,
    goodSet_no_square_triple hN_pos hK_pos hδ_def hδ_pos hM_def, ?_⟩
  let B₁ : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) < η * (N : ℝ))
  let B₂ : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => K < sqRootPart n)
  let B₃ : Finset ℕ := (Finset.Icc 1 N).filter
    (fun n : ℕ => (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ))
  let B₄ : Finset ℕ := badBalanced N K M
  have hB1 : (B₁.card : ℝ) ≤ ε' / 4 * (N : ℝ) := by
    simpa [hη_def] using card_filter_lt_le N (le_of_lt hη_pos)
  have hB2 : (B₂.card : ℝ) ≤ ε' / 4 * (N : ℝ) := by
    calc (B₂.card : ℝ) ≤ (N : ℝ) / (K : ℝ) := card_filter_sqRootPart_gt_le N hK_ge1
      _ = (1 / (K : ℝ)) * (N : ℝ) := by ring
      _ ≤ (ε' / 4) * (N : ℝ) := mul_le_mul_of_nonneg_right hK_inv (le_of_lt hN_pos)
  have hB3 : (B₃.card : ℝ) ≤ ε' / 4 * (N : ℝ) := by
    have h1 := card_filter_omega_gt_le N hS_pos
    have h2 : 48 / primeInvSum N ≤ ε' / 4 := by
      rw [div_le_iff₀ hS_pos]
      have h3 : 192 ≤ primeInvSum N * ε' := (div_le_iff₀ hε'_pos).mp hS
      linarith
    calc (B₃.card : ℝ) ≤ 48 * (N : ℝ) / primeInvSum N := h1
      _ = (48 / primeInvSum N) * (N : ℝ) := by ring
      _ ≤ (ε' / 4) * (N : ℝ) := mul_le_mul_of_nonneg_right h2 (le_of_lt hN_pos)
  have hB4 : (B₄.card : ℝ) ≤ ε' / 4 * (N : ℝ) := by
    have h1 := card_bad_balanced_le (K := K) hM_ge4 hM_le_N
    have hM2 : (M : ℝ) ^ 2 ≤ δ⁻¹ * (N : ℝ) := by
      have hsq : (M : ℝ) ^ 2 ≤ (Real.sqrt δ⁻¹ * Real.sqrt (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_real 2
      calc (M : ℝ) ^ 2 ≤ (Real.sqrt δ⁻¹) ^ 2 * (Real.sqrt (N : ℝ)) ^ 2 := by
            simpa [mul_pow] using hsq
        _ = δ⁻¹ * (N : ℝ) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hN_pos)]
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 16) hN16))
    have hlogM_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have := Real.log_le_log hsq_pos hM_ge_sqrtN
      rwa [Real.log_sqrt (le_of_lt hN_pos), div_eq_inv_mul,
        show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num] at this
    have hlogM_sq : (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 := by
      nlinarith
    have hdiv_le : 16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 ≤
        64 * δ⁻¹ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hden1 : 0 < (Real.log (M : ℝ)) ^ 2 := by nlinarith
      have hden2 : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hstep : 16 * (M : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤
          16 * (δ⁻¹ * (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num))
          (sq_nonneg _)
      have hstep2 : 16 * (δ⁻¹ * (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
          64 * δ⁻¹ * (N : ℝ) * (Real.log (M : ℝ)) ^ 2 := by
        calc 16 * (δ⁻¹ * (N : ℝ)) * (Real.log (N : ℝ)) ^ 2
            = 64 * δ⁻¹ * (N : ℝ) * ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by ring
          _ ≤ 64 * δ⁻¹ * (N : ℝ) * (Real.log (M : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hlogM_sq (by positivity)
      exact le_trans hstep hstep2
    calc (B₄.card : ℝ)
        ≤ (K : ℝ) * (16 * (M : ℝ) ^ 2 / (Real.log (M : ℝ)) ^ 2 *
            Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N)) := h1
      _ ≤ (K : ℝ) * (64 * δ⁻¹ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
            Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N)) := by
          gcongr
      _ = C * (Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N) /
            (Real.log (N : ℝ)) ^ 2) * (N : ℝ) := by
          rw [hC_def]; ring
      _ ≤ C * (ε' / (4 * C)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (le_of_lt hC_pos))
            (le_of_lt hN_pos)
      _ = ε' / 4 * (N : ℝ) := by
          field_simp [ne_of_gt hC_pos]
  have hcard_union : ((B₁ ∪ B₂ ∪ B₃ ∪ B₄).card : ℝ) ≤
      (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) + (B₄.card : ℝ) := by
    have h12 : (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card ≤ B₁.card + B₂.card + B₃.card + B₄.card := by
      have h1 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
      have h2 := Finset.card_union_le (B₁ ∪ B₂) B₃
      have h3 := Finset.card_union_le B₁ B₂
      omega
    exact_mod_cast h12
  have hA_card : (N : ℝ) - ((B₁ ∪ B₂ ∪ B₃ ∪ B₄).card : ℝ) ≤ ((goodSet N K M η).card : ℝ) := by
    have hsdiff : (goodSet N K M η).card + (Finset.Icc 1 N ∩ (B₁ ∪ B₂ ∪ B₃ ∪ B₄)).card =
        (Finset.Icc 1 N).card :=
      Finset.card_sdiff_add_card_inter (Finset.Icc 1 N) (B₁ ∪ B₂ ∪ B₃ ∪ B₄)
    have hinter : (Finset.Icc 1 N ∩ (B₁ ∪ B₂ ∪ B₃ ∪ B₄)).card ≤ (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hnat : N ≤ (goodSet N K M η).card + (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card := by
      have hIcc : (Finset.Icc 1 N).card = N := by simp
      calc N = (Finset.Icc 1 N).card := hIcc.symm
        _ = (goodSet N K M η).card + (Finset.Icc 1 N ∩ (B₁ ∪ B₂ ∪ B₃ ∪ B₄)).card := hsdiff.symm
        _ ≤ (goodSet N K M η).card + (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card := Nat.add_le_add_left hinter _
    have hreal : (N : ℝ) ≤ ((goodSet N K M η).card : ℝ) + ((B₁ ∪ B₂ ∪ B₃ ∪ B₄).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hε'_bound : (1 - ε) * (N : ℝ) ≤ (1 - ε') * (N : ℝ) := by
    have : 1 - ε ≤ 1 - ε' := by linarith
    exact mul_le_mul_of_nonneg_right this (le_of_lt hN_pos)
  linarith

/-- Erdős Problem 121 (`variants.three`): `F 3 N ~ N`. -/
theorem erdos_121_variants_three :
    (fun N : ℕ => (Erdos121.F 3 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun N hN => Nat.cast_ne_zero.mpr (ne_of_gt hN))]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := exists_good_subset_of_eps (ε := ε / 2) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hFle : (Erdos121.F 3 N : ℝ) ≤ (N : ℝ) := by exact_mod_cast F_le_self (by norm_num) N
  have hFge : (1 - ε / 2) * (N : ℝ) ≤ (Erdos121.F 3 N : ℝ) :=
    le_trans hAcard (by exact_mod_cast le_F_of_exists hAsub hAfree)
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  have hdiv_le : (Erdos121.F 3 N : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr hFle
  have hdiv_ge : 1 - ε / 2 ≤ (Erdos121.F 3 N : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hN_pos).mpr hFge
  constructor <;> linarith

end Erdos121Three
