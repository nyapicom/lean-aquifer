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
  sorry

/-- Turán's second-moment variance bound: `∑_{n=1}^N (ω(n) - S(N))^2 ≤ 3 N S(N)`. -/
lemma turan_variance_bound (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - primeInvSum N) ^ 2 ≤
      3 * (N : ℝ) * primeInvSum N := by
  sorry

/-- By Chebyshev's inequality and Turán's variance bound, at most `48 N / S(N)` integers
`n ∈ [1, N]` have `ω(n) > (5 / 4) S(N)`. -/
lemma card_filter_omega_gt_le (N : ℕ) (hS : 0 < primeInvSum N) :
    (((Finset.Icc 1 N).filter
      (fun n => (5 / 4 : ℝ) * primeInvSum N < (n.primeFactors.card : ℝ))).card : ℝ) ≤
      48 * (N : ℝ) / primeInvSum N := by
  sorry

/-- Elementary Chebyshev–Euler upper bound on the half-weighted squarefree sum:
`∑_{u ≤ M, sqfree} (1/2)^ω(u) ≤ 4 M / log M * exp((1/2) S(M))` for `M ≥ 4`. -/
lemma sum_squarefree_half_pow_omega_le {M : ℕ} (hM : 4 ≤ M) :
    ∑ u ∈ (Finset.Icc 1 M).filter Squarefree, ((1 / 2 : ℝ) ^ u.primeFactors.card) ≤
      4 * (M : ℝ) / Real.log (M : ℝ) * Real.exp ((1 / 2 : ℝ) * primeInvSum M) := by
  sorry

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
  sorry

/-- Since `S(N) ≤ log log N + 6` and `1 + (5/4) log 2 < 15/8 < 2`, the Rankin factor
`exp((1 + (5/4) log 2) S(N)) / (log N)^2` tends to `0`. -/
lemma tendsto_exp_primeInvSum_div_log_sq :
    Tendsto (fun N : ℕ =>
      Real.exp ((1 + (5 / 4 : ℝ) * Real.log 2) * primeInvSum N) / (Real.log (N : ℝ)) ^ 2)
      atTop (nhds 0) := by
  sorry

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
