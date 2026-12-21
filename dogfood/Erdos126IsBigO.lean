/-
次: Work 節 1（`lean-worker`, `Model="flash"`）と Work 節 2（`lean-worker`, `Model="flash"`）を順に証明し、
Finish（`memo-mover` → `memo_sync.py` → `verify` → 記録・計画更新・commit）を行う。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«126»

/-!
# Erdős Problem 126 (`erdos_126.variants.IsBigO`)

Erdős and Turán (1934) proved that if $f(n)$ is the largest integer such that for every
$A \subseteq \mathbb{N}$ of size $n$ the product $\prod_{a \neq b \in A} (a + b)$ has at least
$f(n)$ distinct prime factors, then
$$
  \log n \ll f(n) \ll \frac{n}{\log n}.
$$

Proof sketch:
1. **Lower bound** (`|A| ≤ 2^|P| + 1`):
   - Every off-diagonal pair `(a, b) ∈ A.offDiag` has `a ≠ b`, so `a + b > 0` and
     `∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) ≠ 0`. Thus every `a + b` has all prime factors in `P`.
   - For each odd prime `p` and any `S ⊆ ℕ \ {0}`, splitting `S` by whether
     `(a / p ^ v_p(a)) % p ≤ p / 2` gives `T ⊆ S` with `|S| ≤ 2 |T|` and
     `v_p(a + b) ≤ min(v_p(a), v_p(b))` for all `a, b ∈ T`.
   - For `p = 2`, splitting `S` by `(a / 2 ^ v_2(a)) % 4 = 1` vs `3` gives `T ⊆ S` with
     `|S| ≤ 2 |T|` and `v_2(a + b) ≤ min(v_2(a), v_2(b)) + 1` for all `a, b ∈ T`.
   - Inducting over `p ∈ P` starting from `S = A.erase 0` yields `T ⊆ A.erase 0` with
     `|A| - 1 ≤ |S| ≤ 2^|P| |T|`. If `a < b` in `T`, then
     `a + b = ∏ p ∈ P, p ^ v_p(a + b) ≤ 2 * ∏ p ∈ P, p ^ v_p(a) ≤ 2 * a < a + b`, contradiction.
     Hence `|T| ≤ 1` and `|A| ≤ 2^|P| + 1`.
   - By maximality of `f n`, `Nat.clog 2 (n - 1) ≤ f n`, so `n - 1 ≤ 2 ^ f n`, giving
     `Real.log n ≤ (2 * Real.log 2) * f n` for `n ≥ 4`.
2. **Upper bound** (`f(n) = O(n / log n)`):
   - Taking `A = Finset.range n`, every off-diagonal pair has `0 < a + b ≤ 2 * n`, so every prime
     factor of the product lies in `(2 * n).primesLE`, yielding `f n ≤ (2 * n).primeCounting`.
   - Applying `Chebyshev.eventually_primeCounting_le` (with `ε = 1` at `x = 2 * n`) gives
     `f n ≤ 2 * (Real.log 4 + 1) * (n / Real.log n)` eventually.
-/

open Filter Finset Asymptotics
open scoped Classical

namespace Erdos126IsBigO

/- ### Section 1: Prime-valuation halving filter and `|A| ≤ 2^|P| + 1` -/

/-- For any finite set `A : Finset ℕ`, the product of `a + b` over `A.offDiag` is nonzero
because distinct natural numbers have positive sum. -/
lemma offDiag_sum_prod_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  rintro ⟨a, b⟩ hab
  rcases Finset.mem_offDiag.1 hab with ⟨_, _, hab⟩
  dsimp only
  omega

/-- If `a` has strictly smaller `p`-adic valuation than `b`, then `a + b` has `p`-adic valuation
at most that of `a`. -/
private lemma factorization_add_le_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization p < b.factorization p) :
    (a + b).factorization p ≤ a.factorization p := by
  have hab : a + b ≠ 0 := by omega
  by_contra! hgt
  have hdvd_sum : p ^ (a.factorization p + 1) ∣ a + b :=
    (hp.pow_dvd_iff_le_factorization hab).2 hgt
  have hdvd_b : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).2 h
  have hdvd_a : p ^ (a.factorization p + 1) ∣ a := (Nat.dvd_add_left hdvd_b).1 hdvd_sum
  have hle : a.factorization p + 1 ≤ a.factorization p :=
    (hp.pow_dvd_iff_le_factorization ha).1 hdvd_a
  omega

/-- For an odd prime `p` and any finite set `S` of positive natural numbers, there is a subset
`T ⊆ S` of size at least `|S| / 2` on which no pairwise sum gains extra `p`-adic valuation:
`v_p(a + b) ≤ min (v_p(a)) (v_p(b))` for all `a, b ∈ T`. -/
lemma exists_subset_factorization_add_le_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization p ≤ min (a.factorization p) (b.factorization p) := by
  let P : ℕ → Prop := fun a => (a / p ^ a.factorization p) % p ≤ p / 2
  let T₁ := S.filter P
  let T₂ := S.filter fun a => ¬ P a
  have hsum : T₁.card + T₂.card = S.card := Finset.card_filter_add_card_filter_not P
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have h_bound : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      (P a ∧ P b ∨ ¬ P a ∧ ¬ P b) →
      (a + b).factorization p ≤ min (a.factorization p) (b.factorization p) := by
    intro a b ha hb hsame
    rcases lt_trichotomy (a.factorization p) (b.factorization p) with hlt | heq | hgt
    · rw [min_eq_left hlt.le]
      exact factorization_add_le_of_lt hp ha hb hlt
    · rw [heq, min_self]
      have hab : a + b ≠ 0 := by omega
      by_contra! hgt
      have hdvd_sum : p ^ (b.factorization p + 1) ∣ a + b :=
        (hp.pow_dvd_iff_le_factorization hab).2 hgt
      set v := b.factorization p
      set a' := a / p ^ a.factorization p
      set b' := b / p ^ b.factorization p
      have ha_eq : p ^ v * a' = a := by
        simpa [v, heq, a'] using Nat.ordProj_mul_ordCompl_eq_self a p
      have hb_eq : p ^ v * b' = b := Nat.ordProj_mul_ordCompl_eq_self b p
      have hdiv_pow : p ^ v * p ∣ p ^ v * (a' + b') := by
        rw [← pow_succ, mul_add, ha_eq, hb_eq]
        exact hdvd_sum
      have hdvd' : p ∣ a' + b' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).1 hdiv_pow
      have ha_cop : p.Coprime a' := Nat.coprime_ordCompl hp ha
      have hb_cop : p.Coprime b' := Nat.coprime_ordCompl hp hb
      have ha_ndvd : ¬ p ∣ a' := hp.coprime_iff_not_dvd.1 ha_cop
      have hb_ndvd : ¬ p ∣ b' := hp.coprime_iff_not_dvd.1 hb_cop
      have ha_mod_pos : 0 < a' % p := Nat.pos_of_ne_zero fun h => ha_ndvd (Nat.dvd_of_mod_eq_zero h)
      have hb_mod_pos : 0 < b' % p := Nat.pos_of_ne_zero fun h => hb_ndvd (Nat.dvd_of_mod_eq_zero h)
      have ha_mod_lt : a' % p < p := Nat.mod_lt _ hp.pos
      have hb_mod_lt : b' % p < p := Nat.mod_lt _ hp.pos
      have hmod_zero : (a' % p + b' % p) % p = 0 := by
        rw [← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hdvd'
      rcases hsame with ⟨hPa, hPb⟩ | ⟨hPa, hPb⟩
      · have hPa' : a' % p ≤ p / 2 := hPa
        have hPb' : b' % p ≤ p / 2 := hPb
        have hlt_p : a' % p + b' % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt_p] at hmod_zero
        omega
      · have hPa' : p / 2 < a' % p := Nat.lt_of_not_ge hPa
        have hPb' : p / 2 < b' % p := Nat.lt_of_not_ge hPb
        have hgt_p : p < a' % p + b' % p := by omega
        have hlt_2p : a' % p + b' % p < 2 * p := by omega
        have hsub : (a' % p + b' % p) % p = a' % p + b' % p - p := by
          rw [Nat.mod_eq_sub_mod hgt_p.le, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod_zero
        omega
    · rw [min_eq_right hgt.le, add_comm]
      exact factorization_add_le_of_lt hp hb ha hgt
  rcases le_total T₁.card T₂.card with h12 | h21
  · refine ⟨T₂, Finset.filter_subset _ S, by omega, fun a ha b hb => ?_⟩
    exact h_bound (hS a (Finset.mem_filter.1 ha).1) (hS b (Finset.mem_filter.1 hb).1)
      (Or.inr ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩)
  · refine ⟨T₁, Finset.filter_subset _ S, by omega, fun a ha b hb => ?_⟩
    exact h_bound (hS a (Finset.mem_filter.1 ha).1) (hS b (Finset.mem_filter.1 hb).1)
      (Or.inl ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩)

/-- For `p = 2` and any finite set `S` of positive natural numbers, there is a subset
`T ⊆ S` of size at least `|S| / 2` on which every pairwise sum gains at most one factor of `2`:
`v_2(a + b) ≤ min (v_2(a)) (v_2(b)) + 1` for all `a, b ∈ T`. -/
lemma exists_subset_factorization_add_le_two
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization 2 ≤ min (a.factorization 2) (b.factorization 2) + 1 := by
  let P : ℕ → Prop := fun a => (a / 2 ^ a.factorization 2) % 4 = 1
  let T₁ := S.filter P
  let T₂ := S.filter fun a => ¬ P a
  have hsum : T₁.card + T₂.card = S.card := Finset.card_filter_add_card_filter_not P
  have h_bound : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 →
      (P a ∧ P b ∨ ¬ P a ∧ ¬ P b) →
      (a + b).factorization 2 ≤ min (a.factorization 2) (b.factorization 2) + 1 := by
    intro a b ha hb hsame
    rcases lt_trichotomy (a.factorization 2) (b.factorization 2) with hlt | heq | hgt
    · rw [min_eq_left hlt.le]
      exact (factorization_add_le_of_lt Nat.prime_two ha hb hlt).trans (Nat.le_succ _)
    · rw [heq, min_self]
      have hab : a + b ≠ 0 := by omega
      by_contra! hgt
      have hdvd_sum : 2 ^ (b.factorization 2 + 2) ∣ a + b :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hab).2 hgt
      set v := b.factorization 2
      set a' := a / 2 ^ a.factorization 2
      set b' := b / 2 ^ b.factorization 2
      have ha_eq : 2 ^ v * a' = a := by
        simpa [v, heq, a'] using Nat.ordProj_mul_ordCompl_eq_self a 2
      have hb_eq : 2 ^ v * b' = b := Nat.ordProj_mul_ordCompl_eq_self b 2
      have hdiv_pow : 2 ^ v * 4 ∣ 2 ^ v * (a' + b') := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4, ← pow_add, mul_add, ha_eq, hb_eq]
        exact hdvd_sum
      have hdvd' : 4 ∣ a' + b' := (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) v)).1 hdiv_pow
      have hmod_zero : (a' + b') % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd'
      have ha_odd : a' % 2 = 1 := by
        have hndvd : ¬ 2 ∣ a' :=
          Nat.prime_two.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl Nat.prime_two ha)
        omega
      have hb_odd : b' % 2 = 1 := by
        have hndvd : ¬ 2 ∣ b' :=
          Nat.prime_two.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl Nat.prime_two hb)
        omega
      rcases hsame with ⟨hPa, hPb⟩ | ⟨hPa, hPb⟩
      · have hPa' : a' % 4 = 1 := hPa
        have hPb' : b' % 4 = 1 := hPb
        omega
      · have hPa' : a' % 4 ≠ 1 := hPa
        have hPb' : b' % 4 ≠ 1 := hPb
        omega
    · rw [min_eq_right hgt.le, add_comm]
      exact (factorization_add_le_of_lt Nat.prime_two hb ha hgt).trans (Nat.le_succ _)
  rcases le_total T₁.card T₂.card with h12 | h21
  · refine ⟨T₂, Finset.filter_subset _ S, by omega, fun a ha b hb => ?_⟩
    exact h_bound (hS a (Finset.mem_filter.1 ha).1) (hS b (Finset.mem_filter.1 hb).1)
      (Or.inr ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩)
  · refine ⟨T₁, Finset.filter_subset _ S, by omega, fun a ha b hb => ?_⟩
    exact h_bound (hS a (Finset.mem_filter.1 ha).1) (hS b (Finset.mem_filter.1 hb).1)
      (Or.inl ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩)

/-- Iterated prime-valuation halving filter: for any finite set `P` of primes and any finite set
`S` of positive natural numbers, there is `T ⊆ S` with `|S| ≤ 2^|P| * |T|` such that for all
`a, b ∈ T` and `p ∈ P`, `v_p(a + b) ≤ min (v_p(a)) (v_p(b)) + (if p = 2 then 1 else 0)`. -/
lemma exists_subset_factorization_add_le_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 ^ P.card * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ P,
        (a + b).factorization p ≤
          min (a.factorization p) (b.factorization p) + if p = 2 then 1 else 0 := by
  induction P using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨S, Subset.rfl, by simp, fun a _ b _ p hp => by simp at hp⟩
  | @insert p P hpP ih =>
    have hP_sub : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨T₁, hT₁S, hcard₁, hfac₁⟩ := ih hP_sub S hS
    have hT₁_ne : ∀ a ∈ T₁, a ≠ 0 := fun a ha => hS a (hT₁S ha)
    have hstep : ∃ T ⊆ T₁, T₁.card ≤ 2 * T.card ∧
        ∀ a ∈ T, ∀ b ∈ T,
          (a + b).factorization p ≤
            min (a.factorization p) (b.factorization p) + if p = 2 then 1 else 0 := by
      by_cases hp2 : p = 2
      · subst hp2
        simpa using exists_subset_factorization_add_le_two T₁ hT₁_ne
      · obtain ⟨T, hTT₁, hcard, hfac⟩ :=
          exists_subset_factorization_add_le_odd (hP p (Finset.mem_insert_self p P)) hp2 T₁ hT₁_ne
        refine ⟨T, hTT₁, hcard, fun a ha b hb => ?_⟩
        simpa [hp2] using hfac a ha b hb
    obtain ⟨T, hTT₁, hcard₂, hfac₂⟩ := hstep
    refine ⟨T, hTT₁.trans hT₁S, ?_, fun a ha b hb q hq => ?_⟩
    · rw [Finset.card_insert_of_notMem hpP, pow_succ']
      calc
        S.card ≤ 2 ^ P.card * T₁.card := hcard₁
        _ ≤ 2 ^ P.card * (2 * T.card) := Nat.mul_le_mul_left _ hcard₂
        _ = 2 * 2 ^ P.card * T.card := by ring
    · rcases Finset.mem_insert.1 hq with rfl | hqP
      · exact hfac₂ a ha b hb
      · exact hfac₁ a (hTT₁ ha) b (hTT₁ hb) q hqP

/-- Erdős–Turán (1934) exponential bound on the size of a set of natural numbers whose pairwise
sums have prime factors in `P`: `A.card ≤ 2 ^ ω(∏_{a ≠ b ∈ A} (a + b)) + 1`. -/
lemma card_le_two_pow_primeFactors_offDiag_sum_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  set S := A.erase 0
  set P := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  have hS : ∀ a ∈ S, a ≠ 0 := fun a ha => (Finset.mem_erase.1 ha).1
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨T, hTS, hcard, hfac⟩ := exists_subset_factorization_add_le_primes P hP S hS
  have hT_card : T.card ≤ 1 := by
    by_contra! hT_gt
    obtain ⟨a, haT, b, hbT, hab_ne⟩ := Finset.one_lt_card.1 hT_gt
    have haS : a ∈ S := hTS haT
    have hbS : b ∈ S := hTS hbT
    have ha_ne : a ≠ 0 := hS a haS
    have hb_ne : b ≠ 0 := hS b hbS
    have hwlog : ∀ {x y : ℕ}, x ∈ T → y ∈ T → x < y → False := by
      intro x y hxT hyT hxy
      have hx_ne : x ≠ 0 := hS x (hTS hxT)
      have hxy_ne : x + y ≠ 0 := by omega
      have hxy_off : (x, y) ∈ A.offDiag :=
        Finset.mem_offDiag.2 ⟨Finset.erase_subset 0 A (hTS hxT),
          Finset.erase_subset 0 A (hTS hyT), hxy.ne⟩
      have hdvd_prod : x + y ∣ ∏ ⟨u, v⟩ ∈ A.offDiag, (u + v) :=
        Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) hxy_off
      have hpf_sub : (x + y).primeFactors ⊆ P :=
        Nat.primeFactors_mono hdvd_prod (offDiag_sum_prod_ne_zero A)
      have hxy_eq : x + y = ∏ p ∈ (x + y).primeFactors, p ^ (x + y).factorization p := by
        have h := Nat.prod_factorization_pow_eq_self hxy_ne
        simpa [Finsupp.prod, Nat.support_factorization] using h.symm
      have hle_prod1 : x + y ≤ ∏ p ∈ P, p ^ (x + y).factorization p := by
        conv_lhs => rw [hxy_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun p hp _ =>
          Nat.one_le_pow _ _ (hP p hp).pos
      have hle_prod2 : ∏ p ∈ P, p ^ (x + y).factorization p ≤
          ∏ p ∈ P, p ^ (x.factorization p + if p = 2 then 1 else 0) := by
        refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (hP p hp).pos ?_
        exact (hfac x hxT y hyT p hp).trans (Nat.add_le_add_right (min_le_left _ _) _)
      have hprod_split :
          (∏ p ∈ P, p ^ (x.factorization p + if p = 2 then 1 else 0)) =
            (∏ p ∈ P, p ^ x.factorization p) * (∏ p ∈ P, p ^ (if p = 2 then 1 else 0)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => pow_add _ _ _
      have hle_x : ∏ p ∈ P, p ^ x.factorization p ≤ x := by
        have hx_eq : ∏ p ∈ x.primeFactors, p ^ x.factorization p = x := by
          simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hx_ne
        have hsplit : ∏ p ∈ P, p ^ x.factorization p =
            ∏ p ∈ P ∩ x.primeFactors, p ^ x.factorization p := by
          rw [← Finset.prod_sdiff (Finset.inter_subset_left : P ∩ x.primeFactors ⊆ P)]
          have hrest : ∏ p ∈ P \ (P ∩ x.primeFactors), p ^ x.factorization p = 1 :=
            Finset.prod_eq_one fun p hp => by
              have hnot : p ∉ x.primeFactors := fun hmem =>
                (Finset.mem_sdiff.1 hp).2 (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hp).1, hmem⟩)
              rw [← Nat.support_factorization] at hnot
              simp [Finsupp.notMem_support_iff.1 hnot]
          rw [hrest, one_mul]
        rw [hsplit]
        conv_rhs => rw [← hx_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      have hle_two : ∏ p ∈ P, p ^ (if p = 2 then 1 else 0) ≤ 2 := by
        by_cases h2 : 2 ∈ P
        · rw [← Finset.mul_prod_erase P (fun p => p ^ (if p = 2 then 1 else 0)) h2]
          have hrest : ∏ p ∈ P.erase 2, p ^ (if p = 2 then 1 else 0) = 1 :=
            Finset.prod_eq_one fun p hp => by
              have hp2 : p ≠ 2 := (Finset.mem_erase.1 hp).1
              simp [hp2]
          rw [hrest]
          simp
        · have hrest : ∏ p ∈ P, p ^ (if p = 2 then 1 else 0) = 1 :=
            Finset.prod_eq_one fun p hp => by
              have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
              simp [hp2]
          omega
      have hfinal : x + y ≤ x * 2 := hle_prod1.trans (hle_prod2.trans (by
        rw [hprod_split]
        exact Nat.mul_le_mul hle_x hle_two))
      omega
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact hwlog haT hbT hlt
    · exact hwlog hbT haT hgt
  have hS_le : S.card ≤ 2 ^ P.card := by
    calc
      S.card ≤ 2 ^ P.card * T.card := hcard
      _ ≤ 2 ^ P.card * 1 := Nat.mul_le_mul_left _ hT_card
      _ = 2 ^ P.card := mul_one _
  have hA_le : A.card ≤ S.card + 1 := by
    by_cases h0 : 0 ∈ A
    · have hS_card : S.card + 1 = A.card := Finset.card_erase_add_one h0
      omega
    · have hS_eq : S = A := Finset.erase_eq_self.2 h0
      rw [hS_eq]
      omega
  omega

/- ### Section 2: Asymptotic bounds and main theorem -/

/-- For every `n`, the maximal guaranteed number of distinct prime factors `f n` satisfies
`Nat.clog 2 (n - 1) ≤ f n`. -/
lemma clog_pred_le_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ f n := by
  refine (hf n).2 fun A hA => ?_
  rw [Nat.clog_le_iff_le_pow (by norm_num), ← hA]
  convert Nat.sub_le_of_le_add (card_le_two_pow_primeFactors_offDiag_sum_add_one A)

/-- Lower bound: `Real.log n =O[atTop] (f n : ℝ)`. -/
lemma log_isBigO_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.log 2, Filter.eventually_atTop.2 ⟨4, fun n hn => ?_⟩⟩
  have hclog : Nat.clog 2 (n - 1) ≤ f n := clog_pred_le_of_isMaximalAddFactorsCard hf n
  have hpow : n - 1 ≤ 2 ^ f n := (Nat.clog_le_iff_le_pow (by norm_num)).1 hclog
  have hf_pos : 1 ≤ f n := by
    by_contra! hf0
    have hfz : f n = 0 := by omega
    rw [hfz, pow_zero] at hpow
    omega
  have hn_le : n ≤ 2 ^ (f n + 1) := by
    rw [pow_succ']
    omega
  have hn_le_real : (n : ℝ) ≤ (2 : ℝ) ^ (f n + 1) := by exact_mod_cast hn_le
  have hlog_le : Real.log n ≤ Real.log ((2 : ℝ) ^ (f n + 1)) :=
    Real.log_le_log (by positivity) hn_le_real
  rw [Real.log_pow] at hlog_le
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfn_ge : (1 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hf_pos
  have hbound : Real.log n ≤ 2 * Real.log 2 * (f n : ℝ) := by
    calc
      Real.log n ≤ ((f n + 1 : ℕ) : ℝ) * Real.log 2 := hlog_le
      _ = ((f n : ℝ) + 1) * Real.log 2 := by push_cast; rfl
      _ ≤ ((f n : ℝ) + (f n : ℝ)) * Real.log 2 := by gcongr
      _ = 2 * Real.log 2 * (f n : ℝ) := by ring
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by norm_cast; omega)
  rw [Real.norm_of_nonneg hlogn_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hbound

/-- Upper bound via `Finset.range n`: `f n ≤ (2 * n).primeCounting`. -/
lemma le_primeCounting_two_mul_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) (n : ℕ) :
    f n ≤ (2 * n).primeCounting := by
  have hle : f n ≤ (∏ ⟨a, b⟩ ∈ (Finset.range n).offDiag, (a + b)).primeFactors.card :=
    (hf n).1 (Finset.range n) (Finset.card_range n)
  refine hle.trans ?_
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ z ∈ (Finset.range n).offDiag, (z.1 + z.2) :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨⟨a, b⟩, hab, hpdvd⟩ := (hp_prime.prime.dvd_finsetProd_iff _).1 hp_dvd
  rcases Finset.mem_offDiag.1 hab with ⟨ha, hb, hab_ne⟩
  rw [Finset.mem_range] at ha hb
  dsimp only at hpdvd
  have hle_2n : p ≤ 2 * n := (Nat.le_of_dvd (by omega) hpdvd).trans (by omega)
  exact Nat.mem_primesLE.2 ⟨hle_2n, hp_prime⟩

/-- Upper bound: `(f n : ℝ) =O[atTop] (n : ℝ) / Real.log n`. -/
lemma isBigO_div_log_of_isMaximalAddFactorsCard {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) :
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => (n : ℝ) / Real.log n := by
  rw [Asymptotics.isBigO_iff]
  have hcheb : ∀ᶠ x : ℝ in atTop,
      (⌊x⌋₊.primeCounting : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil B, fun n hn => ?_⟩
    have hB : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hcheb_nat : ∀ᶠ n : ℕ in atTop,
      (⌊(2 * n : ℝ)⌋₊.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (2 * n : ℝ) / Real.log (2 * n : ℝ) :=
    htend.eventually hcheb
  refine ⟨2 * (Real.log 4 + 1), ?_⟩
  filter_upwards [hcheb_nat, Filter.eventually_ge_atTop 2] with n hn_cheb hn2
  rw [show (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast] at hn_cheb
  have hf_le : (f n : ℝ) ≤ ((2 * n).primeCounting : ℝ) := by
    exact_mod_cast le_primeCounting_two_mul_of_isMaximalAddFactorsCard hf n
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * n : ℝ) :=
    Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hdiv_le : (2 * (n : ℝ)) / Real.log (2 * n : ℝ) ≤ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlogn_pos hlog_le) (by norm_num)
  have hlog4_pos : 0 ≤ Real.log 4 + 1 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hbound : (f n : ℝ) ≤ 2 * (Real.log 4 + 1) * ((n : ℝ) / Real.log (n : ℝ)) := by
    calc
      (f n : ℝ) ≤ ((2 * n).primeCounting : ℝ) := hf_le
      _ ≤ (Real.log 4 + 1) * ((2 * n : ℕ) : ℝ) / Real.log ((2 * n : ℕ) : ℝ) := hn_cheb
      _ = (Real.log 4 + 1) * ((2 * (n : ℝ)) / Real.log (2 * n : ℝ)) := by
        push_cast; rw [mul_div_assoc]
      _ ≤ (Real.log 4 + 1) * (2 * ((n : ℝ) / Real.log (n : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hdiv_le hlog4_pos
      _ = 2 * (Real.log 4 + 1) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogn_pos.le)]
  exact hbound

/-- Erdős Problem 126 (`erdos_126.variants.IsBigO`, Erdős–Turán 1934):
`log n ≪ f(n) ≪ n / log n`. -/
theorem erdos_126_variants_IsBigO (f : ℕ → ℕ) (hf : Erdos126.IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
    (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n :=
  ⟨log_isBigO_of_isMaximalAddFactorsCard hf, isBigO_div_log_of_isMaximalAddFactorsCard hf⟩

end Erdos126IsBigO
