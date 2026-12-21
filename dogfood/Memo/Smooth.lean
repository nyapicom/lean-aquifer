/-
Memo entries on smooth numbers and small primes (Aquifer dogfooding, 2026-12).
From the proof of Erdős 53 `variants.upper` (dogfood/Erdos53Upper.lean): boxes of smooth numbers
`∏ q ^ e q` (exact size by unique factorization, bounds, closure under products of subsets) and
`E` primes below `E ^ 2` from Chebyshev's bound. Apache-2.0.
-/
import Mathlib

open Finset

namespace AquiferMemo

/-- The box of `B`-smooth numbers `∏_{q ∈ B} q ^ e q` with every exponent `e q < E`. Use it to build
a large set of integers whose products of subsets stay in a small set (multiplicatively
structured sets, sum-product constructions, Erdős–Szemerédi). -/
def boxProd (B : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : B => range E).image fun e => ∏ q : B, (q : ℕ) ^ e q

/-- `n ^ 2 ≤ 2 ^ n` for `n ≥ 4` (Mathlib only has a private variant in `Ackermann`). -/
lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    nlinarith

/-- For `E ≥ 4` there are at least `E` primes up to `E ^ 2` (`π(E²) ≥ E`, from Chebyshev's lower
bound `Chebyshev.pi_ge_of_four_le`). Use it to pick many small primes. -/
lemma le_primeCounting_sq {E : ℕ} (hE : 4 ≤ E) : E ≤ (E ^ 2).primeCounting := by
  have h4 : 4 ≤ E ^ 2 := le_trans hE (Nat.le_self_pow two_ne_zero E)
  have hpi := Chebyshev.pi_ge_of_four_le h4
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hlog : 0 < Real.log ((E ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < E ^ 2))
  have hle : Real.log ((E ^ 2 : ℕ) : ℝ) ≤ E * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast sq_le_two_pow hE)
  have : (E : ℝ) ≤ ((E ^ 2 : ℕ) : ℝ) * Real.log 2 / Real.log ((E ^ 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlog]
    calc (E : ℝ) * Real.log ((E ^ 2 : ℕ) : ℝ) ≤ E * (E * Real.log 2) :=
          mul_le_mul_of_nonneg_left hle hE0.le
      _ = ((E ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
  exact_mod_cast this.trans hpi

/-- For all large `E` there are `E` distinct primes, each at most `E ^ 2` (a set of `E` small
primes, from Chebyshev's lower bound on the prime counting function). -/
lemma exists_primes_le_sq :
    ∃ E₀ : ℕ, ∀ E ≥ E₀, ∃ B : Finset ℕ, B.card = E ∧ ∀ p ∈ B, p.Prime ∧ p ≤ E ^ 2 := by
  refine ⟨4, fun E hE => ?_⟩
  obtain ⟨B, hBs, hBc⟩ := Finset.exists_subset_card_eq
    (le_primeCounting_sq hE |>.trans_eq (Nat.primesLE_card_eq_primeCounting _).symm)
  exact ⟨B, hBc, fun p hp => (Nat.mem_primesLE.1 (hBs hp)).symm⟩

/-- Membership in a box of smooth numbers: `a = ∏ q^(e q)` for some exponents `e q < E`. -/
lemma mem_boxProd {B : Finset ℕ} {E a : ℕ} :
    a ∈ boxProd B E ↔ ∃ e : B → ℕ, (∀ q, e q < E) ∧ ∏ q : B, (q : ℕ) ^ e q = a := by
  simp [boxProd, Fintype.mem_piFinset]

/-- Over a set of primes `B`, the exponent of `q ∈ B` in `∏ q' : B, q' ^ e q'` is `e q`. -/
lemma factorization_prod_pow_primes {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (e : B → ℕ)
    (q : B) : (∏ q' : B, (q' : ℕ) ^ e q').factorization q = e q := by
  rw [Nat.factorization_prod fun q' _ => pow_ne_zero _ (hB _ q'.2).ne_zero,
    Finset.sum_apply', Finset.sum_eq_single q]
  · simp [(hB _ q.2).factorization_pow]
  · intro b _ hb
    simp [(hB _ b.2).factorization_pow, Subtype.coe_injective.ne hb]
  · simp

/-- A box of smooth numbers over a set of primes `B` with exponents `< E` has exactly
`E ^ |B|` elements (unique factorization). -/
lemma card_boxProd {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (E : ℕ) :
    (boxProd B E).card = E ^ B.card := by
  rw [boxProd, card_image_of_injective, Fintype.card_piFinset]
  · simp
  · intro e e' h
    funext q
    have := congrArg (fun n => n.factorization q) h
    simp only at this
    rwa [factorization_prod_pow_primes hB, factorization_prod_pow_primes hB] at this

/-- Elements of a box of smooth numbers over primes `≤ M` with exponents `< E` lie in
`[1, M ^ (|B| E)]`. -/
lemma mem_boxProd_bounds {B : Finset ℕ} {M E a : ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ M)
    (ha : a ∈ boxProd B E) : 1 ≤ a ∧ a ≤ M ^ (B.card * E) := by
  obtain ⟨e, he, rfl⟩ := mem_boxProd.1 ha
  refine ⟨Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2
    fun q _ => pow_ne_zero _ (hB _ q.2).1.ne_zero), ?_⟩
  calc ∏ q : B, (q : ℕ) ^ e q ≤ ∏ _q : B, M ^ E := by
        refine Finset.prod_le_prod fun q _ => ?_
        have hq := hB _ q.2
        calc (q : ℕ) ^ e q ≤ M ^ e q := Nat.pow_le_pow_left hq.2 _
          _ ≤ M ^ E := Nat.pow_le_pow_right (hq.1.pos.trans_le hq.2) (he q).le
    _ = M ^ (B.card * E) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_comm]

/-- The product of a set `S` of at most `k` elements of the box with exponents `< E` lies in the
box with exponents `< k E + 1`. -/
lemma prod_mem_boxProd {B S : Finset ℕ} {E k : ℕ} (hS : S ⊆ boxProd B E) (hk : S.card ≤ k) :
    ∏ a ∈ S, a ∈ boxProd B (k * E + 1) := by
  have key : ∀ T ⊆ boxProd B E, ∃ e : B → ℕ, (∀ q, e q ≤ T.card * (E - 1)) ∧
      ∏ q : B, (q : ℕ) ^ e q = ∏ a ∈ T, a := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ => by simp, by simp⟩
    | insert a T haT ih =>
      intro hT
      obtain ⟨e, he, hprod⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨ea, hea, rfl⟩ := mem_boxProd.1 (hT (Finset.mem_insert_self _ _))
      refine ⟨ea + e, fun q => ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haT, add_mul, one_mul]
        have := hea q; have := he q
        simp only [Pi.add_apply]; omega
      · rw [Finset.prod_insert haT, ← hprod, ← Finset.prod_mul_distrib]
        simp [pow_add]
  obtain ⟨e, he, hprod⟩ := key S hS
  refine mem_boxProd.2 ⟨e, fun q => ?_, hprod⟩
  have h1 := he q
  have h2 : S.card * (E - 1) ≤ k * E := Nat.mul_le_mul hk (Nat.sub_le _ _)
  omega

/-! ### Pairwise-sum prime-valuation halving and Erdős–Turán bound -/

/-- For any finite set `A : Finset ℕ`, the product of `a + b` over `A.offDiag` is nonzero
because distinct natural numbers have positive sum. Use with `Nat.primeFactors_mono` or
factorization lemmas requiring a nonzero product of pairwise sums. -/
lemma offDiag_sum_prod_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  rintro ⟨a, b⟩ hab
  rcases Finset.mem_offDiag.1 hab with ⟨_, _, hab⟩
  dsimp only
  omega

/-- If `a` has strictly smaller `p`-adic valuation than `b` (`a, b ≠ 0`), then `a + b` has
`p`-adic valuation at most that of `a`. Use when bounding `v_p(a + b)` via `lt_trichotomy`
on `a.factorization p` and `b.factorization p`. -/
lemma factorization_add_le_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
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
`v_p(a + b) ≤ min (v_p(a)) (v_p(b))` for all `a, b ∈ T`. Use in halving arguments to control
prime valuations of pairwise sums. -/
lemma exists_subset_factorization_add_le_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization p ≤ min (a.factorization p) (b.factorization p) := by
  classical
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
`v_2(a + b) ≤ min (v_2(a)) (v_2(b)) + 1` for all `a, b ∈ T`. Use alongside
`exists_subset_factorization_add_le_odd` when filtering sets by `2`-adic valuation. -/
lemma exists_subset_factorization_add_le_two
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≠ 0) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T,
        (a + b).factorization 2 ≤ min (a.factorization 2) (b.factorization 2) + 1 := by
  classical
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
`a, b ∈ T` and `p ∈ P`, `v_p(a + b) ≤ min (v_p(a)) (v_p(b)) + (if p = 2 then 1 else 0)`.
Use to extract a large subset whose pairwise sums have bounded prime-power factors over `P`. -/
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
sums have prime factors in `P`: `A.card ≤ 2 ^ ω(∏_{a ≠ b ∈ A} (a + b)) + 1`. Use to obtain an
`Ω(log |A|)` lower bound on the number of distinct prime factors of pairwise sums of `A`. -/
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

end AquiferMemo
