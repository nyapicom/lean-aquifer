/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/53.lean, Apache-2.0),
`Erdos53.erdos_53.variants.upper`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos53-upper.md).
次: Work の節を subagent に 1 つずつ（(a)〜(c) は済み）。(d) real_bound（L = E log E、log L ≤ 2 log E）。
-/
import FormalConjectures.ErdosProblems.«53»

/-
Proof sketch (a box of smooth numbers, in the spirit of Erdős–Szemerédi 1983, Theorem 2).
Fix E ≥ 2 and E distinct primes q₁, …, q_E ≤ E² (Chebyshev: π(E²) ≥ E for large E).
A = {∏ q_i ^ e_i : 0 ≤ e_i < E}. By unique factorization n := |A| = E ^ E.
(1) Every a ∈ A satisfies 1 ≤ a ≤ (E²) ^ (E·E). So the sums of nonempty subsets of A lie in
    [1, n · (E²)^(E·E)]: at most n · (E²)^(E·E) values.
(2) The product of a nonempty S ⊆ A is ∏ q_i ^ f_i with f_i ≤ |S| (E - 1) < n E + 1, so it lies
    in the box with exponents < nE + 1: at most (nE + 1) ^ E values.
(3) Total ≤ n (E²)^(E²) + (nE + 1)^E ≤ 2 E^(3E²), so log total ≤ log 2 + 3 E² log E.
    With L = log n = E log E ≤ E², L² / log L ≥ E² log E / 2, so c = 8 works (log L > 0 as E ≥ 2).
Given N, take E = max N E₀ 2; then N ≤ E ≤ E ^ E = n.
-/

namespace Erdos53UpperDogfood

open Finset

/-- The numbers `∏_{q ∈ B} q ^ e q` with every exponent `e q < E` (a box of `B`-smooth
numbers). -/
def boxProd (B : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : B => range E).image fun e => ∏ q : B, (q : ℕ) ^ e q

/-- `n ^ 2 ≤ 2 ^ n` for `n ≥ 4`. -/
lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    nlinarith

/-- For `E ≥ 4` there are at least `E` primes up to `E ^ 2`. -/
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

/-- For all large `E` there are `E` distinct primes, each at most `E ^ 2`
(from Chebyshev's lower bound on the prime counting function). -/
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

/-- The number of sums and products of distinct elements of `A` is at most `|A| M + |P|` when
every element of `A` lies in `[1, M]` and the product of every nonempty subset of `A` lies in
`P`. -/
lemma card_sumsAndProducts_le (A P : Finset ℤ) (M : ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) (hP : ∀ S ⊆ A, S.Nonempty → ∏ b ∈ S, b ∈ P) :
    (Erdos53.sumsAndProducts A).card ≤ A.card * M + P.card := by
  unfold Erdos53.sumsAndProducts
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ (Icc (1 : ℤ) ((A.card * M : ℕ) : ℤ)).card := card_le_card ?_
      _ = A.card * M := by rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
    intro x hx
    simp only [mem_image, mem_erase, mem_powerset] at hx
    obtain ⟨B, ⟨hBne, hBA⟩, rfl⟩ := hx
    have hB : B.Nonempty := nonempty_iff_ne_empty.2 hBne
    rw [mem_Icc]
    constructor
    · calc (1 : ℤ) ≤ B.card • (1 : ℤ) := by simpa using hB.card_pos
        _ ≤ ∑ b ∈ B, b := card_nsmul_le_sum _ _ _ fun b hb => (hA b (hBA hb)).1
    · calc ∑ b ∈ B, b ≤ B.card • (M : ℤ) := sum_le_card_nsmul _ _ _ fun b hb => (hA b (hBA hb)).2
        _ ≤ (A.card * M : ℕ) := by
          rw [nsmul_eq_mul]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hBA) (by positivity)
  · refine card_le_card fun x hx => ?_
    simp only [mem_image, mem_erase, mem_powerset] at hx
    obtain ⟨B, ⟨hBne, hBA⟩, rfl⟩ := hx
    exact hP B hBA (nonempty_iff_ne_empty.2 hBne)

/-- The count of sums and products, in `ℕ`: `n (E²)^(E·E) + (nE + 1)^E ≤ E^(4E²)` for `n = E^E`. -/
lemma nat_bound {E : ℕ} (hE : 2 ≤ E) :
    E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E ≤ E ^ (4 * (E * E)) := by
  have h1 : 1 ≤ E := by omega
  have hA : E ^ E * (E ^ 2) ^ (E * E) ≤ E ^ (3 * (E * E)) := by
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ h1
    nlinarith
  have hB0 : E ^ E * E + 1 ≤ E ^ (E + 2) := by
    have hp : 1 ≤ E ^ E * E := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc E ^ E * E + 1 ≤ E ^ E * E * 2 := by omega
      _ ≤ E ^ E * E * E := Nat.mul_le_mul_left _ hE
      _ = E ^ (E + 2) := by ring
  have hB : (E ^ E * E + 1) ^ E ≤ E ^ (3 * (E * E)) := by
    calc (E ^ E * E + 1) ^ E ≤ (E ^ (E + 2)) ^ E := Nat.pow_le_pow_left hB0 _
      _ = E ^ ((E + 2) * E) := by rw [pow_mul]
      _ ≤ E ^ (3 * (E * E)) := pow_le_pow_right₀ h1 (by nlinarith)
  have h2 : 2 ≤ E ^ (E * E) :=
    le_trans hE (Nat.le_self_pow (by positivity) _)
  calc E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E ≤ 2 * E ^ (3 * (E * E)) := by omega
    _ ≤ E ^ (E * E) * E ^ (3 * (E * E)) := Nat.mul_le_mul_right _ h2
    _ = E ^ (4 * (E * E)) := by rw [← pow_add]; ring_nf

/-- With `ℓ = log E` and `E ≥ 2`: `0 < log (E ℓ) ≤ 2 ℓ`. -/
lemma log_log_bounds {E : ℝ} (hE : 2 ≤ E) :
    0 < Real.log (E * Real.log E) ∧ Real.log (E * Real.log E) ≤ 2 * Real.log E := by
  have hℓ : Real.log 2 ≤ Real.log E := Real.log_le_log (by norm_num) hE
  have h2 := Real.log_two_gt_d9
  have hℓE : Real.log E ≤ E := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  constructor
  · apply Real.log_pos; nlinarith
  · calc Real.log (E * Real.log E) ≤ Real.log (E * E) :=
          Real.log_le_log (by nlinarith) (by nlinarith)
      _ = 2 * Real.log E := by
          rw [Real.log_mul (by linarith) (by linarith)]; ring

/-- The final numerical inequality: with `n = E ^ E`,
`n (E²)^(E·E) + (nE + 1)^E ≤ exp (8 (log n)² / log (log n))` for `E ≥ 2`. -/
lemma real_bound {E : ℕ} (hE : 2 ≤ E) :
    ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ) ≤
      Real.exp (8 * Real.log ((E ^ E : ℕ) : ℝ) ^ 2 / Real.log (Real.log ((E ^ E : ℕ) : ℝ))) := by
  have hEr : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hEpos : (0 : ℝ) < E := by linarith
  set ℓ := Real.log (E : ℝ) with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos (by linarith)
  have hL : Real.log ((E ^ E : ℕ) : ℝ) = E * ℓ := by
    rw [Nat.cast_pow, Real.log_pow]
  obtain ⟨hLL0, hLL⟩ := log_log_bounds hEr
  have step1 : ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ) ≤
      Real.exp (4 * (E * E) * ℓ) := by
    calc ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ)
        ≤ ((E ^ (4 * (E * E)) : ℕ) : ℝ) := by exact_mod_cast nat_bound hE
      _ = Real.exp (Real.log (((E : ℝ)) ^ (4 * (E * E)))) := by
          rw [Real.exp_log (by positivity)]; push_cast; ring
      _ = Real.exp (4 * (E * E) * ℓ) := by
          rw [Real.log_pow]; push_cast; ring
  refine step1.trans (Real.exp_le_exp.mpr ?_)
  rw [hL, le_div_iff₀ hLL0]
  have : 0 ≤ 4 * ((E : ℝ) * E) * ℓ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hLL this]

/-- Erdős 53, upper variant: there are arbitrarily large sets of integers with at most
`exp (c (log |A|)² / log log |A|)` sums and products of distinct elements. -/
theorem erdos_53_upper : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ A : Finset ℤ, N ≤ A.card ∧
    ((Erdos53.sumsAndProducts A).card : ℝ) ≤
      Real.exp (c * Real.log A.card ^ 2 / Real.log (Real.log A.card)) := by
  obtain ⟨E₀, hE₀⟩ := exists_primes_le_sq
  refine ⟨8, by norm_num, fun N => ?_⟩
  set E := max (max N E₀) 2 with hEdef
  have hE2 : 2 ≤ E := le_max_right _ _
  obtain ⟨B, hBcard, hB⟩ := hE₀ E (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  set A : Finset ℕ := boxProd B E with hAdef
  have hAcard : A.card = E ^ E := by rw [hAdef, card_boxProd hBp, hBcard]
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hcard : (A.image (Nat.cast : ℕ → ℤ)).card = E ^ E := by
    rw [card_image_of_injective _ hinj, hAcard]
  refine ⟨A.image (Nat.cast : ℕ → ℤ), ?_, ?_⟩
  · rw [hcard]
    calc N ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
      _ ≤ E ^ E := Nat.le_self_pow (by omega) E
  · have hmain : (Erdos53.sumsAndProducts (A.image (Nat.cast : ℕ → ℤ))).card ≤
        E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E := by
      have h := card_sumsAndProducts_le (A.image (Nat.cast : ℕ → ℤ))
        ((boxProd B (E ^ E * E + 1)).image (Nat.cast : ℕ → ℤ)) ((E ^ 2) ^ (E * E)) ?_ ?_
      · refine h.trans ?_
        rw [hcard, card_image_of_injective _ hinj, card_boxProd hBp, hBcard]
      · intro a ha
        obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
        obtain ⟨h1, h2⟩ := mem_boxProd_bounds hB ha'
        rw [hBcard] at h2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · intro S hS _
        obtain ⟨S', hS', rfl⟩ := Finset.subset_image_iff.1 hS
        rw [prod_image fun x _ y _ h => hinj h, ← Nat.cast_prod]
        refine mem_image_of_mem _ (prod_mem_boxProd hS' ?_)
        rw [← hAcard]
        exact card_le_card hS'
    rw [hcard]
    calc ((Erdos53.sumsAndProducts (A.image (Nat.cast : ℕ → ℤ))).card : ℝ)
        ≤ ((E ^ E * (E ^ 2) ^ (E * E) + (E ^ E * E + 1) ^ E : ℕ) : ℝ) := by exact_mod_cast hmain
      _ ≤ _ := real_bound hE2

end Erdos53UpperDogfood
