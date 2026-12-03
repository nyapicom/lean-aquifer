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

end AquiferMemo
