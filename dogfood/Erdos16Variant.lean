/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/16.lean, Apache-2.0),
`Erdos16.erdos_16.variant.erdos`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12, by Erdős's covering congruences.
-/
import FormalConjectures.ErdosProblems.«16»
import Compfiles.Usa1982P4

/-
Proof sketch (Erdős 1950).
1. Covering: every k satisfies one of k ≡ 0 (2), 0 (3), 1 (4), 3 (8), 7 (12), 23 (24).
   The order of 2 modulo 3, 7, 5, 17, 13, 241 is 2, 3, 4, 8, 12, 24, so 2^24 ≡ 1 modulo each.
2. a = 52368457 satisfies a ≡ 2^r (mod q) for the pairs (q, r) above, and a ≡ 9 (mod 16);
   d = 16 · 3 · 5 · 7 · 13 · 17 · 241 = 89478480. So for every x = a + m d and every k,
   some q ∈ {3, 5, 7, 13, 17, 241} has 2^k ≡ x (mod q) (`exists_dvd`: check k % 24).
3. If x = 2^k + p with p prime, then q ∣ p, so p = q. If k ≥ 4, then x ≡ q (mod 16), but
   q mod 16 ∈ {3, 5, 7, 13, 1} and x ≡ 9. If k < 4, then x ≤ 8 + 241 < a ≤ x.
-/

namespace Erdos16VariantDogfood

open Erdos16

/-- The six primes of the covering. -/
def Q : Finset ℕ := {3, 5, 7, 13, 17, 241}

/-- For every exponent `k` one of the six primes `q` has `2 ^ k ≡ 52368457 (mod q)`. -/
lemma exists_pow_mod (k : ℕ) : ∃ q ∈ Q, 2 ^ k % q = 52368457 % q := by
  have hper : ∀ q ∈ Q, 2 ^ k % q = 2 ^ (k % 24) % q := fun q hq =>
    Usa1982P4.some_useful_mod_lemma k (k % 24) 24 q 2 (Nat.mod_modEq k 24).symm
      (by simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hcov : ∀ r < 24, ∃ q ∈ Q, 2 ^ r % q = 52368457 % q := by decide
  obtain ⟨q, hq, h⟩ := hcov (k % 24) (Nat.mod_lt _ (by norm_num))
  exact ⟨q, hq, (hper q hq).trans h⟩

theorem erdos_16_variant_erdos :
    ∃ a d : ℕ, d > 0 ∧ { x | ∃ m : ℕ, x = a + m * d } ⊆ Erdos16Set := by
  refine ⟨52368457, 89478480, by norm_num, ?_⟩
  rintro x ⟨m, rfl⟩
  refine ⟨?_, ?_⟩
  · exact ⟨26184228 + m * 44739240, by ring⟩
  · rintro ⟨k, p, hp, hx⟩
    obtain ⟨q, hq, h⟩ := exists_pow_mod k
    have hqQ : q.Prime ∧ q ∣ 89478480 ∧ (q % 16 ≠ 9) ∧ q ≤ 241 := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨hqp, hqd, hq16, hq241⟩ := hqQ
    -- `q ∣ p`
    have hxq : 52368457 + m * 89478480 ≡ 52368457 [MOD q] := by
      obtain ⟨c, hc⟩ := hqd
      rw [hc, ← mul_assoc, mul_comm m q, mul_assoc]
      exact Nat.add_mul_mod_self_left _ _ _
    have hpq : 2 ^ k + p ≡ 2 ^ k + 0 [MOD q] := by
      rw [← hx, add_zero]; exact hxq.trans h.symm
    have hdvd : q ∣ p := (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ hpq)
    have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hqp hp).1 hdvd).symm
    subst hpeq
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> omega
    · have h16 : 16 ∣ 2 ^ k := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]; exact Nat.pow_dvd_pow 2 hk
      omega

/-- The statement is exactly the one in formal-conjectures. -/
example : type_of% Erdos16.erdos_16.variant.erdos := erdos_16_variant_erdos

end Erdos16VariantDogfood
