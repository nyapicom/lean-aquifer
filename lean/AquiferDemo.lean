/- Standalone examples for the Aquifer MCP quickstart. Apache-2.0. -/
import Std

namespace AquiferDemo

/-- Bound the sum of two natural numbers by twice their common upper bound.
Use when two groups each have the same capacity. -/
theorem pair_capacity {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) :
    a + b ≤ 2 * n := by omega

/-- A shared prefix does not change which list is longer. -/
theorem prefix_length {α : Type} (xs ys zs : List α) (h : ys.length ≤ zs.length) :
    (xs ++ ys).length ≤ (xs ++ zs).length := by simp [h]

/-- Combine two divisibility conditions on summands with the same divisor. -/
theorem divides_sum {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b :=
  Nat.dvd_add ha hb

end AquiferDemo
