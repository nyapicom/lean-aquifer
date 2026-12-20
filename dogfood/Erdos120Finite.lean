import FormalConjectures.ErdosProblems.«120»
import AquiferMemo.LebesgueDensity

/-!
Erdős 120 `variants.finite_set` (Steinhaus [St20]): for any finite set `A ⊆ ℝ`, every
measurable set `E ⊆ ℝ` of positive Lebesgue measure contains a non-degenerate affine copy
`a * A + b` (`a ≠ 0`), i.e., `¬ Erdos120.Erdos120For A`.

Proof sketch (reusable lemmas live in `AquiferMemo.LebesgueDensity`):
1. `AquiferMemo.exists_density_one_point`: positive-measure sets admit a Lebesgue density point `x₀`.
2. `AquiferMemo.exists_closedBall_sdiff_lt`: around `x₀`, `volume (closedBall x₀ r \ E) < ENNReal.ofReal (c * r)` for arbitrarily small `c > 0`.
3. `AquiferMemo.exists_homothety_finset_subset_of_pos_volume`: any finite `s : Finset ℝ` has a positively scaled translate `a * s + b ⊆ E` (`a > 0`).
-/

namespace Erdos120Finite

/-- Erdős Problem 120 (finite set variant, Steinhaus [St20]): no finite set `A ⊆ ℝ` can be avoided
by affine copies `a * A + b` (`a ≠ 0`) inside a measurable set of positive Lebesgue measure. -/
theorem erdos_120_finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120.Erdos120For A := by
  rintro ⟨E, hE_meas, hE_pos, hE_avoid⟩
  obtain ⟨a, b, ha_pos, hab⟩ :=
    AquiferMemo.exists_homothety_finset_subset_of_pos_volume hE_meas hE_pos h.toFinset
  refine hE_avoid a b ha_pos.ne' ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hab x (h.mem_toFinset.mpr hx)

end Erdos120Finite
