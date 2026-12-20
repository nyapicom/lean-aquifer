import FormalConjectures.ErdosProblems.«120»

/-!
次: 節 1 の 3 補題（`exists_density_one_point`, `exists_closedBall_sdiff_lt`,
`exists_homothety_finset_subset_of_pos_volume`）を証明し、汎用補題をメモ化して `verify L1` まで完了する。

Erdős 120 `variants.finite_set` (Steinhaus [St20]): for any finite set `A ⊆ ℝ`, every
measurable set `E ⊆ ℝ` of positive Lebesgue measure contains a non-degenerate affine copy
`a * A + b` (`a ≠ 0`), i.e., `¬ Erdos120.Erdos120For A`.

Proof sketch:
1. By the Lebesgue density theorem (`Besicovitch.ae_tendsto_measure_inter_div`), since
   `0 < volume E`, the restricted measure `volume.restrict E` is nonzero, so there exists a
   Lebesgue density point `x₀ : ℝ` of `E`:
   `volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r) → 1` as `r → 0⁺`.
2. Since `volume (closedBall x₀ r) = ENNReal.ofReal (2 * r)` and `E` is measurable, for every
   `c > 0` there exists `r > 0` with `volume (closedBall x₀ r \ E) < ENNReal.ofReal (c * r)`.
3. Given a finite set `s : Finset ℝ`, if `s = ∅` take `a = 1, b = 0`. Otherwise `n = s.card ≥ 1`;
   set `M := (∑ x ∈ s, |x|) + 1 > 0`, pick `r > 0` for `c = 1 / (n : ℝ)` from (2), and put
   `a := r / (2 * M) > 0`. For every `x ∈ s` and `b ∈ J := closedBall x₀ (r / 2)`,
   `|(a * x + b) - x₀| ≤ |a * x| + |b - x₀| ≤ r / 2 + r / 2 = r`, so the bad set
   `B x := {b ∈ J | a * x + b ∉ E}` is contained in `(· + a * x) ⁻¹' (closedBall x₀ r \ E)`.
   By translation invariance (`measure_preimage_add_right`) and finite subadditivity
   (`measure_biUnion_finset_le`),
   `volume (⋃ x ∈ s, B x) ≤ n * volume (closedBall x₀ r \ E) < ENNReal.ofReal r = volume J`.
   Hence some `b ∈ J` avoids every `B x`, giving `a * x + b ∈ E` for all `x ∈ s`.
-/

open MeasureTheory Filter

namespace Erdos120Finite

/- ### Section 1: Lebesgue density point and finite affine copies -/

/-- Every subset `E ⊆ ℝ` of positive Lebesgue measure admits a Lebesgue density point `x₀`,
i.e., `volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r) → 1` as `r → 0⁺`. -/
lemma exists_density_one_point {E : Set ℝ} (hE_pos : 0 < volume E) :
    ∃ x₀ : ℝ, Tendsto
      (fun r => volume (E ∩ Metric.closedBall x₀ r) / volume (Metric.closedBall x₀ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  sorry

/-- Around a Lebesgue density point `x₀` of a measurable set `E ⊆ ℝ`, for every `c > 0` there is a
radius `r > 0` such that `volume (closedBall x₀ r \ E) < ENNReal.ofReal (c * r)`. -/
lemma exists_closedBall_sdiff_lt {E : Set ℝ} (hE_meas : MeasurableSet E) {x₀ : ℝ}
    (hx₀ : Tendsto
      (fun r => volume (E ∩ Metric.closedBall x₀ r) / volume (Metric.closedBall x₀ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ volume (Metric.closedBall x₀ r \ E) < ENNReal.ofReal (c * r) := by
  sorry

/-- Steinhaus-type finite-pattern lemma: every measurable set `E ⊆ ℝ` of positive Lebesgue measure
contains a positively scaled translate `{a * x + b | x ∈ s}` (`a > 0`) of any finite set
`s : Finset ℝ`. -/
lemma exists_homothety_finset_subset_of_pos_volume {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_pos : 0 < volume E) (s : Finset ℝ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ s, a * x + b ∈ E := by
  sorry

/-- Erdős Problem 120 (finite set variant, Steinhaus [St20]): no finite set `A ⊆ ℝ` can be avoided
by affine copies `a * A + b` (`a ≠ 0`) inside a measurable set of positive Lebesgue measure. -/
theorem erdos_120_finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120.Erdos120For A := by
  rintro ⟨E, hE_meas, hE_pos, hE_avoid⟩
  obtain ⟨a, b, ha_pos, hab⟩ :=
    exists_homothety_finset_subset_of_pos_volume hE_meas hE_pos h.toFinset
  refine hE_avoid a b ha_pos.ne' ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hab x (h.mem_toFinset.mpr hx)

end Erdos120Finite
