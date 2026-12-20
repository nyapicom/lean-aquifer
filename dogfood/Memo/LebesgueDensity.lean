/-
Memo entries on Lebesgue density points and Steinhaus-type finite patterns (Aquifer dogfooding, 2026-12).
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue density points, small-complement ball bounds, and Steinhaus finite affine patterns. -/

open MeasureTheory Filter

namespace AquiferMemo

/-- Every subset `E` of positive measure with respect to a locally finite measure `μ` on a
Besicovitch covering metric space admits a Lebesgue density point `x₀`, i.e.,
`μ (E ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r) → 1` as `r → 0⁺`.
Use this to obtain a density-one point of a positive-measure set before applying
`exists_closedBall_sdiff_lt` or density-ratio limit arguments. -/
theorem exists_density_one_point {β : Type*} [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] [HasBesicovitchCovering β]
    (μ : Measure β) [IsLocallyFiniteMeasure μ] {E : Set β} (hE_pos : 0 < μ E) :
    ∃ x₀ : β, Tendsto
      (fun r => μ (E ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have : (ae (μ.restrict E)).NeBot := ae_restrict_neBot.mpr hE_pos.ne'
  exact (Besicovitch.ae_tendsto_measure_inter_div μ E).exists

/-- Around a Lebesgue density point `x₀` of a measurable set `E ⊆ ℝ`, for every `c > 0` there is a
radius `r > 0` such that `volume (Metric.closedBall x₀ r \ E) < ENNReal.ofReal (c * r)`.
Use this to make the complement of `E` inside `closedBall x₀ r` arbitrarily small relative to `r`,
for instance in Steinhaus-type finite-pattern or union-bound arguments on `ℝ`. -/
theorem exists_closedBall_sdiff_lt {E : Set ℝ} (hE_meas : MeasurableSet E) {x₀ : ℝ}
    (hx₀ : Tendsto
      (fun r => volume (E ∩ Metric.closedBall x₀ r) / volume (Metric.closedBall x₀ r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ volume (Metric.closedBall x₀ r \ E) < ENNReal.ofReal (c * r) := by
  let δ : ℝ := min (c / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hc) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have h2δ_le : 2 * δ ≤ c := by
    have : δ ≤ c / 2 := min_le_left _ _
    linarith
  let ε : ENNReal := ENNReal.ofReal δ
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr hδ_pos
  have hε_le : ε ≤ 1 := by
    simpa [ε] using ENNReal.ofReal_le_ofReal (by linarith : δ ≤ 1)
  have h1_sub_lt : 1 - ε < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε_pos.ne'
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < r ∧ 1 - ε < volume (E ∩ Metric.closedBall x₀ r) / volume (Metric.closedBall x₀ r) :=
    (eventually_mem_nhdsWithin).and (hx₀.eventually (Ioi_mem_nhds h1_sub_lt))
  obtain ⟨r, hr_pos, hr_lt⟩ := hev.exists
  refine ⟨r, hr_pos, ?_⟩
  have hV : volume (Metric.closedBall x₀ r) = ENNReal.ofReal (2 * r) :=
    Real.volume_closedBall x₀ r
  have hV_ne_zero : volume (Metric.closedBall x₀ r) ≠ 0 := by
    rw [hV]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hV_ne_top : volume (Metric.closedBall x₀ r) ≠ ⊤ := by
    rw [hV]
    exact ENNReal.ofReal_ne_top
  have hmul_lt : (1 - ε) * volume (Metric.closedBall x₀ r) <
      volume (E ∩ Metric.closedBall x₀ r) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hV_ne_zero) (Or.inl hV_ne_top)).mp hr_lt
  have hsum : volume (E ∩ Metric.closedBall x₀ r) + volume (Metric.closedBall x₀ r \ E) =
      volume (Metric.closedBall x₀ r) := by
    rw [Set.inter_comm]
    exact measure_inter_add_sdiff (Metric.closedBall x₀ r) hE_meas
  have hsplit : (1 - ε) * volume (Metric.closedBall x₀ r) + ε * volume (Metric.closedBall x₀ r) =
      volume (Metric.closedBall x₀ r) := by
    rw [← add_mul, tsub_add_cancel_of_le hε_le, one_mul]
  have hI_ne_top : volume (E ∩ Metric.closedBall x₀ r) ≠ ⊤ := by
    have hle : volume (E ∩ Metric.closedBall x₀ r) ≤ volume (Metric.closedBall x₀ r) :=
      measure_mono Set.inter_subset_right
    exact ne_top_of_le_ne_top hV_ne_top hle
  have hsdiff_lt : volume (Metric.closedBall x₀ r \ E) < ε * volume (Metric.closedBall x₀ r) := by
    have hεV_ne_top : ε * volume (Metric.closedBall x₀ r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne_top
    have h1 : volume (E ∩ Metric.closedBall x₀ r) + volume (Metric.closedBall x₀ r \ E) <
        volume (E ∩ Metric.closedBall x₀ r) + ε * volume (Metric.closedBall x₀ r) := by
      conv_lhs => rw [hsum, ← hsplit]
      exact ENNReal.add_lt_add_right hεV_ne_top hmul_lt
    exact (ENNReal.add_lt_add_iff_left hI_ne_top).mp h1
  calc
    volume (Metric.closedBall x₀ r \ E) < ε * volume (Metric.closedBall x₀ r) := hsdiff_lt
    _ = ENNReal.ofReal (δ * (2 * r)) := by
      rw [hV, ← ENNReal.ofReal_mul hδ_pos.le]
    _ ≤ ENNReal.ofReal (c * r) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith

/-- Steinhaus-type finite-pattern theorem: every measurable set `E ⊆ ℝ` of positive Lebesgue measure
contains a positively scaled translate `{a * x + b | x ∈ s}` (`a > 0`) of any finite set
`s : Finset ℝ`.
Use this whenever a positive-measure subset of `ℝ` must contain a non-degenerate homothety of a
given finite configuration. -/
theorem exists_homothety_finset_subset_of_pos_volume {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_pos : 0 < volume E) (s : Finset ℝ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ s, a * x + b ∈ E := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, 0, one_pos, by simp⟩
  obtain ⟨x₀, hx₀⟩ := exists_density_one_point volume hE_pos
  have hn_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let M : ℝ := (∑ x ∈ s, |x|) + 1
  have hM_ge : 1 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, |x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge
  let c : ℝ := 1 / (s.card : ℝ)
  have hc_pos : 0 < c := one_div_pos.mpr hn_pos
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_closedBall_sdiff_lt hE_meas hx₀ hc_pos
  let a : ℝ := r / (2 * M)
  have ha_pos : 0 < a := div_pos hr_pos (by positivity)
  let J : Set ℝ := Metric.closedBall x₀ (r / 2)
  let B : ℝ → Set ℝ := fun x => {b ∈ J | a * x + b ∉ E}
  have hB_sub : ∀ x ∈ s, B x ⊆ (fun y : ℝ => y + a * x) ⁻¹' (Metric.closedBall x₀ r \ E) := by
    intro x hx b hb
    rcases hb with ⟨hbJ, hbxE⟩
    refine ⟨?_, ?_⟩
    · have hbx₀ : |b - x₀| ≤ r / 2 := by
        simpa [J, Metric.mem_closedBall, Real.dist_eq] using hbJ
      have hx_le : |x| ≤ M := by
        have h1 : |x| ≤ ∑ y ∈ s, |y| :=
          Finset.single_le_sum (fun y _ => abs_nonneg y) hx
        linarith
      have hax : |a * x| ≤ r / 2 := by
        rw [abs_mul, abs_of_pos ha_pos]
        calc
          a * |x| ≤ a * M := mul_le_mul_of_nonneg_left hx_le ha_pos.le
          _ = r / 2 := by
            dsimp [a]
            field_simp [hM_pos.ne']
      rw [Metric.mem_closedBall, Real.dist_eq]
      calc
        |(b + a * x) - x₀| = |(b - x₀) + a * x| := by ring_nf
        _ ≤ |b - x₀| + |a * x| := abs_add_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add hbx₀ hax
        _ = r := by ring
    · simpa [add_comm] using hbxE
  have hB_vol : ∀ x ∈ s, volume (B x) ≤ volume (Metric.closedBall x₀ r \ E) := by
    intro x hx
    calc
      volume (B x) ≤ volume ((fun y : ℝ => y + a * x) ⁻¹' (Metric.closedBall x₀ r \ E)) :=
        measure_mono (hB_sub x hx)
      _ = volume (Metric.closedBall x₀ r \ E) :=
        measure_preimage_add_right volume (a * x) (Metric.closedBall x₀ r \ E)
  have hUnion_lt : volume (⋃ x ∈ s, B x) < volume J := by
    have hle : volume (⋃ x ∈ s, B x) ≤ (s.card : ENNReal) * volume (Metric.closedBall x₀ r \ E) := by
      calc
        volume (⋃ x ∈ s, B x) ≤ ∑ x ∈ s, volume (B x) := measure_biUnion_finset_le s B
        _ ≤ ∑ _x ∈ s, volume (Metric.closedBall x₀ r \ E) := Finset.sum_le_sum hB_vol
        _ = (s.card : ENNReal) * volume (Metric.closedBall x₀ r \ E) := by simp
    have hcard_ne_zero : (s.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    have hcard_ne_top : (s.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top s.card
    have hlt : (s.card : ENNReal) * volume (Metric.closedBall x₀ r \ E) <
        (s.card : ENNReal) * ENNReal.ofReal (c * r) := by
      rw [mul_comm (s.card : ENNReal), mul_comm (s.card : ENNReal)]
      exact ENNReal.mul_lt_mul_left hcard_ne_zero hcard_ne_top hr_lt
    have hr_eq : (s.card : ENNReal) * ENNReal.ofReal (c * r) = volume J := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have hmul : (s.card : ℝ) * (c * r) = 2 * (r / 2) := by
        dsimp [c]
        field_simp [hn_pos.ne']
      rw [hmul, ← Real.volume_closedBall x₀ (r / 2)]
    exact lt_of_le_of_lt hle (hr_eq ▸ hlt)
  have hnot_sub : ¬ (J ⊆ ⋃ x ∈ s, B x) := fun hsub =>
    not_lt_of_ge (measure_mono hsub) hUnion_lt
  obtain ⟨b, hbJ, hb_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨a, b, ha_pos, fun x hx => ?_⟩
  by_contra hnotE
  exact hb_not (Set.mem_biUnion hx ⟨hbJ, hnotE⟩)

end AquiferMemo
