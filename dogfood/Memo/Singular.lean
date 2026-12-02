/-
Memo entries on singular measures and distribution functions (Aquifer dogfooding, 2026-12).
From the proof of Erdős 50 `erdos_50_singular` (dogfood/Erdos50Singular.lean): a criterion for a
measure on `ℝ` to be singular with respect to Lebesgue measure when it is a combination of scaled
copies of one measure (self-similar distributions such as that of `φ(n)/n`). Apache-2.0.
-/
import Mathlib

open Filter Topology Finset MeasureTheory

namespace AquiferMemo

/-- Scaling `x ↦ s x` keeps a measure singular to Lebesgue measure. -/
theorem map_mul_mutuallySingular {ν : Measure ℝ} (h : ν ⟂ₘ volume) {s : ℝ} (hs : s ≠ 0) :
    ν.map (fun x => s * x) ⟂ₘ volume := by
  have := (Homeomorph.mulLeft₀ s hs).measurableEmbedding.mutuallySingular_map h
  rw [show ⇑(Homeomorph.mulLeft₀ s hs) = fun x => s * x from rfl,
    Real.map_volume_mul_left hs] at this
  exact this.mono_ac Measure.AbsolutelyContinuous.rfl
    (Measure.absolutelyContinuous_smul (by simp [hs]))

/-- Scaling `x ↦ s x` keeps a measure absolutely continuous. -/
theorem map_mul_absolutelyContinuous {ν : Measure ℝ} (h : ν ≪ volume) {s : ℝ} (hs : s ≠ 0) :
    ν.map (fun x => s * x) ≪ volume := by
  have := h.map (measurable_const_mul s)
  rw [Real.map_volume_mul_left hs] at this
  exact this.trans Measure.smul_absolutelyContinuous

/-- The absolutely continuous part of a combination of scaled copies of `ν` is the same
combination of scaled copies of the absolutely continuous part of `ν`. -/
theorem withDensity_rnDeriv_sum_map {ι : Type*} (I : Finset ι) (a s : ι → ℝ)
    (hs : ∀ i ∈ I, s i ≠ 0) (ν : Measure ℝ) [IsFiniteMeasure ν] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ = ∑ i ∈ I, ENNReal.ofReal (a i) • ν.map (fun x => s i * x)) :
    volume.withDensity (μ.rnDeriv volume) =
      ∑ i ∈ I, ENNReal.ofReal (a i) • (volume.withDensity (ν.rnDeriv volume)).map
        (fun x => s i * x) := by
  set νa := volume.withDensity (ν.rnDeriv volume)
  set S := ∑ i ∈ I, ENNReal.ofReal (a i) • (ν.singularPart volume).map (fun x => s i * x)
  set A := ∑ i ∈ I, ENNReal.ofReal (a i) • νa.map (fun x => s i * x)
  have hsum : μ = S + A := by
    rw [hμ, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_add, ← Measure.map_add _ _ (measurable_const_mul _),
      ← Measure.haveLebesgueDecomposition_add]
  have hS : S ⟂ₘ volume := Finset.sum_induction _ (· ⟂ₘ volume)
    (fun _ _ h1 h2 => h1.add_left h2) Measure.MutuallySingular.zero_left
    fun i hi => (map_mul_mutuallySingular (Measure.mutuallySingular_singularPart _ _)
      (hs i hi)).smul _
  have hA : A ≪ volume := Finset.sum_induction _ (fun m => Measure.AbsolutelyContinuous m volume)
    (fun _ _ h1 h2 => h1.add_left h2) (Measure.AbsolutelyContinuous.zero _)
    fun i hi => (map_mul_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
      (hs i hi)).smul_left _
  have : IsFiniteMeasure A := isFiniteMeasure_of_le μ (by rw [hsum]; exact Measure.le_add_left le_rfl)
  calc volume.withDensity (μ.rnDeriv volume) = volume.withDensity (A.rnDeriv volume) :=
        (Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _) hS
          (by rw [Measure.withDensity_rnDeriv_eq A volume hA]; exact hsum)).symm
    _ = A := Measure.withDensity_rnDeriv_eq A volume hA

/-- Real values of a combination of finite measures. -/
theorem toReal_sum_smul_apply {ι : Type*} (I : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (m : ι → Measure ℝ) (hm : ∀ i ∈ I, IsFiniteMeasure (m i)) (E : Set ℝ) :
    ((∑ i ∈ I, ENNReal.ofReal (a i) • m i) E).toReal = ∑ i ∈ I, a i * (m i E).toReal := by
  rw [FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_sum (fun i hi => by
    have := hm i hi
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine sum_congr rfl fun i hi => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha i hi)]

/-- **Singularity from scaled copies.** If, for every `ε`, `μ` is a finite combination of scaled
copies `(s_i ·)_* λ` of one finite measure living on `(-∞, 1]`, and copies carrying a fixed share `κ`
of the weight have most of their mass in windows `(s_i(1 - η_i), s_i]` of total length `≤ ε`, then
`μ` is singular with respect to Lebesgue measure. -/
theorem mutuallySingular_of_scaled_copies {ι : Type*} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ ε > 0, ∃ (I G : Finset ι) (a s η : ι → ℝ) (ν : Measure ℝ), IsFiniteMeasure ν ∧ G ⊆ I ∧
      (∀ i ∈ I, 0 ≤ a i ∧ 0 < s i ∧ 0 ≤ η i) ∧ ν (Set.Ioi 1) = 0 ∧
      μ = ∑ i ∈ I, ENNReal.ofReal (a i) • ν.map (fun x => s i * x) ∧
      κ * ∑ i ∈ I, a i ≤ ∑ i ∈ G, a i ∧
      ∑ i ∈ G, s i * η i ≤ ε ∧
      ∑ i ∈ G, a i * (ν (Set.Iic (1 - η i))).toReal ≤ ε) :
    μ.MutuallySingular volume := by
  classical
  set νac := volume.withDensity (μ.rnDeriv volume) with hνac
  rw [← Measure.withDensity_rnDeriv_eq_zero]
  have hfin : IsFiniteMeasure νac := isFiniteMeasure_of_le μ (Measure.withDensity_rnDeriv_le μ volume)
  suffices h0 : νac Set.univ = 0 from Measure.measure_univ_eq_zero.1 h0
  set V := (νac Set.univ).toReal with hV
  have key : ∀ ε > 0, ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧
      κ * V - ε ≤ (νac U).toReal := by
    intro ε hε
    obtain ⟨I, G, a, s, η, ν, hν, hGI, hpos, hν1, hμ, hκG, hlen, htail⟩ := h ε hε
    set νa := volume.withDensity (ν.rnDeriv volume) with hνa
    have hνa_le : νa ≤ ν := Measure.withDensity_rnDeriv_le ν volume
    have : IsFiniteMeasure νa := isFiniteMeasure_of_le ν hνa_le
    have hmapfin : ∀ i ∈ I, IsFiniteMeasure (νa.map fun x => s i * x) := fun i _ => inferInstance
    have hdec := withDensity_rnDeriv_sum_map I a s (fun i hi => (hpos i hi).2.1.ne') ν μ hμ
    rw [← hνac] at hdec
    set B := (νa Set.univ).toReal with hB
    set U := ⋃ i ∈ G, Set.Ioc (s i * (1 - η i)) (s i)
    refine ⟨U, Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc, ?_, ?_⟩
    · calc volume U ≤ ∑ i ∈ G, volume (Set.Ioc (s i * (1 - η i)) (s i)) := measure_biUnion_finset_le _ _
        _ = ∑ i ∈ G, ENNReal.ofReal (s i * η i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Real.volume_Ioc]
          ring_nf
        _ = ENNReal.ofReal (∑ i ∈ G, s i * η i) := (ENNReal.ofReal_sum_of_nonneg fun i hi =>
          mul_nonneg (hpos i (hGI hi)).2.1.le (hpos i (hGI hi)).2.2).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hlen
    · have hVeq : V = B * ∑ i ∈ I, a i := by
        rw [hV, hdec, toReal_sum_smul_apply I a (fun i hi => (hpos i hi).1) _ hmapfin, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, Set.preimage_univ, mul_comm]
      have hwin : ∀ i ∈ G, B - (ν (Set.Iic (1 - η i))).toReal ≤
          ((νa.map fun x => s i * x) U).toReal := by
        intro i hi
        obtain ⟨-, hs0, hη0⟩ := hpos i (hGI hi)
        rw [Measure.map_apply (measurable_const_mul _) (Finset.measurableSet_biUnion _
          fun _ _ => measurableSet_Ioc)]
        have hsub : Set.Ioc (1 - η i) 1 ⊆ (fun x => s i * x) ⁻¹' U := by
          intro x hx
          simp only [Set.mem_preimage, U, Set.mem_iUnion, Set.mem_Ioc]
          exact ⟨i, hi, mul_lt_mul_of_pos_left hx.1 hs0, by nlinarith [hx.2]⟩
        have hcover : Set.univ ⊆ Set.Iic (1 - η i) ∪ Set.Ioc (1 - η i) 1 ∪ Set.Ioi 1 := by
          intro x _
          by_cases h1 : x ≤ 1 - η i
          · exact Or.inl (Or.inl h1)
          by_cases h2 : x ≤ 1
          · exact Or.inl (Or.inr ⟨not_le.1 h1, h2⟩)
          · exact Or.inr (not_le.1 h2)
        have h3 : νa Set.univ ≤ ν (Set.Iic (1 - η i)) + νa ((fun x => s i * x) ⁻¹' U) := by
          calc νa Set.univ ≤ νa (Set.Iic (1 - η i) ∪ Set.Ioc (1 - η i) 1 ∪ Set.Ioi 1) :=
                measure_mono hcover
            _ ≤ νa (Set.Iic (1 - η i)) + νa (Set.Ioc (1 - η i) 1) + νa (Set.Ioi 1) :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
            _ ≤ ν (Set.Iic (1 - η i)) + νa ((fun x => s i * x) ⁻¹' U) + ν (Set.Ioi 1) :=
                add_le_add (add_le_add (hνa_le _) (measure_mono hsub)) (hνa_le _)
            _ = _ := by rw [hν1, add_zero]
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h3
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
        linarith
      rw [hdec, toReal_sum_smul_apply I a (fun i hi => (hpos i hi).1) _ hmapfin]
      have hdrop : ∑ i ∈ G, a i * ((νa.map fun x => s i * x) U).toReal ≤
          ∑ i ∈ I, a i * ((νa.map fun x => s i * x) U).toReal :=
        sum_le_sum_of_subset_of_nonneg hGI fun i hi _ =>
          mul_nonneg (hpos i hi).1 ENNReal.toReal_nonneg
      have hG : ∑ i ∈ G, a i * (B - (ν (Set.Iic (1 - η i))).toReal) ≤
          ∑ i ∈ G, a i * ((νa.map fun x => s i * x) U).toReal :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hwin i hi) (hpos i (hGI hi)).1
      have hexp : ∑ i ∈ G, a i * (B - (ν (Set.Iic (1 - η i))).toReal) =
          B * ∑ i ∈ G, a i - ∑ i ∈ G, a i * (ν (Set.Iic (1 - η i))).toReal := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
      rw [hVeq]
      nlinarith [mul_le_mul_of_nonneg_left hκG hB0]
  have hac : ∀ δ > 0, ∃ ε > 0, ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal ε →
      (νac U).toReal ≤ δ := by
    intro δ hδ
    have hint : ∫⁻ x, μ.rnDeriv volume x ∂volume ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hνac]
      exact measure_ne_top _ _
    obtain ⟨ε', hε', hε'U⟩ := exists_pos_setLIntegral_lt_of_measure_lt hint
      (ENNReal.ofReal_pos.2 hδ).ne'
    obtain ⟨ε, hε, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < ε' := by
      rcases lt_or_ge ε' ⊤ with hlt | hge
      · refine ⟨ε'.toReal / 2, half_pos (ENNReal.toReal_pos hε'.ne' hlt.ne), ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hlt.ne]
        linarith [ENNReal.toReal_pos hε'.ne' hlt.ne]
      · exact ⟨1, one_pos, (ENNReal.ofReal_lt_top).trans_le hge⟩
    refine ⟨ε, hε, fun U hUm hU => ?_⟩
    have h1 := hε'U U (hU.trans_lt hεε')
    have h2 : νac U ≤ ∫⁻ x in U, μ.rnDeriv volume x ∂volume := by
      rw [hνac]
      exact (withDensity_apply _ hUm).le
    have h3 := (h2.trans h1.le)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal hδ.le] at this
  have hV0 : κ * V ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε, hε'⟩ := hac (δ / 2) (half_pos hδ)
    obtain ⟨U, hUm, hUv, hUν⟩ := key (min ε (δ / 2)) (lt_min hε (half_pos hδ))
    have := hε' U hUm (hUv.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    linarith [min_le_right ε (δ / 2)]
  have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
  have : V = 0 := by nlinarith
  rw [hV, ENNReal.toReal_eq_zero_iff] at this
  exact this.resolve_right (measure_ne_top _ _)

end AquiferMemo
