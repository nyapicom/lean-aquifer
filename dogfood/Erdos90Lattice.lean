/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/90.lean (Apache-2.0):
`Erdos90.sawin_lattice_reduction`, Sawin's Lemma 2 (arXiv:2605.20579): a lattice `Λ ⊆ ℝ^{2d}`
with minimum `ρ`, an injective additive `π : Λ → ℝ²` and `S ⊆ Λ` of short vectors (`‖v‖ ≤ 1`)
with `‖π v‖ = 1` give a finite `U ⊆ ℝ²` with `|U| ≤ (2R/ρ + 1)^{2d}` and
`(1 - 1/R)^{2d} |S| |U| ≤ 2 u(U)` (`u` = unordered unit-distance pairs).

Proof plan (ours; the paper is not read). Work in a finite-dimensional real inner product space
`E` (dimension `n`) with a `ρ`-separated set `L ∋ 0`; `N t r = #{x ∈ L | ‖x - t‖ ≤ r}`.
1. Packing: balls `B(x, ρ/2)`, `x ∈ L ∩ B(c, r)`, are disjoint inside `B(c, r + ρ/2)`, so
   `N c r ≤ (2r/ρ + 1)^n` (`card_le_of_separated`, `N_le`); `L ∩ B(c, r)` is finite.
2. Averaging over centres `t ∈ B(0, T)` (Haar measure `μ`, `μ B(r) = r^n μ B(1)`):
   `N 0 (T - r) μB(r) ≤ ∫ N t r ≤ N 0 (T + r) μB(r)` (`lintegral_N_ge`, `lintegral_N_le`).
3. If no `t` has `N t R ≥ 1` and `N t (R-1) ≥ α N t R` (`α = (1 - 1/R)^n`), the integer values
   (bounded by step 1) give `β < α` with `N t (R-1) ≤ β N t R` for all `t` (`exists_gap`).
   Integrating: `N 0 s ≤ (β/α) N 0 (s + 2R - 1)`, geometric growth against the polynomial bound
   of step 1 (`not_geometric_growth`). So a good centre `t` exists (`exists_good_center`).
4. `U = π(L ∩ B(t, R))`: `|U| = N t R`; each `(x, v)`, `x ∈ L ∩ B(t, R-1)`, `v ∈ S`, gives the
   ordered unit pair `(π x, π (x + v))` in `U`, injectively; ordered pairs `≤ 2 u(U)`
   (`card_ordered_unit_pairs_le`). Hence `|S| N t (R-1) ≤ 2 u(U)`.

次: Work 節 3（`exists_gap`: 有界な整数値なので `f t / g t` の取りうる値は有限、その最大を `β`。
`not_geometric_growth`: `F (s₀ + k a) ≥ γ^{-k}` と多項式の上界の比較。`exists_good_center`: 背理法で節 2 の積分の
挟み込みと `exists_gap`・`not_geometric_growth` を使う。節 1・2 は済み）、節 4（`card_ordered_unit_pairs_le`・`sawin_lattice_reduction`）。
-/
import FormalConjectures.ErdosProblems.«90»

open MeasureTheory Metric Filter EuclideanGeometry
open scoped ENNReal

namespace Erdos90Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `L` is `ρ`-separated: distinct points of `L` are at distance at least `ρ`. -/
def Separated (L : Set E) (ρ : ℝ) : Prop := ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ρ ≤ ‖x - y‖

/-! ### 1. Packing -/

/-- Packing bound: a `ρ`-separated finite set inside the closed ball `B(c, r)` of an
`n`-dimensional real inner product space has at most `(2r/ρ + 1)^n` points. -/
theorem card_le_of_separated {s : Finset E} {ρ r : ℝ} (c : E) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ ≤ ‖x - y‖) (hs : ∀ x ∈ s, ‖x - c‖ ≤ r) :
    (s.card : ℝ) ≤ (2 * r / ρ + 1) ^ Module.finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Module.finrank_zero_of_subsingleton, pow_zero]
    exact_mod_cast Finset.card_le_one_of_subsingleton s
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  set a := ρ / 2 with ha_def
  have ha : 0 < a := by positivity
  have hdisj : (s : Set E).PairwiseDisjoint (fun x => ball x a) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy => ?_
    have h1 := hsep x hx y hy hxy
    rw [mem_ball, dist_eq_norm] at hzx hzy
    have : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  have hsub : (⋃ x ∈ s, ball x a) ⊆ ball c (r + a) := by
    intro z hz
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    have := hs x hx
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < r + a := by linarith
  have hmeas : μ (⋃ x ∈ s, ball x a) = ∑ x ∈ s, μ (ball x a) :=
    measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas] at hle
  simp only [Measure.addHaar_ball μ _ ha.le, Measure.addHaar_ball μ _ (by linarith : (0:ℝ) ≤ r + a),
    Finset.sum_const, nsmul_eq_mul] at hle
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left h0 htop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpow : 0 < a ^ n := by positivity
  have key : (2 * r / ρ + 1) ^ n = (r + a) ^ n / a ^ n := by
    rw [← div_pow]; congr 1; rw [ha_def]; field_simp
  rw [key, le_div_iff₀ hpow]
  exact hle

/-- A `ρ`-separated set meets every closed ball in a finite set. -/
theorem finite_of_separated {L : Set E} {ρ : ℝ} (hρ : 0 < ρ) (hL : Separated L ρ) (c : E)
    (r : ℝ) : {x ∈ L | ‖x - c‖ ≤ r}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h
    (⌊(2 * max r 0 / ρ + 1) ^ Module.finrank ℝ E⌋₊ + 1)
  have hb := card_le_of_separated (s := t) c hρ (le_max_right r 0)
    (fun x hx y hy hxy => hL x (ht hx).1 y (ht hy).1 hxy)
    (fun x hx => (ht hx).2.trans (le_max_left r 0))
  rw [hcard] at hb
  push_cast at hb
  have := Nat.lt_floor_add_one ((2 * max r 0 / ρ + 1) ^ Module.finrank ℝ E)
  linarith

/-- The number of points of `L` in the closed ball `B(t, r)`. -/
noncomputable def N (L : Set E) (t : E) (r : ℝ) : ℕ := Set.ncard {x ∈ L | ‖x - t‖ ≤ r}

theorem N_le {L : Set E} {ρ : ℝ} (hρ : 0 < ρ) (hL : Separated L ρ) (t : E) {r : ℝ}
    (hr : 0 ≤ r) : (N L t r : ℝ) ≤ (2 * r / ρ + 1) ^ Module.finrank ℝ E := by
  have hfin := finite_of_separated hρ hL t r
  rw [N, Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_of_separated t hρ hr
    (fun x hx y hy hxy => hL x ((hfin.mem_toFinset).1 hx).1 y ((hfin.mem_toFinset).1 hy).1 hxy)
    (fun x hx => ((hfin.mem_toFinset).1 hx).2)

/-! ### 2. Averaging the count over centres -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The number of points of a finite set `F` in the closed ball `B(t, r)`, written as a sum of
indicators of the balls `B(x, r)`, `x ∈ F`. -/
theorem sum_indicator_closedBall (F : Finset E) (t : E) (r : ℝ) :
    ∑ x ∈ F, (closedBall x r).indicator (1 : E → ℝ≥0∞) t =
      ((F.filter fun x => ‖x - t‖ ≤ r).card : ℝ≥0∞) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmem : t ∈ closedBall x r ↔ ‖x - t‖ ≤ r := by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  by_cases h : ‖x - t‖ ≤ r
  · rw [if_pos h, Set.indicator_of_mem (hmem.2 h)]; rfl
  · rw [if_neg h, Set.indicator_of_notMem (mt hmem.1 h)]

/-- Integrating a finite sum of indicators of closed balls over a set `s`. -/
theorem setLIntegral_sum_indicator_closedBall (μ : Measure E) (F : Finset E) (s : Set E)
    (r : ℝ) :
    ∫⁻ t in s, ∑ x ∈ F, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ =
      ∑ x ∈ F, μ (closedBall x r ∩ s) := by
  rw [lintegral_finsetSum _ fun x _ => measurable_one.indicator measurableSet_closedBall]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_indicator_one measurableSet_closedBall,
    Measure.restrict_apply measurableSet_closedBall]

/-- Lower bound for the average count: every `x ∈ L` with `‖x‖ ≤ T - r` contributes the whole
ball `B(x, r) ⊆ B(0, T)`. -/
theorem lintegral_N_ge (μ : Measure E) [μ.IsAddHaarMeasure] {L : Set E} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Separated L ρ) {r T : ℝ} (hr : 0 ≤ r) :
    (N L 0 (T - r) : ℝ≥0∞) * μ (closedBall 0 r) ≤
      ∫⁻ t in closedBall (0 : E) T, (N L t r : ℝ≥0∞) ∂μ := by
  have hfin := finite_of_separated hρ hL 0 (T - r)
  have hpt : ∀ᵐ t ∂μ, t ∈ closedBall (0 : E) T →
      ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ≤ (N L t r : ℝ≥0∞) := by
    refine ae_of_all _ fun t _ => ?_
    rw [sum_indicator_closedBall]
    norm_cast
    rw [N, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (finite_of_separated hρ hL t r)
    intro x hx
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
    exact ⟨hx.1.1, hx.2⟩
  calc (N L 0 (T - r) : ℝ≥0∞) * μ (closedBall 0 r)
      = ∑ x ∈ hfin.toFinset, μ (closedBall x r ∩ closedBall 0 T) := by
        rw [N, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.Finite.mem_toFinset] at hx
        have hsub : closedBall x r ⊆ closedBall (0 : E) T := by
          refine closedBall_subset_closedBall' ?_
          rw [dist_zero_right]
          have := hx.2
          rw [sub_zero] at this
          linarith
        rw [Set.inter_eq_left.mpr hsub]
        exact (Measure.addHaar_closedBall_center μ x r).symm
    _ = ∫⁻ t in closedBall (0 : E) T,
          ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ :=
        (setLIntegral_sum_indicator_closedBall μ _ _ r).symm
    _ ≤ _ := setLIntegral_mono_ae' measurableSet_closedBall hpt

/-- Upper bound for the average count: only `x ∈ L` with `‖x‖ ≤ T + r` contribute, each at most
`μ B(x, r)`. -/
theorem lintegral_N_le (μ : Measure E) [μ.IsAddHaarMeasure] {L : Set E} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Separated L ρ) {r T : ℝ} (hr : 0 ≤ r) :
    ∫⁻ t in closedBall (0 : E) T, (N L t r : ℝ≥0∞) ∂μ ≤
      (N L 0 (T + r) : ℝ≥0∞) * μ (closedBall 0 r) := by
  have hfin := finite_of_separated hρ hL 0 (T + r)
  have hpt : ∀ᵐ t ∂μ, t ∈ closedBall (0 : E) T →
      (N L t r : ℝ≥0∞) ≤ ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t := by
    refine ae_of_all _ fun t ht => ?_
    rw [sum_indicator_closedBall]
    norm_cast
    rw [N, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
    intro x hx
    rw [mem_closedBall, dist_zero_right] at ht
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    rw [sub_zero]
    calc ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ T + r := by linarith [hx.2]
  calc ∫⁻ t in closedBall (0 : E) T, (N L t r : ℝ≥0∞) ∂μ
      ≤ ∫⁻ t in closedBall (0 : E) T,
          ∑ x ∈ hfin.toFinset, (closedBall x r).indicator (1 : E → ℝ≥0∞) t ∂μ :=
        setLIntegral_mono_ae' measurableSet_closedBall hpt
    _ = ∑ x ∈ hfin.toFinset, μ (closedBall x r ∩ closedBall 0 T) :=
        setLIntegral_sum_indicator_closedBall μ _ _ r
    _ ≤ ∑ x ∈ hfin.toFinset, μ (closedBall 0 r) := Finset.sum_le_sum fun x _ =>
        (measure_mono Set.inter_subset_left).trans_eq (Measure.addHaar_closedBall_center μ x r)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, N, Set.ncard_eq_toFinset_card _ hfin]

/-! ### 3. A good centre -/

/-- Integer gap: if `f t < α g t` wherever `g t ≥ 1`, `f = 0` where `g = 0`, and `g` is bounded,
then one `β < α` (with `0 ≤ β`) works for all `t`. -/
theorem exists_gap {X : Type*} {α : ℝ} (hα : 0 < α) {M : ℕ} (f g : X → ℕ)
    (hg : ∀ t, g t ≤ M) (h : ∀ t, 1 ≤ g t → (f t : ℝ) < α * g t)
    (h0 : ∀ t, g t = 0 → f t = 0) :
    ∃ β, 0 ≤ β ∧ β < α ∧ ∀ t, (f t : ℝ) ≤ β * g t := by
  sorry

/-- A function `ℕ`-valued on `[s₀, ∞)` that grows geometrically (`F s ≤ γ F (s + a)`, `γ < 1`),
starts at `F s₀ ≥ 1` and is polynomially bounded is impossible. -/
theorem not_geometric_growth (F : ℝ → ℕ) {s₀ a γ C K : ℝ} {n : ℕ} (hs₀ : 0 ≤ s₀) (ha : 0 < a)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1) (hF₀ : 1 ≤ F s₀)
    (hstep : ∀ s, s₀ ≤ s → (F s : ℝ) ≤ γ * F (s + a))
    (hpoly : ∀ s, 0 ≤ s → (F s : ℝ) ≤ (C * s + K) ^ n) : False := by
  sorry

/-- A centre `t` whose ball `B(t, R)` meets `L` and loses at most the volume ratio
`(1 - 1/R)^n` of its points when shrunk to `B(t, R - 1)`. -/
theorem exists_good_center {L : Set E} {ρ : ℝ} (hρ : 0 < ρ) (hL : Separated L ρ)
    (h0 : (0 : E) ∈ L) {R : ℝ} (hR : 1 < R) :
    ∃ t : E, 1 ≤ N L t R ∧
      (1 - 1 / R) ^ Module.finrank ℝ E * (N L t R : ℝ) ≤ N L t (R - 1) := by
  sorry

/-! ### 4. Unit distances -/

/-- Ordered pairs at distance `1` are at most twice the unordered ones. -/
theorem card_ordered_unit_pairs_le {X : Type*} [MetricSpace X] (s : Finset X) :
    (Finset.filter (fun p : X × X => dist p.1 p.2 = 1) (s ×ˢ s)).card ≤ 2 * unitDistNum s := by
  sorry

theorem sawin_lattice_reduction (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d)))) (ρ : ℝ) (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ ℝ²) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset ℝ², 0 < U.card ∧
      (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
  sorry

example : type_of% @sawin_lattice_reduction = type_of% @Erdos90.sawin_lattice_reduction := rfl

end Erdos90Lattice
