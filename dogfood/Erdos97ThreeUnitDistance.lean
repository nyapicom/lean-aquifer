/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/97.lean (Apache-2.0):
`Erdos97.erdos_97.variants.three_unit_distance` (Erdős–Fishburn / Brass–Moser–Pach):
there exists a nonempty finite set `A ⊂ ℝ²` in convex position (`ConvexIndep A`) such that
every point `p ∈ A` has at least 3 points in `A` at unit distance from `p`.

Proof plan (ours; no paper read):
1. Construct a 20-point `D_{1y}`-symmetric strictly convex polygon whose unit-distance graph is
   the bipartite double cover of the Petersen graph (the 3-regular Middle Levels graph `M_2`).
   The 20 vertices consist of 10 left points `a0..a9` (`x < 0`) and their reflections across the
   y-axis `b_k = reflY a_k` (`x > 0`), with 15 symmetric pairs of unit-distance edges
   `dist a_i (reflY a_k) = 1`.
2. Fix exact rational base points `a0 = (-193/400, 0)` and `a_k = reflY (a0 + unitVec u_k)` for
   `u7 = 1/20, u8 = 7/40, u9 = 9/40` (rational stereographic parametrization `unitVec u` with
   `‖unitVec u‖ = 1`), giving the first 3 unit edges identically.
3. Parametrize `a1(t) = reflY (a9 + unitVec t)` (4th unit edge) and propagate a 5-step chain of
   unit-circle intersections `a6 → a2 → a4 → a3 → a5` (edges 5 through 14).
4. Close the 15th edge `dist (a5 t) (reflY (a1 t)) = 1` via 1D IVT (`intermediate_value_Icc`) on
   `[tLo, tHi] = [-21674547217/10^11, -216745472169/10^12]`: exact rational interval boxes certify
   `f(tLo) < 0 < f(tHi)` and `0 < d^2 < 4` (hence continuity and exact unit distances) uniformly
   on `[tLo, tHi]`.
5. Ten explicit integer linear functionals strictly separate each `a_i(t)` from the other 19
   points uniformly on `[tLo, tHi]` (checked over 6-digit integer-scaled boxes by `decide`);
   `reflY` symmetry extends this to all 20 points, proving both injectivity (20 distinct points)
   and `ConvexIndep` (via `AquiferMemo.not_mem_convexHull_of_linear_lt`).
-/
import FormalConjectures.ErdosProblems.«97»
import AquiferMemo.Plane

/-!
# Erdős Problem 97 (`variants.three_unit_distance`)

Constructs a 20-point strictly convex polygon in `ℝ²` in which every vertex has at least three
other vertices at unit distance.
-/

open EuclideanGeometry AquiferMemo

namespace Erdos97ThreeUnitDistance

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- ## Section 1: Plane primitives, reflection, unit circle intersection, and interval boxes -/

/-- Construct a point in `ℝ²` from its two coordinates. -/
noncomputable def pt (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma pt_zero (x y : ℝ) : (pt x y).ofLp 0 = x := rfl
@[simp] private lemma pt_one (x y : ℝ) : (pt x y).ofLp 1 = y := rfl

/-- Axis-aligned bounding box predicate for a point in `ℝ²`. -/
private def InBox (p : Plane) (x0 x1 y0 y1 : ℝ) : Prop :=
  x0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ x1 ∧ y0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ y1

private lemma inBox_mono {p : Plane} {x0 x1 y0 y1 x0' x1' y0' y1' : ℝ}
    (hp : InBox p x0 x1 y0 y1)
    (hx0 : x0' ≤ x0) (hx1 : x1 ≤ x1') (hy0 : y0' ≤ y0) (hy1 : y1 ≤ y1') :
    InBox p x0' x1' y0' y1' :=
  ⟨le_trans hx0 hp.1, le_trans hp.2.1 hx1, le_trans hy0 hp.2.2.1, le_trans hp.2.2.2 hy1⟩

private lemma inBox_reflY {p : Plane} {x0 x1 y0 y1 : ℝ}
    (hp : InBox p x0 x1 y0 y1) : InBox (reflY p) (-x1) (-x0) y0 y1 := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  exact ⟨by simp; linarith, by simp; linarith, h3, h4⟩

private lemma unitVec_x_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    (1 - a ^ 2) / (1 + a ^ 2) ≤ (1 - b ^ 2) / (1 + b ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma unitVec_y_mono {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    2 * a / (1 + a ^ 2) ≤ 2 * b / (1 + b ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ 1 - a * b := by nlinarith
  nlinarith

private lemma unitCircleInter_inBox_neg_neg {p q : Plane}
    {px0 px1 py0 py1 qx0 qx1 qy0 qy1 h0 h1 x0 x1 y0 y1 : ℝ}
    (hp : InBox p px0 px1 py0 py1) (hq : InBox q qx0 qx1 qy0 qy1)
    (hdx1 : qx1 - px0 ≤ 0) (hdy1 : qy1 - py0 ≤ 0)
    (hd20 : 0 < (qx1 - px0) ^ 2 + (qy1 - py0) ^ 2)
    (hh0pos : 0 < h0)
    (hh0 : (h0 ^ 2 + 1 / 4) * ((qx0 - px1) ^ 2 + (qy0 - py1) ^ 2) ≤ 1)
    (hh1 : 1 ≤ (h1 ^ 2 + 1 / 4) * ((qx1 - px0) ^ 2 + (qy1 - py0) ^ 2))
    (hh1nn : 0 ≤ h1)
    (hx0 : x0 ≤ (px0 + qx0) / 2 + (qy0 - py1) * h1)
    (hx1 : (px1 + qx1) / 2 + (qy1 - py0) * h0 ≤ x1)
    (hy0 : y0 ≤ (py0 + qy0) / 2 - (qx1 - px0) * h0)
    (hy1 : (py1 + qy1) / 2 - (qx0 - px1) * h1 ≤ y1) :
    InBox (unitCircleInter p q) x0 x1 y0 y1 ∧ 0 < dist p q ^ 2 ∧ dist p q ^ 2 < 4 := by
  rcases hp with ⟨hpx0, hpx1, hpy0, hpy1⟩
  rcases hq with ⟨hqx0, hqx1, hqy0, hqy1⟩
  set dx := q.ofLp 0 - p.ofLp 0
  set dy := q.ofLp 1 - p.ofLp 1
  set d2 := dx ^ 2 + dy ^ 2
  set d20 := (qx1 - px0) ^ 2 + (qy1 - py0) ^ 2
  set d21 := (qx0 - px1) ^ 2 + (qy0 - py1) ^ 2
  have hdx_lo : qx0 - px1 ≤ dx := by linarith
  have hdx_hi : dx ≤ qx1 - px0 := by linarith
  have hdy_lo : qy0 - py1 ≤ dy := by linarith
  have hdy_hi : dy ≤ qy1 - py0 := by linarith
  have hd2_lo : d20 ≤ d2 := by nlinarith only [hdx_lo, hdx_hi, hdx1, hdy_lo, hdy_hi, hdy1]
  have hd2_hi : d2 ≤ d21 := by nlinarith only [hdx_lo, hdx_hi, hdx1, hdy_lo, hdy_hi, hdy1]
  have hd2_pos : 0 < d2 := lt_of_lt_of_le hd20 hd2_lo
  have hd21_pos : 0 < d21 := lt_of_lt_of_le hd2_pos hd2_hi
  have hd21_lt4 : d21 < 4 := by nlinarith only [hh0, hh0pos, hd21_pos]
  have hd2_lt4 : d2 < 4 := lt_of_le_of_lt hd2_hi hd21_lt4
  have hdist : dist p q ^ 2 = d2 := by rw [dist_sq_plane_eq]; simp only [d2, dx, dy]; ring
  set h := Real.sqrt (1 / d2 - 1 / 4)
  have hrad_nn : 0 ≤ 1 / d2 - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hd2_pos]; linarith
  have hhsq : h ^ 2 = 1 / d2 - 1 / 4 := Real.sq_sqrt hrad_nn
  have hh_lo_sq : h0 ^ 2 ≤ h ^ 2 := by
    rw [hhsq]
    have : h0 ^ 2 * d2 ≤ 1 - d2 / 4 := by nlinarith only [hh0, hd2_hi]
    have := (le_div_iff₀ hd2_pos).mpr this
    have heq : (1 - d2 / 4) / d2 = 1 / d2 - 1 / 4 := by field_simp
    linarith
  have hh_hi_sq : h ^ 2 ≤ h1 ^ 2 := by
    rw [hhsq]
    have : 1 - d2 / 4 ≤ h1 ^ 2 * d2 := by nlinarith only [hh1, hd2_lo]
    have := (div_le_iff₀ hd2_pos).mpr this
    have heq : (1 - d2 / 4) / d2 = 1 / d2 - 1 / 4 := by field_simp
    linarith
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hh_lo : h0 ≤ h := by nlinarith only [hh_lo_sq, hh0pos, hh_nn]
  have hh_hi : h ≤ h1 := by nlinarith only [hh_hi_sq, hh1nn, hh_nn]
  have hdyh_lo : (qy0 - py1) * h1 ≤ dy * h := by
    nlinarith only [hdy_lo, hdy_hi, hdy1, hh0pos, hh_lo, hh_hi]
  have hdyh_hi : dy * h ≤ (qy1 - py0) * h0 := by
    nlinarith only [hdy_lo, hdy_hi, hdy1, hh0pos, hh_lo, hh_hi]
  have hdxh_lo : (qx0 - px1) * h1 ≤ dx * h := by
    nlinarith only [hdx_lo, hdx_hi, hdx1, hh0pos, hh_lo, hh_hi]
  have hdxh_hi : dx * h ≤ (qx1 - px0) * h0 := by
    nlinarith only [hdx_lo, hdx_hi, hdx1, hh0pos, hh_lo, hh_hi]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hdist ▸ hd2_pos, hdist ▸ hd2_lt4⟩ <;>
    simp only [unitCircleInter, WithLp.equiv_symm_apply, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

private lemma unitCircleInter_inBox_pos_neg {p q : Plane}
    {px0 px1 py0 py1 qx0 qx1 qy0 qy1 h0 h1 x0 x1 y0 y1 : ℝ}
    (hp : InBox p px0 px1 py0 py1) (hq : InBox q qx0 qx1 qy0 qy1)
    (hdx0 : 0 ≤ qx0 - px1) (hdy1 : qy1 - py0 ≤ 0)
    (hd20 : 0 < (qx0 - px1) ^ 2 + (qy1 - py0) ^ 2)
    (hh0pos : 0 < h0)
    (hh0 : (h0 ^ 2 + 1 / 4) * ((qx1 - px0) ^ 2 + (qy0 - py1) ^ 2) ≤ 1)
    (hh1 : 1 ≤ (h1 ^ 2 + 1 / 4) * ((qx0 - px1) ^ 2 + (qy1 - py0) ^ 2))
    (hh1nn : 0 ≤ h1)
    (hx0 : x0 ≤ (px0 + qx0) / 2 + (qy0 - py1) * h1)
    (hx1 : (px1 + qx1) / 2 + (qy1 - py0) * h0 ≤ x1)
    (hy0 : y0 ≤ (py0 + qy0) / 2 - (qx1 - px0) * h1)
    (hy1 : (py1 + qy1) / 2 - (qx0 - px1) * h0 ≤ y1) :
    InBox (unitCircleInter p q) x0 x1 y0 y1 ∧ 0 < dist p q ^ 2 ∧ dist p q ^ 2 < 4 := by
  rcases hp with ⟨hpx0, hpx1, hpy0, hpy1⟩
  rcases hq with ⟨hqx0, hqx1, hqy0, hqy1⟩
  set dx := q.ofLp 0 - p.ofLp 0
  set dy := q.ofLp 1 - p.ofLp 1
  set d2 := dx ^ 2 + dy ^ 2
  set d20 := (qx0 - px1) ^ 2 + (qy1 - py0) ^ 2
  set d21 := (qx1 - px0) ^ 2 + (qy0 - py1) ^ 2
  have hdx_lo : qx0 - px1 ≤ dx := by linarith
  have hdx_hi : dx ≤ qx1 - px0 := by linarith
  have hdy_lo : qy0 - py1 ≤ dy := by linarith
  have hdy_hi : dy ≤ qy1 - py0 := by linarith
  have hd2_lo : d20 ≤ d2 := by nlinarith only [hdx_lo, hdx_hi, hdx0, hdy_lo, hdy_hi, hdy1]
  have hd2_hi : d2 ≤ d21 := by nlinarith only [hdx_lo, hdx_hi, hdx0, hdy_lo, hdy_hi, hdy1]
  have hd2_pos : 0 < d2 := lt_of_lt_of_le hd20 hd2_lo
  have hd21_pos : 0 < d21 := lt_of_lt_of_le hd2_pos hd2_hi
  have hd21_lt4 : d21 < 4 := by nlinarith only [hh0, hh0pos, hd21_pos]
  have hd2_lt4 : d2 < 4 := lt_of_le_of_lt hd2_hi hd21_lt4
  have hdist : dist p q ^ 2 = d2 := by rw [dist_sq_plane_eq]; simp only [d2, dx, dy]; ring
  set h := Real.sqrt (1 / d2 - 1 / 4)
  have hrad_nn : 0 ≤ 1 / d2 - 1 / 4 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hd2_pos]; linarith
  have hhsq : h ^ 2 = 1 / d2 - 1 / 4 := Real.sq_sqrt hrad_nn
  have hh_lo_sq : h0 ^ 2 ≤ h ^ 2 := by
    rw [hhsq]
    have : h0 ^ 2 * d2 ≤ 1 - d2 / 4 := by nlinarith only [hh0, hd2_hi]
    have := (le_div_iff₀ hd2_pos).mpr this
    have heq : (1 - d2 / 4) / d2 = 1 / d2 - 1 / 4 := by field_simp
    linarith
  have hh_hi_sq : h ^ 2 ≤ h1 ^ 2 := by
    rw [hhsq]
    have : 1 - d2 / 4 ≤ h1 ^ 2 * d2 := by nlinarith only [hh1, hd2_lo]
    have := (div_le_iff₀ hd2_pos).mpr this
    have heq : (1 - d2 / 4) / d2 = 1 / d2 - 1 / 4 := by field_simp
    linarith
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hh_lo : h0 ≤ h := by nlinarith only [hh_lo_sq, hh0pos, hh_nn]
  have hh_hi : h ≤ h1 := by nlinarith only [hh_hi_sq, hh1nn, hh_nn]
  have hdyh_lo : (qy0 - py1) * h1 ≤ dy * h := by
    nlinarith only [hdy_lo, hdy_hi, hdy1, hh0pos, hh_lo, hh_hi]
  have hdyh_hi : dy * h ≤ (qy1 - py0) * h0 := by
    nlinarith only [hdy_lo, hdy_hi, hdy1, hh0pos, hh_lo, hh_hi]
  have hdxh_lo : (qx0 - px1) * h0 ≤ dx * h := by
    nlinarith only [hdx_lo, hdx_hi, hdx0, hh0pos, hh_lo, hh_hi]
  have hdxh_hi : dx * h ≤ (qx1 - px0) * h1 := by
    nlinarith only [hdx_lo, hdx_hi, hdx0, hh0pos, hh_lo, hh_hi]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hdist ▸ hd2_pos, hdist ▸ hd2_lt4⟩ <;>
    simp only [unitCircleInter, WithLp.equiv_symm_apply, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

/- ## Section 2: Exact rational seed and 1D chain construction -/

private noncomputable def tLo : ℝ := (-(21674547217 : ℝ) / 100000000000)
private noncomputable def tHi : ℝ := (-(216745472169 : ℝ) / 1000000000000)

private noncomputable def a0 : Plane := pt (-193 / 400) 0
private noncomputable def a7 : Plane := reflY (a0 + unitVec (1 / 20))
private noncomputable def a8 : Plane := reflY (a0 + unitVec (7 / 40))
private noncomputable def a9 : Plane := reflY (a0 + unitVec (9 / 40))

private lemma inBox_a0 : InBox a0 (-(193 : ℝ) / 400) (-(193 : ℝ) / 400) (0 : ℝ) (0 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a0]

private lemma inBox_a7 : InBox a7 (-(82207 : ℝ) / 160400) (-(82207 : ℝ) / 160400) ((40 : ℝ) / 401) ((40 : ℝ) / 401) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a7, a0, unitVec] <;> norm_num

private lemma inBox_a8 : InBox a8 (-(302143 : ℝ) / 659600) (-(302143 : ℝ) / 659600) ((560 : ℝ) / 1649) ((560 : ℝ) / 1649) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a8, a0, unitVec] <;> norm_num

private lemma inBox_a9 : InBox a9 (-(283167 : ℝ) / 672400) (-(283167 : ℝ) / 672400) ((720 : ℝ) / 1681) ((720 : ℝ) / 1681) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a9, a0, unitVec] <;> norm_num

private noncomputable def a1 (t : ℝ) : Plane := reflY (a9 + unitVec t)
private noncomputable def a6 (t : ℝ) : Plane := unitCircleInter (reflY a7) (reflY (a1 t))
private noncomputable def a2 (t : ℝ) : Plane := unitCircleInter (reflY a8) (reflY (a6 t))
private noncomputable def a4 (t : ℝ) : Plane := unitCircleInter (reflY a9) (reflY (a2 t))
private noncomputable def a3 (t : ℝ) : Plane := unitCircleInter (reflY a7) (reflY (a4 t))
private noncomputable def a5 (t : ℝ) : Plane := unitCircleInter (reflY a8) (reflY (a3 t))

private noncomputable def gapFn (t : ℝ) : ℝ := dist (a5 t) (reflY (a1 t)) ^ 2 - 1

private lemma inBox_a1 {t x0 x1 y0 y1 : ℝ} (t0 t1 : ℝ)
    (ht0 : -1 ≤ t0) (h1 : t0 ≤ t) (h2 : t ≤ t1) (ht1 : t1 ≤ 0)
    (hx0 : (x0 + (-(283167 : ℝ) / 672400)) * (1 + t1 ^ 2) + (1 - t1 ^ 2) ≤ 0)
    (hx1 : 0 ≤ (x1 + (-(283167 : ℝ) / 672400)) * (1 + t0 ^ 2) + (1 - t0 ^ 2))
    (hy0 : (y0 - ((720 : ℝ) / 1681)) * (1 + t0 ^ 2) ≤ 2 * t0)
    (hy1 : 2 * t1 ≤ (y1 - ((720 : ℝ) / 1681)) * (1 + t1 ^ 2)) :
    InBox (a1 t) x0 x1 y0 y1 := by
  have ha9x : a9.ofLp 0 = (-(283167 : ℝ) / 672400) := by simp [a9, a0, unitVec]; norm_num
  have ha9y : a9.ofLp 1 = ((720 : ℝ) / 1681) := by simp [a9, a0, unitVec]; norm_num
  have hux_lo := unitVec_x_mono h1 (le_trans h2 ht1)
  have hux_hi := unitVec_x_mono h2 ht1
  have huy_lo := unitVec_y_mono ht0 h1 (le_trans h2 ht1)
  have huy_hi := unitVec_y_mono (le_trans ht0 h1) h2 ht1
  have hd0 : 0 < 1 + t0 ^ 2 := by positivity
  have hd1 : 0 < 1 + t1 ^ 2 := by positivity
  have hx0' : x0 ≤ -((-(283167 : ℝ) / 672400) + (1 - t1 ^ 2) / (1 + t1 ^ 2)) := by
    have : (1 - t1 ^ 2) / (1 + t1 ^ 2) ≤ -(x0 + (-(283167 : ℝ) / 672400)) := by
      rw [div_le_iff₀ hd1]; linarith
    linarith
  have hx1' : -((-(283167 : ℝ) / 672400) + (1 - t0 ^ 2) / (1 + t0 ^ 2)) ≤ x1 := by
    have : -(x1 + (-(283167 : ℝ) / 672400)) ≤ (1 - t0 ^ 2) / (1 + t0 ^ 2) := by
      rw [le_div_iff₀ hd0]; linarith
    linarith
  have hy0' : y0 ≤ ((720 : ℝ) / 1681) + 2 * t0 / (1 + t0 ^ 2) := by
    have : y0 - ((720 : ℝ) / 1681) ≤ 2 * t0 / (1 + t0 ^ 2) := by
      rw [le_div_iff₀ hd0]; linarith
    linarith
  have hy1' : ((720 : ℝ) / 1681) + 2 * t1 / (1 + t1 ^ 2) ≤ y1 := by
    have : 2 * t1 / (1 + t1 ^ 2) ≤ y1 - ((720 : ℝ) / 1681) := by
      rw [div_le_iff₀ hd1]; linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [a1, unitVec, ha9x, ha9y] <;>
    linarith

/- ## Section 3: Exact rational interval certificates and 1D IVT -/

private lemma uni_a1 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a1 t) (-(244564963931 : ℝ) / 500000000000) (-(24456496393 : ℝ) / 50000000000) ((285531 : ℝ) / 20000000) ((7138275001 : ℝ) / 500000000000) := by
  refine inBox_a1 tLo tHi ?_ ?_ ?_ ?_
    (by simp only [tHi]; norm_num) (by simp only [tLo]; norm_num)
    (by simp only [tLo]; norm_num) (by simp only [tHi]; norm_num)
  · simp only [tLo]; norm_num
  · exact ht.1
  · exact ht.2
  · simp only [tHi]; norm_num

private lemma uni_a6 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a6 t) (-(46279046501 : ℝ) / 100000000000) (-(9255809299 : ℝ) / 20000000000) ((641244101 : ℝ) / 2000000000) ((16031102527 : ℝ) / 50000000000) ∧
    0 < dist (reflY a7) (reflY (a1 t)) ^ 2 ∧
    dist (reflY a7) (reflY (a1 t)) ^ 2 < 4 := by
  exact unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY (uni_a1 ht))
    (h0 := ((563686521847 : ℝ) / 50000000000)) (h1 := ((563686521863 : ℝ) / 50000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma uni_a2 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a2 t) (-(1019907967 : ℝ) / 2000000000) (-(5099539787 : ℝ) / 10000000000) ((1733247 : ℝ) / 19531250) ((443711251 : ℝ) / 5000000000) ∧
    0 < dist (reflY a8) (reflY (a6 t)) ^ 2 ∧
    dist (reflY a8) (reflY (a6 t)) ^ 2 < 4 := by
  exact unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY ((uni_a6 ht).1))
    (h0 := ((511328496179 : ℝ) / 10000000000)) (h1 := ((255664248787 : ℝ) / 5000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma uni_a4 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a4 t) (-(486892941 : ℝ) / 1000000000) (-(486892913 : ℝ) / 1000000000) ((293543 : ℝ) / 31250000) ((2348349 : ℝ) / 250000000) ∧
    0 < dist (reflY a9) (reflY (a2 t)) ^ 2 ∧
    dist (reflY a9) (reflY (a2 t)) ^ 2 < 4 := by
  exact unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a9) (inBox_reflY ((uni_a2 ht).1))
    (h0 := ((175299357 : ℝ) / 62500000)) (h1 := ((2804789753 : ℝ) / 1000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma uni_a3 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a3 t) (-(46131173 : ℝ) / 100000000) (-(46131121 : ℝ) / 100000000) ((6541081 : ℝ) / 20000000) ((8176361 : ℝ) / 25000000) ∧
    0 < dist (reflY a7) (reflY (a4 t)) ^ 2 ∧
    dist (reflY a7) (reflY (a4 t)) ^ 2 < 4 := by
  exact unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY ((uni_a4 ht).1))
    (h0 := ((42542869 : ℝ) / 4000000)) (h1 := ((1063572031 : ℝ) / 100000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma uni_a5 {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    InBox (a5 t) (-(31783 : ℝ) / 62500) (-(508459 : ℝ) / 1000000) ((20787 : ℝ) / 250000) ((83199 : ℝ) / 1000000) ∧
    0 < dist (reflY a8) (reflY (a3 t)) ^ 2 ∧
    dist (reflY a8) (reflY (a3 t)) ^ 2 < 4 := by
  exact unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY ((uni_a3 ht).1))
    (h0 := ((15434453 : ℝ) / 200000)) (h1 := ((7717529 : ℝ) / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma lo_a1 :
    InBox (a1 tLo) (-(1222824819651986243686742311 : ℝ) / 2500000000000000000000000000) (-(4891299278607944974746969243 : ℝ) / 10000000000000000000000000000) ((3569137500023583808641959 : ℝ) / 250000000000000000000000000) ((142765500000943352345678361 : ℝ) / 10000000000000000000000000000) := by
  refine inBox_a1 tLo tLo ?_ ?_ ?_ ?_
    (by simp only [tLo]; norm_num) (by simp only [tLo]; norm_num)
    (by simp only [tLo]; norm_num) (by simp only [tLo]; norm_num)
  · simp only [tLo]; norm_num
  · exact le_rfl
  · exact le_rfl
  · simp only [tLo]; norm_num

private lemma lo_a6 :
    InBox (a6 tLo) (-(115697616245983826517986397 : ℝ) / 250000000000000000000000000) (-(28924404061495956629496599 : ℝ) / 62500000000000000000000000) ((80155512628997766376966067 : ℝ) / 250000000000000000000000000) ((32062205051599106550786427 : ℝ) / 100000000000000000000000000) := by
  exact (unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY (lo_a1))
    (h0 := ((11273730436984977852506617393 : ℝ) / 1000000000000000000000000000)) (h1 := ((1127373043698497785250661741 : ℝ) / 100000000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma lo_a2 :
    InBox (a2 tLo) (-(6374424762870730258964381 : ℝ) / 12500000000000000000000000) (-(25497699051482921035857511 : ℝ) / 50000000000000000000000000) ((354968992561915063371741 : ℝ) / 4000000000000000000000000) ((177484496280957531685871 : ℝ) / 2000000000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY (lo_a6))
    (h0 := ((5113284967503010372341239867 : ℝ) / 100000000000000000000000000)) (h1 := ((1278321241875752593085310157 : ℝ) / 25000000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma lo_a4 :
    InBox (a4 tLo) (-(121723231757993534648603 : ℝ) / 250000000000000000000000) (-(486892927031974138594409 : ℝ) / 1000000000000000000000000) ((4696693110353254919867 : ℝ) / 500000000000000000000000) ((1174173277588313729967 : ℝ) / 125000000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a9) (inBox_reflY (lo_a2))
    (h0 := ((350598716416632359609557 : ℝ) / 125000000000000000000000)) (h1 := ((2804789731333058876876459 : ℝ) / 1000000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma lo_a3 :
    InBox (a3 tLo) (-(5766393366830087053153 : ℝ) / 12500000000000000000000) (-(23065573467320348212609 : ℝ) / 50000000000000000000000) ((6541084946852221324331 : ℝ) / 20000000000000000000000) ((1635271236713055331083 : ℝ) / 5000000000000000000000) := by
  exact (unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY (lo_a4))
    (h0 := ((1063571880721809088837483 : ℝ) / 100000000000000000000000)) (h1 := ((212714376144361817767503 : ℝ) / 20000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma lo_a5 :
    InBox (a5 tLo) (-(127123458401416038159 : ℝ) / 250000000000000000000) (-(508493833605664152627 : ℝ) / 1000000000000000000000) ((20793449092788352821 : ℝ) / 250000000000000000000) ((83173796371153411291 : ℝ) / 1000000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY (lo_a3))
    (h0 := ((3086951691422967400103 : ℝ) / 40000000000000000000)) (h1 := ((77173792285574185002953 : ℝ) / 1000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma hi_a1 :
    InBox (a1 tHi) (-(4891299278615854208582351251 : ℝ) / 10000000000000000000000000000) (-(3913039422892683366865881 : ℝ) / 8000000000000000000000000) ((142765500018331648925996249 : ℝ) / 10000000000000000000000000000) ((114212400014665319140797 : ℝ) / 8000000000000000000000000) := by
  refine inBox_a1 tHi tHi ?_ ?_ ?_ ?_
    (by simp only [tHi]; norm_num) (by simp only [tHi]; norm_num)
    (by simp only [tHi]; norm_num) (by simp only [tHi]; norm_num)
  · simp only [tHi]; norm_num
  · exact le_rfl
  · exact le_rfl
  · simp only [tHi]; norm_num

private lemma hi_a6 :
    InBox (a6 tHi) (-(231395232492242363030093781 : ℝ) / 500000000000000000000000000) (-(231395232492242363030093779 : ℝ) / 500000000000000000000000000) ((320622050513564989244729519 : ℝ) / 1000000000000000000000000000) ((320622050513564989244729521 : ℝ) / 1000000000000000000000000000) := by
  exact (unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY (hi_a1))
    (h0 := ((1127373043722537798430828253 : ℝ) / 100000000000000000000000000)) (h1 := ((11273730437225377984308282547 : ℝ) / 1000000000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma hi_a2 :
    InBox (a2 tHi) (-(50995398103001906029372147 : ℝ) / 100000000000000000000000000) (-(25497699051500953014686061 : ℝ) / 50000000000000000000000000) ((887422481418704235012201 : ℝ) / 10000000000000000000000000) ((1774844962837408470024407 : ℝ) / 20000000000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY (hi_a6))
    (h0 := ((2556642483426342499645994439 : ℝ) / 50000000000000000000000000)) (h1 := ((5113284966852684999291989639 : ℝ) / 100000000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma hi_a4 :
    InBox (a4 tHi) (-(486892927031404429148183 : ℝ) / 1000000000000000000000000) (-(24344646351570221457409 : ℝ) / 50000000000000000000000) ((9393386219471656567787 : ℝ) / 1000000000000000000000000) ((9393386219471656567789 : ℝ) / 1000000000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a9) (inBox_reflY (hi_a2))
    (h0 := ((2804789731343406886647533 : ℝ) / 1000000000000000000000000)) (h1 := ((175299358208962930415471 : ℝ) / 62500000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma hi_a3 :
    InBox (a3 tHi) (-(46131146934604853193851 : ℝ) / 100000000000000000000000) (-(11532786733651213298461 : ℝ) / 25000000000000000000000) ((32705424734414667731389 : ℝ) / 100000000000000000000000) ((16352712367207333865697 : ℝ) / 50000000000000000000000) := by
  exact (unitCircleInter_inBox_neg_neg (inBox_reflY inBox_a7) (inBox_reflY (hi_a4))
    (h0 := ((1063571880706562009987991 : ℝ) / 100000000000000000000000)) (h1 := ((1063571880706562009988023 : ℝ) / 100000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma hi_a5 :
    InBox (a5 tHi) (-(508493833605131876191 : ℝ) / 1000000000000000000000) (-(508493833605131876181 : ℝ) / 1000000000000000000000) ((1663475927382941307 : ℝ) / 20000000000000000000) ((41586898184573532679 : ℝ) / 500000000000000000000) := by
  exact (unitCircleInter_inBox_pos_neg (inBox_reflY inBox_a8) (inBox_reflY (hi_a3))
    (h0 := ((15434758458992758877917 : ℝ) / 200000000000000000000)) (h1 := ((77173792294963794389979 : ℝ) / 1000000000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma gapFn_tLo_neg : gapFn tLo < 0 := by
  have h5 := lo_a5
  have h1 := inBox_reflY lo_a1
  rcases h5 with ⟨h5x0, h5x1, h5y0, h5y1⟩
  rcases h1 with ⟨h1x0, h1x1, h1y0, h1y1⟩
  rw [gapFn, dist_sq_plane_eq]
  have hdx_hi : (a5 tLo).ofLp 0 - (reflY (a1 tLo)).ofLp 0 ≤
      (-(508493833605664152627 : ℝ) / 1000000000000000000000) - ((4891299278607944974746969243 : ℝ) / 10000000000000000000000000000) := by linarith
  have hdx_lo : (-(127123458401416038159 : ℝ) / 250000000000000000000) - ((1222824819651986243686742311 : ℝ) / 2500000000000000000000000000) ≤
      (a5 tLo).ofLp 0 - (reflY (a1 tLo)).ofLp 0 := by linarith
  have hdy_lo : ((20793449092788352821 : ℝ) / 250000000000000000000) - ((142765500000943352345678361 : ℝ) / 10000000000000000000000000000) ≤
      (a5 tLo).ofLp 1 - (reflY (a1 tLo)).ofLp 1 := by linarith
  have hdy_hi : (a5 tLo).ofLp 1 - (reflY (a1 tLo)).ofLp 1 ≤
      ((83173796371153411291 : ℝ) / 1000000000000000000000) - ((3569137500023583808641959 : ℝ) / 250000000000000000000000000) := by linarith
  have hdx_neg : ((-(508493833605664152627 : ℝ) / 1000000000000000000000) - ((4891299278607944974746969243 : ℝ) / 10000000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have hdy_pos : (0 : ℝ) ≤ ((20793449092788352821 : ℝ) / 250000000000000000000) - ((142765500000943352345678361 : ℝ) / 10000000000000000000000000000) := by norm_num
  have hbd : ((-(127123458401416038159 : ℝ) / 250000000000000000000) - ((1222824819651986243686742311 : ℝ) / 2500000000000000000000000000) : ℝ) ^ 2 +
      (((83173796371153411291 : ℝ) / 1000000000000000000000) - ((3569137500023583808641959 : ℝ) / 250000000000000000000000000)) ^ 2 < 1 := by norm_num
  nlinarith

private lemma gapFn_tHi_pos : 0 < gapFn tHi := by
  have h5 := hi_a5
  have h1 := inBox_reflY hi_a1
  rcases h5 with ⟨h5x0, h5x1, h5y0, h5y1⟩
  rcases h1 with ⟨h1x0, h1x1, h1y0, h1y1⟩
  rw [gapFn, dist_sq_plane_eq]
  have hdx_hi : (a5 tHi).ofLp 0 - (reflY (a1 tHi)).ofLp 0 ≤
      (-(508493833605131876181 : ℝ) / 1000000000000000000000) - ((3913039422892683366865881 : ℝ) / 8000000000000000000000000) := by linarith
  have hdx_lo : (-(508493833605131876191 : ℝ) / 1000000000000000000000) - ((4891299278615854208582351251 : ℝ) / 10000000000000000000000000000) ≤
      (a5 tHi).ofLp 0 - (reflY (a1 tHi)).ofLp 0 := by linarith
  have hdy_lo : ((1663475927382941307 : ℝ) / 20000000000000000000) - ((114212400014665319140797 : ℝ) / 8000000000000000000000000) ≤
      (a5 tHi).ofLp 1 - (reflY (a1 tHi)).ofLp 1 := by linarith
  have hdy_hi : (a5 tHi).ofLp 1 - (reflY (a1 tHi)).ofLp 1 ≤
      ((41586898184573532679 : ℝ) / 500000000000000000000) - ((142765500018331648925996249 : ℝ) / 10000000000000000000000000000) := by linarith
  have hdx_neg : ((-(508493833605131876181 : ℝ) / 1000000000000000000000) - ((3913039422892683366865881 : ℝ) / 8000000000000000000000000) : ℝ) ≤ 0 := by norm_num
  have hdy_pos : (0 : ℝ) ≤ ((1663475927382941307 : ℝ) / 20000000000000000000) - ((114212400014665319140797 : ℝ) / 8000000000000000000000000) := by norm_num
  have hbd : (1 : ℝ) < ((-(508493833605131876181 : ℝ) / 1000000000000000000000) - ((3913039422892683366865881 : ℝ) / 8000000000000000000000000)) ^ 2 +
      (((1663475927382941307 : ℝ) / 20000000000000000000) - ((114212400014665319140797 : ℝ) / 8000000000000000000000000)) ^ 2 := by norm_num
  nlinarith

private lemma continuousOn_gapFn : ContinuousOn gapFn (Set.Icc tLo tHi) := by
  have hc1 : ContinuousOn a1 (Set.Icc tLo tHi) :=
    continuous_reflY.comp_continuousOn (continuousOn_const.add continuous_unitVec.continuousOn)
  have hc6 : ContinuousOn a6 (Set.Icc tLo tHi) :=
    continuousOn_unitCircleInter continuousOn_const (continuous_reflY.comp_continuousOn hc1)
      fun t ht => (uni_a6 ht).2.1
  have hc2 : ContinuousOn a2 (Set.Icc tLo tHi) :=
    continuousOn_unitCircleInter continuousOn_const (continuous_reflY.comp_continuousOn hc6)
      fun t ht => (uni_a2 ht).2.1
  have hc4 : ContinuousOn a4 (Set.Icc tLo tHi) :=
    continuousOn_unitCircleInter continuousOn_const (continuous_reflY.comp_continuousOn hc2)
      fun t ht => (uni_a4 ht).2.1
  have hc3 : ContinuousOn a3 (Set.Icc tLo tHi) :=
    continuousOn_unitCircleInter continuousOn_const (continuous_reflY.comp_continuousOn hc4)
      fun t ht => (uni_a3 ht).2.1
  have hc5 : ContinuousOn a5 (Set.Icc tLo tHi) :=
    continuousOn_unitCircleInter continuousOn_const (continuous_reflY.comp_continuousOn hc3)
      fun t ht => (uni_a5 ht).2.1
  exact ((continuous_dist.comp_continuousOn
    (hc5.prodMk (continuous_reflY.comp_continuousOn hc1))).pow 2).sub continuousOn_const

private lemma exists_root_gapFn : ∃ t ∈ Set.Icc tLo tHi, gapFn t = 0 := by
  have hle : tLo ≤ tHi := by simp only [tLo, tHi]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (gapFn tLo) (gapFn tHi) :=
    ⟨le_of_lt gapFn_tLo_neg, le_of_lt gapFn_tHi_pos⟩
  exact intermediate_value_Icc hle continuousOn_gapFn hmem

/- ## Section 4: Linear separation, ConvexIndep, and 3 unit distances per vertex -/

private noncomputable def linFunctional (nx ny : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun p := nx * p.ofLp 0 + ny * p.ofLp 1
  map_add' p q := by simp; ring
  map_smul' r p := by simp; ring

private lemma lin_lt_of_intBox {p q : Plane} {nx ny px0 px1 py0 py1 qx0 qx1 qy0 qy1 : ℤ}
    (hp : InBox p ((px0 : ℝ) / 1000000) ((px1 : ℝ) / 1000000)
      ((py0 : ℝ) / 1000000) ((py1 : ℝ) / 1000000))
    (hq : InBox q ((qx0 : ℝ) / 1000000) ((qx1 : ℝ) / 1000000)
      ((qy0 : ℝ) / 1000000) ((qy1 : ℝ) / 1000000))
    (hnx : nx ≤ 0)
    (h : nx * qx0 + (if ny ≤ 0 then ny * qy0 else ny * qy1) <
         nx * px1 + (if ny ≤ 0 then ny * py1 else ny * py0)) :
    linFunctional (nx : ℝ) (ny : ℝ) q < linFunctional (nx : ℝ) (ny : ℝ) p := by
  have hR : ((nx * qx0 + (if ny ≤ 0 then ny * qy0 else ny * qy1) : ℤ) : ℝ) <
      ((nx * px1 + (if ny ≤ 0 then ny * py1 else ny * py0) : ℤ) : ℝ) := by exact_mod_cast h
  have hnxR : (nx : ℝ) ≤ 0 := by exact_mod_cast hnx
  simp only [linFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  rcases hp with ⟨_, hpx1, hpy0, hpy1⟩
  rcases hq with ⟨hqx0, _, hqy0, hqy1⟩
  split_ifs at hR with hny
  · have hnyR : (ny : ℝ) ≤ 0 := by exact_mod_cast hny
    push_cast at hR
    nlinarith
  · have hnyR : (0 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast (le_of_not_ge hny)
    push_cast at hR
    nlinarith

/-- The 10 left vertices indexed by `Fin 10`. -/
private noncomputable def leftV (t : ℝ) : Fin 10 → Plane
  | 0 => a0
  | 1 => a1 t
  | 2 => a2 t
  | 3 => a3 t
  | 4 => a4 t
  | 5 => a5 t
  | 6 => a6 t
  | 7 => a7
  | 8 => a8
  | 9 => a9

/-- All 20 vertices: `0..9` are `leftV t k`, `10..19` are `reflY (leftV t (k - 10))`. -/
private noncomputable def allV (t : ℝ) (i : Fin 20) : Plane :=
  if h : i.val < 10 then leftV t ⟨i.val, h⟩
  else reflY (leftV t ⟨i.val - 10, by omega⟩)

/-- Swap left and right halves: `k ↔ k + 10 (mod 20)`. -/
private def swapIdx (i : Fin 20) : Fin 20 :=
  if h : i.val < 10 then ⟨i.val + 10, by omega⟩ else ⟨i.val - 10, by omega⟩

private lemma allV_swapIdx (t : ℝ) (i : Fin 20) : allV t (swapIdx i) = reflY (allV t i) := by
  unfold allV swapIdx
  by_cases h1 : i.val < 10
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬(i.val + 10 < 10) := by omega
    simp only [h2, ↓reduceDIte]
    congr 2
  · simp only [h1, ↓reduceDIte]
    have h2 : i.val - 10 < 10 := by omega
    simp only [h2, ↓reduceDIte, reflY_reflY]

private lemma swapIdx_swapIdx (i : Fin 20) : swapIdx (swapIdx i) = i := by
  ext
  unfold swapIdx
  by_cases h1 : i.val < 10
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬(i.val + 10 < 10) := by omega
    simp only [h2, ↓reduceDIte]; omega
  · simp only [h1, ↓reduceDIte]
    have h2 : i.val - 10 < 10 := by omega
    simp only [h2, ↓reduceDIte]; omega

private lemma swapIdx_injective : Function.Injective swapIdx :=
  Function.LeftInverse.injective swapIdx_swapIdx

/-- Integer-scaled (`10^6`) bounding boxes for the 10 left vertices on `[tLo, tHi]`. -/
private def cboxLeft : Fin 10 → ℤ × ℤ × ℤ × ℤ
  | 0 => (-482500, -482500, 0, 0)
  | 1 => (-489130, -489129, 14276, 14277)
  | 2 => (-509954, -509953, 88742, 88743)
  | 3 => (-461312, -461311, 327054, 327055)
  | 4 => (-486893, -486892, 9393, 9394)
  | 5 => (-508528, -508459, 83148, 83199)
  | 6 => (-462791, -462790, 320622, 320623)
  | 7 => (-512513, -512512, 99750, 99751)
  | 8 => (-458071, -458070, 339599, 339600)
  | 9 => (-421129, -421128, 428316, 428317)

/-- Integer-scaled (`10^6`) bounding boxes for all 20 vertices. -/
private def cboxTbl (i : Fin 20) : ℤ × ℤ × ℤ × ℤ :=
  if h : i.val < 10 then cboxLeft ⟨i.val, h⟩
  else
    let b := cboxLeft ⟨i.val - 10, by omega⟩
    (-b.2.1, -b.1, b.2.2.1, b.2.2.2)

/-- Separating outward integer normals for the 10 left vertices. -/
private def normTbl : Fin 10 → ℤ × ℤ
  | 0 => (-1, -100)
  | 1 => (-10, -3)
  | 2 => (-20, -5)
  | 3 => (-20, 5)
  | 4 => (-50, -23)
  | 5 => (-50, -14)
  | 6 => (-500, 113)
  | 7 => (-5, 1)
  | 8 => (-5, 2)
  | 9 => (-1, 5)

private lemma cboxLeft_spec {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) (i : Fin 10) :
    InBox (leftV t i) ((cboxLeft i).1 / 1000000) ((cboxLeft i).2.1 / 1000000)
      ((cboxLeft i).2.2.1 / 1000000) ((cboxLeft i).2.2.2 / 1000000) := by
  match i with
  | 0 => exact inBox_mono (inBox_a0) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 1 => exact inBox_mono (uni_a1 ht) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 2 => exact inBox_mono ((uni_a2 ht).1) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 3 => exact inBox_mono ((uni_a3 ht).1) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 4 => exact inBox_mono ((uni_a4 ht).1) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 5 => exact inBox_mono ((uni_a5 ht).1) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 6 => exact inBox_mono ((uni_a6 ht).1) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 7 => exact inBox_mono (inBox_a7) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 8 => exact inBox_mono (inBox_a8) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)
  | 9 => exact inBox_mono (inBox_a9) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num) (by dsimp [cboxLeft]; norm_num)

private lemma cboxTbl_spec {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) (j : Fin 20) :
    InBox (allV t j) (((cboxTbl j).1 : ℝ) / 1000000) (((cboxTbl j).2.1 : ℝ) / 1000000)
      (((cboxTbl j).2.2.1 : ℝ) / 1000000) (((cboxTbl j).2.2.2 : ℝ) / 1000000) := by
  unfold allV cboxTbl
  split_ifs with h
  · exact cboxLeft_spec ht ⟨j.val, h⟩
  · have hb := inBox_reflY (cboxLeft_spec ht ⟨j.val - 10, by omega⟩)
    simpa only [Int.cast_neg, neg_div] using hb

private lemma sepCheck_ok :
    ∀ i : Fin 10, (normTbl i).1 ≤ 0 ∧
      ∀ j : Fin 20, j.val ≠ i.val →
        let nx := (normTbl i).1
        let ny := (normTbl i).2
        let bi := cboxTbl ⟨i.val, by omega⟩
        let bj := cboxTbl j
        nx * bj.1 + (if ny ≤ 0 then ny * bj.2.2.1 else ny * bj.2.2.2) <
        nx * bi.2.1 + (if ny ≤ 0 then ny * bi.2.2.2 else ny * bi.2.2.1) := by
  decide

private lemma sep_left {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) (i : Fin 10) :
    ∃ f : Plane →ₗ[ℝ] ℝ, ∀ j : Fin 20, j ≠ ⟨i.val, by omega⟩ →
      f (allV t j) < f (allV t ⟨i.val, by omega⟩) := by
  refine ⟨linFunctional ((normTbl i).1 : ℝ) ((normTbl i).2 : ℝ), fun j hj => ?_⟩
  have hne : j.val ≠ i.val := fun h => hj (by ext; exact h)
  exact lin_lt_of_intBox (cboxTbl_spec ht ⟨i.val, by omega⟩) (cboxTbl_spec ht j)
    (sepCheck_ok i).1 ((sepCheck_ok i).2 j hne)

private lemma sep_all {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) (i : Fin 20) :
    ∃ f : Plane →ₗ[ℝ] ℝ, ∀ j : Fin 20, j ≠ i → f (allV t j) < f (allV t i) := by
  by_cases hi : i.val < 10
  · simpa using sep_left ht ⟨i.val, hi⟩
  · have hsw : (swapIdx i).val < 10 := by
      unfold swapIdx; simp only [hi, ↓reduceDIte]; omega
    obtain ⟨f, hf⟩ := sep_left ht ⟨(swapIdx i).val, hsw⟩
    refine ⟨f.comp reflY, fun j hj => ?_⟩
    simp only [LinearMap.comp_apply, ← allV_swapIdx]
    exact hf (swapIdx j) (swapIdx_injective.ne hj)

private lemma allV_injective {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    Function.Injective (allV t) := by
  intro j i hji
  by_contra hne
  obtain ⟨f, hf⟩ := sep_all ht i
  exact lt_irrefl _ (hji ▸ hf j hne)

private noncomputable def poly20 (t : ℝ) : Finset Plane :=
  Finset.univ.image (allV t)

private lemma poly20_convexIndep {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) :
    ConvexIndep (poly20 t : Set Plane) := by
  intro p hp
  simp only [Finset.mem_coe, poly20, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨i, rfl⟩
  obtain ⟨f, hf⟩ := sep_all ht i
  refine not_mem_convexHull_of_linear_lt f fun q hq => ?_
  rcases hq with ⟨hqA, hqne⟩
  simp only [Finset.mem_coe, poly20, Finset.mem_image, Finset.mem_univ, true_and] at hqA
  rcases hqA with ⟨j, rfl⟩
  exact hf j fun hji => hqne (by rw [hji]; exact Set.mem_singleton _)

private lemma has3_unit_of_triple {t : ℝ} (ht : t ∈ Set.Icc tLo tHi)
    (i j1 j2 j3 : Fin 20)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hd1 : dist (allV t i) (allV t j1) = 1)
    (hd2 : dist (allV t i) (allV t j2) = 1)
    (hd3 : dist (allV t i) (allV t j3) = 1) :
    ((poly20 t).filter fun q => dist (allV t i) q = 1).card ≥ 3 := by
  have hinj := allV_injective ht
  have hsub : ({allV t j1, allV t j2, allV t j3} : Finset Plane) ⊆
      (poly20 t).filter (fun q => dist (allV t i) q = 1) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_filter, poly20, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hq with rfl | rfl | rfl
    · exact ⟨⟨j1, rfl⟩, hd1⟩
    · exact ⟨⟨j2, rfl⟩, hd2⟩
    · exact ⟨⟨j3, rfl⟩, hd3⟩
  have hcard : ({allV t j1, allV t j2, allV t j3} : Finset Plane).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hinj.ne h23
    · simp [hinj.ne h12, hinj.ne h13]
  exact hcard ▸ Finset.card_le_card hsub

private lemma poly20_unit_distance {t : ℝ} (ht : t ∈ Set.Icc tLo tHi) (hgap : gapFn t = 0) :
    Erdos97.HasNUnitDistanceProperty 3 (poly20 t) := by
  have e07 : dist a0 (reflY a7) = 1 := by
    rw [a7, reflY_reflY, dist_comm, dist_add_unitVec]
  have e08 : dist a0 (reflY a8) = 1 := by
    rw [a8, reflY_reflY, dist_comm, dist_add_unitVec]
  have e09 : dist a0 (reflY a9) = 1 := by
    rw [a9, reflY_reflY, dist_comm, dist_add_unitVec]
  have e19 : dist (a1 t) (reflY a9) = 1 := by
    rw [a1, dist_reflY, dist_add_unitVec]
  have e67 : dist (a6 t) (reflY a7) = 1 :=
    dist_unitCircleInter_left (uni_a6 ht).2.1 (uni_a6 ht).2.2
  have e61 : dist (a6 t) (reflY (a1 t)) = 1 :=
    dist_unitCircleInter_right (uni_a6 ht).2.1 (uni_a6 ht).2.2
  have e28 : dist (a2 t) (reflY a8) = 1 :=
    dist_unitCircleInter_left (uni_a2 ht).2.1 (uni_a2 ht).2.2
  have e26 : dist (a2 t) (reflY (a6 t)) = 1 :=
    dist_unitCircleInter_right (uni_a2 ht).2.1 (uni_a2 ht).2.2
  have e49 : dist (a4 t) (reflY a9) = 1 :=
    dist_unitCircleInter_left (uni_a4 ht).2.1 (uni_a4 ht).2.2
  have e42 : dist (a4 t) (reflY (a2 t)) = 1 :=
    dist_unitCircleInter_right (uni_a4 ht).2.1 (uni_a4 ht).2.2
  have e37 : dist (a3 t) (reflY a7) = 1 :=
    dist_unitCircleInter_left (uni_a3 ht).2.1 (uni_a3 ht).2.2
  have e34 : dist (a3 t) (reflY (a4 t)) = 1 :=
    dist_unitCircleInter_right (uni_a3 ht).2.1 (uni_a3 ht).2.2
  have e58 : dist (a5 t) (reflY a8) = 1 :=
    dist_unitCircleInter_left (uni_a5 ht).2.1 (uni_a5 ht).2.2
  have e53 : dist (a5 t) (reflY (a3 t)) = 1 :=
    dist_unitCircleInter_right (uni_a5 ht).2.1 (uni_a5 ht).2.2
  have e51 : dist (a5 t) (reflY (a1 t)) = 1 := by
    have hsq : dist (a5 t) (reflY (a1 t)) ^ 2 = 1 := by unfold gapFn at hgap; linarith
    nlinarith [dist_nonneg (x := a5 t) (y := reflY (a1 t))]
  have sym : ∀ {x y : Plane}, dist x (reflY y) = 1 → dist y (reflY x) = 1 := fun h => by
    rw [← dist_reflY, reflY_reflY, dist_comm]; exact h
  have hleft : ∀ i : Fin 20, i.val < 10 →
      ((poly20 t).filter fun q => dist (allV t i) q = 1).card ≥ 3 := by
    intro i hi
    rcases i with ⟨v, hv⟩
    dsimp only at hi
    interval_cases v
    · exact has3_unit_of_triple ht 0 17 18 19 (by decide) (by decide) (by decide) e07 e08 e09
    · exact has3_unit_of_triple ht 1 15 16 19 (by decide) (by decide) (by decide)
        (sym e51) (sym e61) e19
    · exact has3_unit_of_triple ht 2 14 16 18 (by decide) (by decide) (by decide)
        (sym e42) e26 e28
    · exact has3_unit_of_triple ht 3 14 15 17 (by decide) (by decide) (by decide)
        e34 (sym e53) e37
    · exact has3_unit_of_triple ht 4 12 13 19 (by decide) (by decide) (by decide)
        e42 (sym e34) e49
    · exact has3_unit_of_triple ht 5 11 13 18 (by decide) (by decide) (by decide)
        e51 e53 e58
    · exact has3_unit_of_triple ht 6 11 12 17 (by decide) (by decide) (by decide)
        e61 (sym e26) e67
    · exact has3_unit_of_triple ht 7 10 13 16 (by decide) (by decide) (by decide)
        (sym e07) (sym e37) (sym e67)
    · exact has3_unit_of_triple ht 8 10 12 15 (by decide) (by decide) (by decide)
        (sym e08) (sym e28) (sym e58)
    · exact has3_unit_of_triple ht 9 10 11 14 (by decide) (by decide) (by decide)
        (sym e09) (sym e19) (sym e49)
  intro p hp
  simp only [poly20, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨i, rfl⟩
  by_cases hi : i.val < 10
  · exact hleft i hi
  · have hsw : (swapIdx i).val < 10 := by
      unfold swapIdx; simp only [hi, ↓reduceDIte]; omega
    have hcard := hleft (swapIdx i) hsw
    have hsub : ((poly20 t).filter fun q => dist (allV t (swapIdx i)) q = 1).image reflY ⊆
        (poly20 t).filter fun q => dist (allV t i) q = 1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqA, hqd⟩
      simp only [poly20, Finset.mem_image, Finset.mem_univ, true_and] at hqA
      rcases hqA with ⟨j, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [poly20, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨swapIdx j, allV_swapIdx t j⟩
      · rw [allV_swapIdx] at hqd
        rw [← dist_reflY, reflY_reflY]; exact hqd
    calc 3 ≤ ((poly20 t).filter fun q => dist (allV t (swapIdx i)) q = 1).card := hcard
      _ = (((poly20 t).filter fun q => dist (allV t (swapIdx i)) q = 1).image reflY).card :=
          (Finset.card_image_of_injective _ reflY_injective).symm
      _ ≤ ((poly20 t).filter fun q => dist (allV t i) q = 1).card := Finset.card_le_card hsub

/-- Erdős 97 (`variants.three_unit_distance`): there exists a nonempty finite convex-independent
set of 20 points in `ℝ²` such that every vertex has at least 3 vertices at unit distance. -/
theorem erdos_97_three_unit_distance :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.Nonempty ∧ ConvexIndep (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Erdos97.HasNUnitDistanceProperty 3 A := by
  obtain ⟨t, ht, hgap⟩ := exists_root_gapFn
  exact ⟨poly20 t, ⟨allV t 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
    poly20_convexIndep ht, poly20_unit_distance ht hgap⟩

example : (@Erdos97.erdos_97.variants.three_unit_distance : _) = @erdos_97_three_unit_distance := rfl

end Erdos97ThreeUnitDistance
