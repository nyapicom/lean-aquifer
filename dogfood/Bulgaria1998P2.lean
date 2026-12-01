/-
Statement from Compfiles (Bulgaria1998P2.lean, Apache-2.0), restated with `theorem` so that the
Aquifer `check` tool can elaborate it. Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12,
by coordinates.
-/
import Mathlib
import AquiferMemo.Plane

/-!
# Bulgarian Mathematical Olympiad 1998, Problem 2

A convex quadrilateral ABCD has AD = CD and ∠DAB = ∠ABC < 90°.
The line through D and the midpoint of BC intersects line AB
in point E. Prove that ∠BEC = ∠DAC. (Note: The problem is valid
without the assumption ∠ABC < 90°.)
-/

/-
Proof sketch (coordinates).
1. Frame: A = (0, 0), B = (c, 0), C above the x-axis (memo `AquiferMemo.exists_plane_frame`).
2. ∠DAB = ∠ABC and C, D on the same side (convexity) give a unit vector (k, s), s > 0, with
   D = a (k, s), C = (c - b k, b s), where a = AD, b = BC.
3. AD = CD is (c - 2ak)(c - 2bk) = b (2a - b); the crossing diagonals give c > 2ak, c > 2bk,
   hence 2a > b (`alg_convex`).
4. E = (e, 0) with e (2a - b) = 2a (c - bk). Then E lies beyond B and
   2a · ⟪B - E, C - E⟫ = AC · BE · CE, while ⟪D - A, C - A⟫ = AC² / 2, so
   cos ∠BEC = AC / 2a = cos ∠DAC (`alg`). (EC is tangent to the circumcircle of ABC.)
-/

open scoped RealInnerProductSpace
open EuclideanGeometry Module

namespace Bulgaria1998P2Dogfood

/-- Crossing diagonals of the quadrilateral in the coordinates of the sketch. -/
theorem alg_convex (a b c k s t u : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (ht0 : 0 < t) (ht1 : t < 1) (hu1 : u < 1)
    (hx : t * (c - b * k) = c + u * (a * k - c)) (hy : t * (b * s) = u * (a * s)) :
    2 * a * k < c ∧ 2 * b * k < c := by
  have htb : t * b = u * a := by
    have : (t * b - u * a) * s = 0 := by linear_combination hy
    linarith [(mul_eq_zero.1 this).resolve_right hs.ne']
  set Z := a * c - 2 * a * b * k + b * c with hZ
  have htZ : t * Z = a * c := by linear_combination a * hx + (c - a * k) * htb
  have huZ : u * Z * a = b * c * a := by linear_combination Z * htb.symm + b * htZ
  have huZ' : u * Z = b * c := mul_right_cancel₀ ha.ne' huZ
  have hac : 0 < a * c := mul_pos ha hc
  have hZpos : 0 < Z := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le h]
  have h1 : a * c < Z := by nlinarith
  have h2 : b * c < Z := by nlinarith [mul_pos hb hc]
  constructor
  · nlinarith
  · nlinarith

/-- The algebra of the sketch: `cos ∠BEC = cos ∠DAC`. -/
theorem alg (a b c k s e τ nBE nCE nAC : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hks : k ^ 2 + s ^ 2 = 1)
    (h1 : (a * k - (c - b * k)) ^ 2 + (a * s - b * s) ^ 2 = a ^ 2)
    (hc1 : 2 * a * k < c) (hc2 : 2 * b * k < c)
    (he1 : e = a * k + τ * ((c + (c - b * k)) / 2 - a * k))
    (he2 : 0 = a * s + τ * (b * s / 2 - a * s))
    (hBE : 0 ≤ nBE) (hCE : 0 ≤ nCE) (hAC : 0 ≤ nAC)
    (hBE2 : nBE ^ 2 = (c - e) ^ 2) (hCE2 : nCE ^ 2 = (c - b * k - e) ^ 2 + (b * s) ^ 2)
    (hAC2 : nAC ^ 2 = (c - b * k) ^ 2 + (b * s) ^ 2) :
    (c - e) * (c - b * k - e) / (nBE * nCE) = (a * k * (c - b * k) + a * s * (b * s)) / (a * nAC) := by
  have hH : (c - 2 * a * k) * (c - 2 * b * k) = b * (2 * a - b) := by
    linear_combination h1 - (a - b) ^ 2 * hks
  have hw : 0 < 2 * a - b := by
    have : 0 < b * (2 * a - b) := by rw [← hH]; exact mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right this hb.le
  set w := 2 * a - b with hw_def
  set p := c - b * k with hp_def
  have hp : 0 < p := by
    rcases le_or_gt k 0 with hk | hk
    · nlinarith
    · nlinarith
  have hτ : τ * w = 2 * a := by
    have : (τ * w - 2 * a) * s = 0 := by linear_combination 2 * he2
    linarith [(mul_eq_zero.1 this).resolve_right hs.ne']
  have he : e * w = 2 * a * p := by
    linear_combination w * he1 + ((c + p) / 2 - a * k) * hτ
  have hce : (c - e) * w = -(b * (c - 2 * a * k)) := by linear_combination -he
  have hpe : (p - e) * w = -(p * b) := by linear_combination -he
  have hce0 : c - e < 0 := by
    have : (c - e) * w < 0 := by rw [hce]; nlinarith
    exact neg_of_mul_neg_left this hw.le
  have hpe0 : p - e < 0 := by
    have : (p - e) * w < 0 := by rw [hpe]; nlinarith
    exact neg_of_mul_neg_left this hw.le
  have hbs : 0 < b * s := mul_pos hb hs
  have hAC0 : 0 < nAC := by
    rcases hAC.lt_or_eq with h | h
    · exact h
    · rw [← h] at hAC2
      have : 0 < (b * s) ^ 2 := by positivity
      have := sq_nonneg p
      norm_num at hAC2
      linarith
  have hCE0 : 0 < nCE := by
    rcases hCE.lt_or_eq with h | h
    · exact h
    · rw [← h] at hCE2
      have : 0 < (b * s) ^ 2 := by positivity
      have := sq_nonneg (p - e)
      norm_num at hCE2
      linarith
  have hBE' : nBE = -(c - e) := by
    rw [← abs_of_neg hce0, ← Real.sqrt_sq_eq_abs, ← hBE2, Real.sqrt_sq hBE]
  have hin2 : a * k * p + a * s * (b * s) = nAC ^ 2 / 2 := by
    linear_combination (-1 / 2) * h1 + (a ^ 2 / 2) * hks - hAC2 / 2
  have key : 4 * a ^ 2 * p ^ 2 * b ^ 2 = (p ^ 2 + b ^ 2 * s ^ 2) * (p ^ 2 * b ^ 2 + b ^ 2 * s ^ 2 * w ^ 2) := by
    linear_combination b ^ 2 * (2 * a * b - 2 * a * c * k - b ^ 2 + 2 * b * c * k - c ^ 2) * hH -
      b ^ 2 * (4 * a ^ 2 * b ^ 2 * s ^ 2 + 4 * a ^ 2 * b ^ 2 - 8 * a ^ 2 * b * c * k + 4 * a ^ 2 * c ^ 2 -
        4 * a * b ^ 3 * s ^ 2 - 4 * a * b ^ 3 + 8 * a * b ^ 2 * c * k - 4 * a * b * c ^ 2 + b ^ 4 * k ^ 2 +
        b ^ 4 * s ^ 2 + b ^ 4 - 4 * b ^ 3 * c * k + 2 * b ^ 2 * c ^ 2) * hks
  have key2 : 4 * a ^ 2 * (p - e) ^ 2 = nAC ^ 2 * nCE ^ 2 := by
    have hw2 : w ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hw2
    rw [hAC2, hCE2]
    linear_combination key + (4 * a ^ 2 - (p ^ 2 + b ^ 2 * s ^ 2)) * ((p - e) * w - p * b) * hpe
  have hmain : 2 * a * ((c - e) * (p - e)) = nAC * (nBE * nCE) := by
    have h0 : 0 ≤ 2 * a * ((c - e) * (p - e)) := by
      have := mul_pos_of_neg_of_neg hce0 hpe0; positivity
    have h0' : 0 ≤ nAC * (nBE * nCE) := by positivity
    refine (pow_left_inj₀ h0 h0' two_ne_zero).1 ?_
    rw [show (nAC * (nBE * nCE)) ^ 2 = nBE ^ 2 * (nAC ^ 2 * nCE ^ 2) by ring, hBE2, ← key2]
    ring
  have hBE0 : 0 < nBE := by rw [hBE']; linarith
  rw [hin2, show nAC ^ 2 / 2 / (a * nAC) = nAC / (2 * a) by field_simp,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hmain

theorem bulgaria1998_p2
    (A B C D E M : EuclideanSpace ℝ (Fin 2))
    -- ABCD is a nondegenerate convex quadrilateral: its diagonals AC and BD
    -- cross at a point strictly inside both of them.
    (hABC : ¬ Collinear ℝ {A, B, C})
    (hConvex : ∃ Q, Sbtw ℝ A Q C ∧ Sbtw ℝ B Q D)
    (H1 : dist D A = dist D C)
    (H2 : ∠ D A B = ∠ A B C)
    (H3 : M = midpoint ℝ B C)
    (hEAB : Collinear ℝ {A, B, E})
    (hEDM : Collinear ℝ {D, M, E}) :
    ∠ B E C = ∠ D A C := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hAB : A ≠ B := by rintro rfl; exact hABC (by simp [collinear_pair])
  obtain ⟨X, Y, hXA, hYA, hXB, hYB, hYC, hin, hlm, hext⟩ :=
    AquiferMemo.exists_plane_frame A B C hAB
  set c := dist A B with hc_def
  have hc : 0 < c := dist_pos.2 hAB
  have hdist : ∀ p q : EuclideanSpace ℝ (Fin 2),
      dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := fun p q => by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), ← real_inner_self_eq_norm_sq, hin]; ring
  have hcos : ∀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2), Real.cos (∠ p₁ p₂ p₃) =
      ((X p₁ - X p₂) * (X p₃ - X p₂) + (Y p₁ - Y p₂) * (Y p₃ - Y p₂)) /
        (dist p₁ p₂ * dist p₃ p₂) := fun p₁ p₂ p₃ => by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hin,
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))]
  have hline : ∀ p q x : EuclideanSpace ℝ (Fin 2), x ∈ line[ℝ, p, q] →
      ∃ τ : ℝ, X x = X p + τ * (X q - X p) ∧ Y x = Y p + τ * (Y q - Y p) := by
    intro p q x hx
    obtain ⟨τ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hx
    exact ⟨τ, hlm p q τ⟩
  -- C is above AB
  have hYC0 : 0 < Y C := by
    refine lt_of_le_of_ne hYC fun h0 => hABC ?_
    have hC : C = AffineMap.lineMap A B (X C / c) := hext _ _
      (by rw [(hlm A B _).1, hXA, hXB]; field_simp; ring)
      (by rw [(hlm A B _).2, hYA, hYB, ← h0]; ring)
    have hs : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {C, A, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hs, hC]
    exact collinear_insert_of_mem_affineSpan_pair (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  -- the diagonals cross at Q
  obtain ⟨Q, hQ1, hQ2⟩ := hConvex
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hQt⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hQ1
  obtain ⟨⟨u, ⟨hu0, hu1⟩, hQu⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hQ2
  have hXQ := (hlm A C t).1
  have hYQ := (hlm A C t).2
  have hXQ' := (hlm B D u).1
  have hYQ' := (hlm B D u).2
  rw [hQt] at hXQ hYQ
  rw [hQu] at hXQ' hYQ'
  rw [hXA] at hXQ
  rw [hYA] at hYQ
  rw [hXB] at hXQ'
  rw [hYB] at hYQ'
  have hYD0 : 0 < Y D := by
    have h1 : 0 < u * Y D := by
      have : u * Y D = t * Y C := by linarith
      rw [this]; positivity
    exact pos_of_mul_pos_right h1 hu0.le
  -- the side lengths a = AD, b = BC
  set a := dist D A with ha_def
  set b := dist C B with hb_def
  have ha2 := hdist D A
  have hb2 := hdist C B
  rw [← ha_def, hXA, hYA] at ha2
  rw [← hb_def, hXB, hYB] at hb2
  have ha : 0 < a := by
    refine lt_of_le_of_ne dist_nonneg fun h => ?_
    rw [← h] at ha2; nlinarith
  have hb : 0 < b := by
    refine lt_of_le_of_ne dist_nonneg fun h => ?_
    rw [← h] at hb2; nlinarith
  -- ∠DAB = ∠ABC
  have h2 := congrArg Real.cos H2
  rw [hcos, hcos, hXA, hYA, hXB, hYB, dist_comm B A, ← hc_def,
    ← ha_def, ← hb_def, div_eq_div_iff (by positivity) (by positivity)] at h2
  have h2' : X D * b = (c - X C) * a := by
    have : (X D * b - (c - X C) * a) * (c * c) = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
  set k := X D / a with hk_def
  set s := Y D / a with hs_def
  have hXD : X D = a * k := by rw [hk_def]; field_simp
  have hYD : Y D = a * s := by rw [hs_def]; field_simp
  have hs : 0 < s := div_pos hYD0 ha
  have hks : k ^ 2 + s ^ 2 = 1 := by
    have : a ^ 2 * (k ^ 2 + s ^ 2 - 1) = 0 := by
      linear_combination (hXD ▸ hYD ▸ ha2 : a ^ 2 = (a * k - 0) ^ 2 + (a * s - 0) ^ 2).symm
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have hXC : X C = c - b * k := by
    have : (c - X C - b * k) * a = 0 := by rw [hXD] at h2'; linear_combination -h2'
    linarith [(mul_eq_zero.1 this).resolve_right ha.ne']
  have hYC' : Y C = b * s := by
    refine (pow_left_inj₀ hYC0.le (by positivity) two_ne_zero).1 ?_
    rw [hXC] at hb2
    linear_combination -hb2 - b ^ 2 * hks
  -- convexity
  have hx : t * (c - b * k) = c + u * (a * k - c) := by
    rw [hXC] at hXQ; rw [hXD] at hXQ'; linarith
  have hy : t * (b * s) = u * (a * s) := by
    rw [hYC'] at hYQ; rw [hYD] at hYQ'; linarith
  obtain ⟨hc1, hc2⟩ := alg_convex a b c k s t u ha hb hc hs ht0 ht1 hu1 hx hy
  -- AD = CD
  have h1 : (a * k - (c - b * k)) ^ 2 + (a * s - b * s) ^ 2 = a ^ 2 := by
    have := hdist D C
    rw [← H1, hXD, hYD, hXC, hYC'] at this
    linarith
  have hH : (c - 2 * a * k) * (c - 2 * b * k) = b * (2 * a - b) := by
    linear_combination h1 - (a - b) ^ 2 * hks
  have hw : 0 < 2 * a - b := by
    have : 0 < b * (2 * a - b) := by rw [← hH]; exact mul_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right this hb.le
  -- the midpoint M of BC
  have hM := hlm B C (⅟2)
  rw [← midpoint, ← H3, hXB, hYB, hXC, hYC', invOf_eq_inv] at hM
  obtain ⟨hXM, hYM⟩ := hM
  have hDM : D ≠ M := by
    intro h
    have := congrArg Y h
    rw [hYM, hYD] at this
    have : (2 * a - b) * s = 0 := by linear_combination 2 * this
    rcases mul_eq_zero.1 this with h | h <;> linarith
  -- E on AB and on DM
  obtain ⟨r, -, hYE⟩ := hline A B E
    (hEAB.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB)
  rw [hYA, hYB] at hYE
  obtain ⟨τ, hXE, hYE'⟩ := hline D M E
    (hEDM.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hDM)
  rw [hXD, hXM] at hXE
  rw [hYD, hYM] at hYE'
  have hYE0 : Y E = 0 := by rw [hYE]; ring
  have he1 : X E = a * k + τ * ((c + (c - b * k)) / 2 - a * k) := by rw [hXE]; ring
  have he2 : 0 = a * s + τ * (b * s / 2 - a * s) := by rw [← hYE0, hYE']; ring
  -- lengths
  have hBE2 := hdist B E
  rw [hXB, hYB, hYE0] at hBE2
  have hCE2 := hdist C E
  rw [hXC, hYC', hYE0] at hCE2
  have hAC2 := hdist C A
  rw [hXC, hYC', hXA, hYA] at hAC2
  have key := alg a b c k s (X E) τ (dist B E) (dist C E) (dist C A) ha hb hc hs hks h1 hc1 hc2
    he1 he2 dist_nonneg dist_nonneg dist_nonneg (by rw [hBE2]; ring) (by rw [hCE2]; ring)
    (by rw [hAC2]; ring)
  apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  rw [hcos, hcos, hXB, hYB, hYE0, hXA, hYA, hXC, hYC', hXD, hYD, ← ha_def]
  convert key using 2 <;> ring

end Bulgaria1998P2Dogfood
