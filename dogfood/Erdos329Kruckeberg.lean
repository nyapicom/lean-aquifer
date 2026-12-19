import FormalConjectures.ErdosProblems.«329»
import AquiferMemo.Sidon

/-!
次: `dogfood/Erdos329Kruckeberg.lean` の 2 節（Section 1: `sidon_card_Ioc_le`・`ratio_upper_case1`・
`ratio_upper_case2`・`ratio_lower`、Section 2: `extend_kruckeberg`・`exists_sidon_kruckeberg_bounds`）を
`lean-worker` (`Model="flash"`) で埋めて Finish へ進める。

Erdős 329 `variants.kruckeberg_1961` (Krückeberg 1961): there exists an infinite Sidon set
`A ⊆ ℕ` with `sidonUpperDensity A = limsup |A ∩ [1, N]| / √N = 1 / √2`.

Proof sketch (iterated sparse-scale Bose–Chowla blocks + Lindström upper bound on each block,
reusing `AquiferMemo.Sidon`):
1. Shifted Lindström bound (`sidon_card_Ioc_le`): for any Sidon set `A ⊆ ℕ` and `m, x : ℕ`,
   shifting `A ∩ (m, m + x]` down by `m` gives a Sidon subset of `[1, x]`
   (`AquiferMemo.isSidon_image_sub`, `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`), so
   `|A ∩ (m, m + x]| ≤ √x + x^(1/4) + 1`.
2. Step (`extend_kruckeberg`): given a finite Sidon set `A ⊆ [1, M]` (`1 ≤ M`) and scale index `k`,
   choose a prime `p ≥ (k + 8)^2 + (k + 8) * (M + 1) + 1`, set `m = p^2 - 1` and `M' = 2m`.
   Take a Bose–Chowla set `S ⊆ [0, m)` of size `p` (`AquiferMemo.exists_sidon_card_prime`),
   shift to `B = S + m ⊆ [m, 2m)` (`AquiferMemo.isSidon_image_add`), and drop elements `< m + M`
   (at most `M`) and elements with a neighbor within `M` above (`AquiferMemo.sidon_card_close_le`,
   at most `M`). The remaining `B'` has `p - 2M ≤ |B'| ≤ p`, and `A' = A ∪ B'` is Sidon
   (`AquiferMemo.isSidon_union_far`) with no elements in `(M, m + M)` and `p - 2M ≤ |A'| ≤ M + p`.
3. Iteration (`exists_sidon_kruckeberg_bounds`): start from `A₀ = ∅, M₀ = 1` and iterate step `k`
   to get `(A_k, M_k)` with `A = ⋃ k, A_k` Sidon (`AquiferMemo.isSidon_iUnion`) and
   `A ∩ [1, M_k] = A_k`. For `M_k < N ≤ M_{k+1} = 2m`:
   - If `N ≤ m`, `A ∩ [1, N] ⊆ A_k`, so `|A ∩ [1, N]| / √N ≤ (M_{k-1} + p_{k-1}) / √(2(p_{k-1}^2 - 1)) ≤ 1/√2 + 1/(k+7)`.
   - If `m < N = m + x` (`x ≤ m`), splitting at `m` and applying `sidon_card_Ioc_le` gives
     `|A ∩ [1, N]| / √N ≤ (M_k + √x + x^(1/4) + 1) / √(m + x) ≤ 1/√2 + 3/(k+8)`.
   - At `N = M_{k+1}`, `|A ∩ [1, M_{k+1}]| / √M_{k+1} ≥ (p_k - 2M_k) / √(2(p_k^2 - 1)) ≥ 1/√2 - 2/(k+8)`.
4. Conclude `sidonUpperDensity A = 1 / √2` by `Filter.limsup_le_of_le` and
   `Filter.le_limsup_of_frequently_le` (bounded above by `3` via
   `AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three`).
-/

open Filter

namespace Erdos329Kruckeberg

/- ### Section 1: Shifted Lindström bound and asymptotic ratio inequalities -/

/-- Shifted Lindström bound on `(m, m + x]`: any Sidon set `A ⊆ ℕ` satisfies
`|A ∩ (m, m + x]| ≤ √x + x^(1/4) + 1`. -/
lemma sidon_card_Ioc_le {A : Set ℕ} (hA : IsSidon A) (m x : ℕ) :
    ((A ∩ Set.Ioc m (m + x)).ncard : ℝ) ≤ √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  have hfin : (A ∩ Set.Ioc m (m + x)).Finite := (Set.finite_Ioc m (m + x)).inter_of_right A
  let S : Finset ℕ := hfin.toFinset
  have hS_mem : ∀ a, a ∈ S ↔ a ∈ A ∧ m < a ∧ a ≤ m + x := by
    intro a
    simp [S, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Ioc]
  have hS_sidon : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd
    rw [Finset.mem_coe, hS_mem] at ha hb hc hd
    exact hA a ha.1 b hb.1 c hc.1 d hd.1
  let T : Finset ℕ := S.image (· - m)
  have hT_sidon : IsSidon (T : Set ℕ) :=
    AquiferMemo.isSidon_image_sub S m hS_sidon fun a ha => by
      rw [hS_mem] at ha
      omega
  have hT_sub : T ⊆ Finset.Icc 1 x := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [hS_mem] at ha
    rw [Finset.mem_Icc]
    omega
  have hcard : (A ∩ Set.Ioc m (m + x)).ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change S.card = T.card
    symm
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rw [Finset.mem_coe, hS_mem] at ha hb
    omega
  rw [hcard]
  exact AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one T x hT_sidon hT_sub

/-- Upper ratio bound for the gap phase (`M_k < N ≤ m_{k+1}`):
`(M + p) / √(2(p^2 - 1)) ≤ 1/√2 + 1/(k + 8)`. -/
lemma ratio_upper_case1 {k M p : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) :
    ((M + p : ℕ) : ℝ) / √((2 * (p ^ 2 - 1) : ℕ) : ℝ) ≤ 1 / √2 + 1 / (k + 8 : ℝ) := by
  have hp73 : 73 ≤ p := by
    have hk : 8 ≤ k + 8 := by omega
    nlinarith
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hcast_den : ((2 * (p ^ 2 - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) ^ 2 - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp1]
    push_cast
    ring
  rw [hcast_den, Nat.cast_add]
  set K : ℝ := (k + 8 : ℝ)
  set P : ℝ := (p : ℝ)
  set mR : ℝ := (M : ℝ)
  have hKpos : 0 < K := by positivity
  have hP73 : 73 ≤ P := by dsimp [P]; exact_mod_cast hp73
  have hpR : K ^ 2 + K * (mR + 1) + 1 ≤ P := by
    dsimp [K, P, mR]
    exact_mod_cast hp
  have hP1 : 0 < P - 1 := by linarith
  have hsqrt2 : 1 ≤ √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hden_lb : √2 * (P - 1) ≤ √(2 * (P ^ 2 - 1)) := by
    have hsq : √2 * (P - 1) = √(2 * (P - 1) ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP1.le]
    rw [hsq]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hstep1 : (mR + P) / √(2 * (P ^ 2 - 1)) ≤ (mR + P) / (√2 * (P - 1)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
  have hstep2 : (mR + P) / (√2 * (P - 1)) = 1 / √2 + (mR + 1) / (√2 * (P - 1)) := by
    field_simp
    ring
  have hstep3 : (mR + 1) / (√2 * (P - 1)) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) hKpos, one_mul]
    have hKM : K * (mR + 1) ≤ P - 1 := by nlinarith
    nlinarith
  linarith

/-- Upper ratio bound inside the new block (`m < N = m + x ≤ 2m`):
`(M + √x + x^(1/4) + 1) / √(m + x) ≤ 1/√2 + 3/(k + 8)`. -/
lemma ratio_upper_case2 {k M p x : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) (hx : x ≤ p ^ 2 - 1) :
    ((M : ℝ) + √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1) / √(((p ^ 2 - 1) + x : ℕ) : ℝ) ≤
      1 / √2 + 3 / (k + 8 : ℝ) := by
  have hp73 : 73 ≤ p := by
    have hk : 8 ≤ k + 8 := by omega
    nlinarith
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hcast_den : (((p ^ 2 - 1) + x : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) + (x : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hp1]
    push_cast
    ring
  rw [hcast_den]
  set K : ℝ := (k + 8 : ℝ)
  set P : ℝ := (p : ℝ)
  set mR : ℝ := (M : ℝ)
  set X : ℝ := (x : ℝ)
  have hKpos : 0 < K := by positivity
  have hK8 : 8 ≤ K := by
    dsimp [K]
    norm_cast
    omega
  have hmRnn : 0 ≤ mR := Nat.cast_nonneg M
  have hXnn : 0 ≤ X := Nat.cast_nonneg x
  have hP73 : 73 ≤ P := by dsimp [P]; exact_mod_cast hp73
  have hpR : K ^ 2 + K * (mR + 1) + 1 ≤ P := by
    dsimp [K, P, mR]
    exact_mod_cast hp
  have hxR : X ≤ P ^ 2 - 1 := by
    have : (x : ℝ) ≤ ((p ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hx
    rw [Nat.cast_sub hp1] at this
    push_cast at this
    exact this
  set D : ℝ := √(P ^ 2 - 1 + X)
  have hDpos : 0 < D := by
    dsimp [D]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hsplit : (mR + √X + X ^ (4⁻¹ : ℝ) + 1) / D =
      √X / D + (mR + 1) / D + X ^ (4⁻¹ : ℝ) / D := by
    ring
  have hterm1 : √X / D ≤ 1 / √2 := by
    rw [div_le_div_iff₀ hDpos (by positivity), one_mul]
    dsimp [D]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hXnn, Real.sq_sqrt (by norm_num)]
    linarith
  have hP1_le_D : P - 1 ≤ D := by
    dsimp [D]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hterm2 : (mR + 1) / D ≤ 1 / K := by
    rw [div_le_div_iff₀ hDpos hKpos, one_mul]
    have hKM : K * (mR + 1) ≤ P - 1 := by nlinarith
    linarith
  have hterm3 : X ^ (4⁻¹ : ℝ) / D ≤ 1 / K := by
    rw [div_le_div_iff₀ hDpos hKpos, one_mul]
    have hx_le_sq : X ≤ P ^ (2 : ℝ) := by
      have : X ≤ P ^ 2 := by linarith
      simpa [Real.rpow_two] using this
    have hrpow : X ^ (4⁻¹ : ℝ) ≤ √P := by
      calc
        X ^ (4⁻¹ : ℝ) ≤ (P ^ (2 : ℝ)) ^ (4⁻¹ : ℝ) :=
          Real.rpow_le_rpow hXnn hx_le_sq (by norm_num)
        _ = P ^ ((2 : ℝ) * 4⁻¹) := by rw [← Real.rpow_mul (Nat.cast_nonneg p)]
        _ = P ^ (1 / 2 : ℝ) := by norm_num
        _ = √P := by rw [← Real.sqrt_eq_rpow]
    have hKP_le_D : K * √P ≤ D := by
      dsimp [D]
      have hsq : (K * √P) ^ 2 = K ^ 2 * P := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsq]
      have hK2 : K ^ 2 ≤ P - 2 := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left hrpow hKpos.le
    linarith
  have hKinv : 0 ≤ 1 / K := by positivity
  have h23 : 1 / K + 1 / K ≤ 3 / K := by
    rw [← add_div, div_le_div_iff_of_pos_right hKpos]
    norm_num
  rw [hsplit]
  linarith

/-- Lower ratio bound at the end of a block (`N = 2(p^2 - 1)`):
`1/√2 - 2/(k + 8) ≤ (p - 2M) / √(2(p^2 - 1))`. -/
lemma ratio_lower {k M p : ℕ}
    (hp : (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p) :
    1 / √2 - 2 / (k + 8 : ℝ) ≤ ((p - 2 * M : ℕ) : ℝ) / √((2 * (p ^ 2 - 1) : ℕ) : ℝ) := by
  have hp73 : 73 ≤ p := by
    have hk : 8 ≤ k + 8 := by omega
    nlinarith
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have h2Mp : 2 * M ≤ p := by
    have hk : 2 ≤ k + 8 := by omega
    nlinarith
  have hcast_num : ((p - 2 * M : ℕ) : ℝ) = (p : ℝ) - 2 * (M : ℝ) := by
    rw [Nat.cast_sub h2Mp]
    push_cast
    ring
  have hcast_den : ((2 * (p ^ 2 - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) ^ 2 - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp1]
    push_cast
    ring
  rw [hcast_num, hcast_den]
  set K : ℝ := (k + 8 : ℝ)
  set P : ℝ := (p : ℝ)
  set mR : ℝ := (M : ℝ)
  have hKpos : 0 < K := by positivity
  have hP73 : 73 ≤ P := by dsimp [P]; exact_mod_cast hp73
  have hpR : K ^ 2 + K * (mR + 1) + 1 ≤ P := by
    dsimp [K, P, mR]
    exact_mod_cast hp
  have hnum_nn : 0 ≤ P - 2 * mR := by
    have : ((2 * M : ℕ) : ℝ) ≤ P := by dsimp [P]; exact_mod_cast h2Mp
    push_cast at this
    linarith
  have hden_ub : √(2 * (P ^ 2 - 1)) ≤ √2 * P := by
    have hsq : √2 * P = √(2 * P ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg p)]
    rw [hsq]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < √(2 * (P ^ 2 - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  have hstep1 : (P - 2 * mR) / (√2 * P) ≤ (P - 2 * mR) / √(2 * (P ^ 2 - 1)) := by
    exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_ub
  have hstep2 : (P - 2 * mR) / (√2 * P) = 1 / √2 - (2 * mR) / (√2 * P) := by
    field_simp
  have hstep3 : (2 * mR) / (√2 * P) ≤ 2 / K := by
    rw [div_le_div_iff₀ (by positivity) hKpos]
    have hsqrt2 : 1 ≤ √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hKM : K * mR ≤ P := by nlinarith
    nlinarith
  linarith

/- ### Section 2: Inductive block construction and density bounds -/

/-- One block-extension step: a finite Sidon set `A ⊆ [1, M]` (`1 ≤ M`) extends to a Sidon set
`A' ⊆ [1, 2(p^2 - 1)]` with prime `p ≥ (k + 8)^2 + (k + 8) * (M + 1) + 1`, no elements in
`(M, p^2 - 1 + M)`, and `p - 2M ≤ |A'| ≤ M + p`. -/
lemma extend_kruckeberg (k : ℕ) (A : Finset ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hA : IsSidon (A : Set ℕ)) (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ (A' : Finset ℕ) (p : ℕ),
      (k + 8) ^ 2 + (k + 8) * (M + 1) + 1 ≤ p ∧
      A ⊆ A' ∧
      IsSidon (A' : Set ℕ) ∧
      (∀ a ∈ A', 1 ≤ a ∧ a ≤ 2 * (p ^ 2 - 1)) ∧
      (∀ a ∈ A', a ≤ M → a ∈ A) ∧
      (∀ a ∈ A', a ≤ M ∨ p ^ 2 - 1 + M ≤ a) ∧
      A'.card ≤ M + p ∧
      p - 2 * M ≤ A'.card := by
  sorry

/-- Iterating `extend_kruckeberg` yields an infinite Sidon set `A ⊆ ℕ` whose partial ratios
`|A ∩ [1, N]| / √N` are eventually `≤ 1/√2 + ε` and frequently `≥ 1/√2 - ε` for every `ε > 0`. -/
lemma exists_sidon_kruckeberg_bounds :
    ∃ A : Set ℕ, IsSidon A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Erdos329.sqrtPartialDensity A N ≤ 1 / √2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / √2 - ε ≤ Erdos329.sqrtPartialDensity A N) := by
  sorry

/- ### Main theorem -/

theorem erdos_329_kruckeberg_1961 :
    ∃ (A : Set ℕ), IsSidon A ∧ Erdos329.sidonUpperDensity A = 1 / Real.sqrt 2 := by
  obtain ⟨A, hA, hup, hlo⟩ := exists_sidon_kruckeberg_bounds
  refine ⟨A, hA, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    unfold Erdos329.sidonUpperDensity
    refine Filter.limsup_le_of_le ?_ (hup ε hε)
    refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun N => ?_
    unfold Erdos329.sqrtPartialDensity
    positivity
  · refine le_of_forall_pos_sub_le fun ε hε => ?_
    unfold Erdos329.sidonUpperDensity
    refine Filter.le_limsup_of_frequently_le ?_ ?_
    · rw [Filter.frequently_atTop]
      exact hlo ε hε
    · refine Filter.isBoundedUnder_of ⟨3, fun N => ?_⟩
      unfold Erdos329.sqrtPartialDensity
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · exact AquiferMemo.sidon_ncard_Icc_div_sqrt_le_three A hA N hN

/-- Same statement as upstream. -/
example : type_of% @Erdos329.erdos_329.variants.kruckeberg_1961 := erdos_329_kruckeberg_1961

end Erdos329Kruckeberg
