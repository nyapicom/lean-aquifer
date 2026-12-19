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
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((k + 8) ^ 2 + (k + 8) * (M + 1) + 1)
  have hp73 : 73 ≤ p := by
    have hk : 8 ≤ k + 8 := by omega
    nlinarith
  let m : ℕ := p ^ 2 - 1
  have hMp : 8 * M + 65 ≤ p := by
    have hk : 8 ≤ k + 8 := by omega
    nlinarith
  have hMm : M < m := by
    dsimp [m]
    have hsq : M + 2 ≤ p ^ 2 := by nlinarith
    omega
  obtain ⟨S, hS_sub, hS_card, hS_sidon⟩ := @AquiferMemo.exists_sidon_card_prime p ⟨hp_prime⟩
  let B : Finset ℕ := S.image (· + m)
  have hB_sidon : IsSidon (B : Set ℕ) := AquiferMemo.isSidon_image_add S m hS_sidon
  have hB_card : B.card = p := by
    rw [Finset.card_image_of_injective S (fun x y hxy => by omega), hS_card]
  have hB_mem : ∀ b ∈ B, m ≤ b ∧ b < 2 * m := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨s, hs, rfl⟩
    have hs_lt : s < m := Finset.mem_range.mp (hS_sub hs)
    omega
  let B' : Finset ℕ := B.filter (fun b => m + M ≤ b ∧ ∀ b' ∈ B, b < b' → b + M < b')
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ B
  have hB'_sidon : IsSidon (B' : Set ℕ) := AquiferMemo.isSidon_mono hB'_sub hB_sidon
  have hB'_mem : ∀ b ∈ B', m + M ≤ b ∧ b < 2 * m := by
    intro b hb
    have hbB : b ∈ B := hB'_sub hb
    have hfilt := (Finset.mem_filter.mp hb).2
    exact ⟨hfilt.1, (hB_mem b hbB).2⟩
  have hB'_gap : ∀ b ∈ (B' : Set ℕ), ∀ b' ∈ (B' : Set ℕ), b < b' → b + M < b' := by
    intro b hb b' hb' hlt
    have hfilt := (Finset.mem_filter.mp hb).2
    exact hfilt.2 b' (hB'_sub hb') hlt
  have hA'_sidon : IsSidon ((A ∪ B' : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_union]
    exact AquiferMemo.isSidon_union_far hA (fun a ha => (hAM a ha).2)
      hB'_sidon (fun b hb => (hB'_mem b hb).1) (fun b hb => (hB'_mem b hb).2)
      hB'_gap (by omega) (by omega)
  have hA_card : A.card ≤ M := by
    have hsub : A ⊆ Finset.Icc 1 M := fun a ha => Finset.mem_Icc.mpr (hAM a ha)
    simpa using Finset.card_le_card hsub
  have hB'_card_le : B'.card ≤ p := by
    calc B'.card ≤ B.card := Finset.card_le_card hB'_sub
      _ = p := hB_card
  have hB'_card_ge : p - 2 * M ≤ B'.card := by
    let C1 : Finset ℕ := Finset.Ico m (m + M)
    let C2 : Finset ℕ := B.filter (fun b => ∃ b' ∈ B, b < b' ∧ b' ≤ b + M)
    have hB_cov : B ⊆ B' ∪ C1 ∪ C2 := by
      intro b hb
      by_cases hb1 : m + M ≤ b
      · by_cases hb2 : ∀ b' ∈ B, b < b' → b + M < b'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hb1, hb2⟩))
        · push Not at hb2
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hb2⟩)
      · have hbm : m ≤ b := (hB_mem b hb).1
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hbm, by omega⟩))
    have hC1_card : C1.card = M := by simp [C1]
    have hC2_card : C2.card ≤ M := AquiferMemo.sidon_card_close_le B hB_sidon M
    have hle : p ≤ B'.card + M + M := by
      calc p = B.card := hB_card.symm
        _ ≤ (B' ∪ C1 ∪ C2).card := Finset.card_le_card hB_cov
        _ ≤ (B' ∪ C1).card + C2.card := Finset.card_union_le _ _
        _ ≤ B'.card + C1.card + C2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ B'.card + M + M := by omega
    omega
  refine ⟨A ∪ B', p, hp_ge, Finset.subset_union_left, hA'_sidon, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with haA | haB
    · have := hAM a haA
      omega
    · have := hB'_mem a haB
      omega
  · intro a ha haM
    rcases Finset.mem_union.mp ha with haA | haB
    · exact haA
    · have := (hB'_mem a haB).1
      omega
  · intro a ha
    rcases Finset.mem_union.mp ha with haA | haB
    · exact Or.inl (hAM a haA).2
    · exact Or.inr (hB'_mem a haB).1
  · calc (A ∪ B').card ≤ A.card + B'.card := Finset.card_union_le A B'
      _ ≤ M + p := Nat.add_le_add hA_card hB'_card_le
  · exact le_trans hB'_card_ge (Finset.card_le_card Finset.subset_union_right)

/-- State at step `k` of the inductive Krückeberg construction. -/
private structure KruckebergState where
  A : Finset ℕ
  M : ℕ
  hM : 1 ≤ M
  hSidon : IsSidon (A : Set ℕ)
  hMem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M

/-- Recursive sequence of Krückeberg blocks `(A_k, M_k)`. -/
private noncomputable def kruckebergState : ℕ → KruckebergState
  | 0 => ⟨∅, 1, le_rfl, fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  | k + 1 =>
    let s := kruckebergState k
    let h := extend_kruckeberg k s.A s.M s.hM s.hSidon s.hMem
    let A' := Classical.choose h
    let p := Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hp73 : 73 ≤ p := by
      have hk : 8 ≤ k + 8 := by omega
      have hp : (k + 8) ^ 2 + (k + 8) * (s.M + 1) + 1 ≤ p := hspec.1
      nlinarith
    have hsq2 : 2 ≤ p ^ 2 := by nlinarith
    ⟨A', 2 * (p ^ 2 - 1), by omega, hspec.2.2.1, hspec.2.2.2.1⟩

/-- Prime `p_k` chosen at extension step `k → k + 1`. -/
private noncomputable def kruckebergPrime (k : ℕ) : ℕ :=
  let s := kruckebergState k
  Classical.choose (Classical.choose_spec (extend_kruckeberg k s.A s.M s.hM s.hSidon s.hMem))

/-- Properties relating step `k` and step `k + 1` of the Krückeberg sequence. -/
private lemma kruckebergState_succ_spec (k : ℕ) :
    (k + 8) ^ 2 + (k + 8) * ((kruckebergState k).M + 1) + 1 ≤ kruckebergPrime k ∧
    (kruckebergState k).A ⊆ (kruckebergState (k + 1)).A ∧
    IsSidon ((kruckebergState (k + 1)).A : Set ℕ) ∧
    (∀ a ∈ (kruckebergState (k + 1)).A, 1 ≤ a ∧ a ≤ 2 * (kruckebergPrime k ^ 2 - 1)) ∧
    (∀ a ∈ (kruckebergState (k + 1)).A, a ≤ (kruckebergState k).M → a ∈ (kruckebergState k).A) ∧
    (∀ a ∈ (kruckebergState (k + 1)).A,
      a ≤ (kruckebergState k).M ∨ kruckebergPrime k ^ 2 - 1 + (kruckebergState k).M ≤ a) ∧
    (kruckebergState (k + 1)).A.card ≤ (kruckebergState k).M + kruckebergPrime k ∧
    kruckebergPrime k - 2 * (kruckebergState k).M ≤ (kruckebergState (k + 1)).A.card ∧
    (kruckebergState (k + 1)).M = 2 * (kruckebergPrime k ^ 2 - 1) := by
  let s := kruckebergState k
  let h := extend_kruckeberg k s.A s.M s.hM s.hSidon s.hMem
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2, rfl⟩

/-- The block bound `M_k` is strictly increasing in `k`. -/
private lemma kruckebergM_strictMono : StrictMono (fun k => (kruckebergState k).M) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hspec := kruckebergState_succ_spec k
  have hp := hspec.1
  have hM := hspec.2.2.2.2.2.2.2.2
  have hk : 8 ≤ k + 8 := by omega
  have hp73 : 73 ≤ kruckebergPrime k := by nlinarith
  have hsq : (kruckebergState k).M + 2 ≤ kruckebergPrime k ^ 2 := by nlinarith
  omega

/-- Every `k` satisfies `k ≤ M_k`. -/
private lemma k_le_kruckebergM (k : ℕ) : k ≤ (kruckebergState k).M := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (kruckebergState k).M < (kruckebergState (k + 1)).M :=
      kruckebergM_strictMono (Nat.lt_succ_self k)
    omega

/-- The finite blocks `A_k` form a monotone sequence. -/
private lemma kruckebergA_mono : Monotone (fun k => ((kruckebergState k).A : Set ℕ)) := by
  refine monotone_nat_of_le_succ fun k => ?_
  exact Finset.coe_subset.mpr (kruckebergState_succ_spec k).2.1

/-- Later blocks `A_j` (`j ≥ k`) add no new elements `≤ M_k`. -/
private lemma kruckebergA_mem_of_le {k j a : ℕ} (hkj : k ≤ j)
    (ha : a ∈ (kruckebergState j).A) (haM : a ≤ (kruckebergState k).M) :
    a ∈ (kruckebergState k).A := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact ha
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact ha
    · have hkj' : k ≤ j := by omega
      have hMle : (kruckebergState k).M ≤ (kruckebergState j).M :=
        kruckebergM_strictMono.monotone hkj'
      have ha' := (kruckebergState_succ_spec j).2.2.2.2.1 a ha (le_trans haM hMle)
      exact ih hkj' ha'

/-- Restricting the union `⋃ j, A_j` to `[1, M_k]` recovers `A_k`. -/
private lemma kruckeberg_iUnion_inter_Icc (k : ℕ) :
    (⋃ j, ((kruckebergState j).A : Set ℕ)) ∩ Set.Icc 1 (kruckebergState k).M =
      ((kruckebergState k).A : Set ℕ) := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_Icc]
  constructor
  · rintro ⟨⟨j, haj⟩, -, haM⟩
    rcases le_total j k with hjk | hkj
    · exact kruckebergA_mono hjk haj
    · exact kruckebergA_mem_of_le hkj haj haM
  · intro ha
    exact ⟨⟨k, ha⟩, (kruckebergState k).hMem a ha⟩

/-- Below `m_k = p_k^2 - 1`, the union `⋃ j, A_j` agrees with `A_k` because `(M_k, m_k + M_k)` is empty. -/
private lemma kruckeberg_iUnion_inter_Icc_le_m {k N : ℕ} (hN : N ≤ kruckebergPrime k ^ 2 - 1) :
    (⋃ j, ((kruckebergState j).A : Set ℕ)) ∩ Set.Icc 1 N ⊆ ((kruckebergState k).A : Set ℕ) := by
  intro a ha
  have hspec := kruckebergState_succ_spec k
  have hm_le_M : kruckebergPrime k ^ 2 - 1 ≤ (kruckebergState (k + 1)).M := by
    rw [hspec.2.2.2.2.2.2.2.2]
    omega
  have ha1 : a ∈ (⋃ j, ((kruckebergState j).A : Set ℕ)) ∩ Set.Icc 1 (kruckebergState (k + 1)).M := by
    refine ⟨ha.1, ha.2.1, le_trans ha.2.2 (le_trans hN hm_le_M)⟩
  rw [kruckeberg_iUnion_inter_Icc (k + 1), Finset.mem_coe] at ha1
  have hgap := hspec.2.2.2.2.2.1 a ha1
  have hMk : 1 ≤ (kruckebergState k).M := (kruckebergState k).hM
  have haM : a ≤ (kruckebergState k).M := by
    rcases hgap with h | h
    · exact h
    · have : a ≤ kruckebergPrime k ^ 2 - 1 := le_trans ha.2.2 hN
      omega
  exact kruckebergState_succ_spec k |>.2.2.2.2.1 a ha1 haM

/-- Any `N > M_a` lies in `(M_k, M_{k+1}]` for some `k ≥ a`. -/
private lemma exists_index_between {a N : ℕ} (h : (kruckebergState a).M < N) :
    ∃ k, a ≤ k ∧ (kruckebergState k).M < N ∧ N ≤ (kruckebergState (k + 1)).M := by
  have hex : ∃ j, N ≤ (kruckebergState j).M := ⟨N, k_le_kruckebergM N⟩
  classical
  let j := Nat.find hex
  have hj_le : N ≤ (kruckebergState j).M := Nat.find_spec hex
  have haj : a < j := by
    by_contra hle
    push Not at hle
    have hMle := kruckebergM_strictMono.monotone hle
    omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨k, hk⟩
  refine ⟨k, by omega, ?_, by simpa [hk] using hj_le⟩
  have hklt : k < j := by omega
  have hnot := Nat.find_min hex hklt
  omega

/-- Iterating `extend_kruckeberg` yields an infinite Sidon set `A ⊆ ℕ` whose partial ratios
`|A ∩ [1, N]| / √N` are eventually `≤ 1/√2 + ε` and frequently `≥ 1/√2 - ε` for every `ε > 0`. -/
lemma exists_sidon_kruckeberg_bounds :
    ∃ A : Set ℕ, IsSidon A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Erdos329.sqrtPartialDensity A N ≤ 1 / √2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / √2 - ε ≤ Erdos329.sqrtPartialDensity A N) := by
  let A : Set ℕ := ⋃ k, ((kruckebergState k).A : Set ℕ)
  have hA : IsSidon A :=
    AquiferMemo.isSidon_iUnion kruckebergA_mono fun k => (kruckebergState k).hSidon
  refine ⟨A, hA, ?_, ?_⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    have hn3 : 3 / (n + 8 : ℝ) ≤ ε := by
      have h1 : (n + 1 : ℝ) ≤ (n + 8 : ℝ) := by norm_num
      have h2 : 3 / (n + 8 : ℝ) ≤ 3 / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have h3 : 3 / (n + 1 : ℝ) = 3 * (1 / (n + 1 : ℝ)) := by ring
      linarith
    rw [Filter.eventually_atTop]
    refine ⟨(kruckebergState (n + 1)).M + 1, fun N hN => ?_⟩
    obtain ⟨k, hk_ge, hk_lt, hk_le⟩ := exists_index_between (show (kruckebergState (n + 1)).M < N by omega)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨t, rfl⟩
    have hnt : n ≤ t := by omega
    have hnk : n ≤ t + 1 := by omega
    unfold Erdos329.sqrtPartialDensity
    by_cases hNm : N ≤ kruckebergPrime (t + 1) ^ 2 - 1
    · have hsub : A ∩ Set.Icc 1 N ⊆ ((kruckebergState (t + 1)).A : Set ℕ) :=
        kruckeberg_iUnion_inter_Icc_le_m hNm
      have hncard_le : (A ∩ Set.Icc 1 N).ncard ≤ (kruckebergState (t + 1)).A.card := by
        calc (A ∩ Set.Icc 1 N).ncard ≤ ((kruckebergState (t + 1)).A : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub (kruckebergState (t + 1)).A.finite_toSet
          _ = (kruckebergState (t + 1)).A.card := Set.ncard_coe_finset _
      have hspec_t := kruckebergState_succ_spec t
      have hcard_le : (A ∩ Set.Icc 1 N).ncard ≤ (kruckebergState t).M + kruckebergPrime t :=
        le_trans hncard_le hspec_t.2.2.2.2.2.2.1
      have hMt_pos : 0 < (kruckebergState (t + 1)).M := (kruckebergState (t + 1)).hM
      have hden_le : √((kruckebergState (t + 1)).M : ℝ) ≤ √(N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hk_lt.le)
      have hden_pos : 0 < √((kruckebergState (t + 1)).M : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hMt_pos)
      have hstep1 : ((A ∩ Set.Icc 1 N).ncard : ℝ) / √(N : ℝ) ≤
          (((kruckebergState t).M + kruckebergPrime t : ℕ) : ℝ) /
            √((2 * (kruckebergPrime t ^ 2 - 1) : ℕ) : ℝ) := by
        calc ((A ∩ Set.Icc 1 N).ncard : ℝ) / √(N : ℝ)
            ≤ (((kruckebergState t).M + kruckebergPrime t : ℕ) : ℝ) / √(N : ℝ) := by
              exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Real.sqrt_nonneg _)
          _ ≤ (((kruckebergState t).M + kruckebergPrime t : ℕ) : ℝ) /
                √((kruckebergState (t + 1)).M : ℝ) := by
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
          _ = (((kruckebergState t).M + kruckebergPrime t : ℕ) : ℝ) /
                √((2 * (kruckebergPrime t ^ 2 - 1) : ℕ) : ℝ) := by
              rw [hspec_t.2.2.2.2.2.2.2.2]
      have hratio := ratio_upper_case1 hspec_t.1
      have h1t : 1 / (t + 8 : ℝ) ≤ 3 / (n + 8 : ℝ) := by
        have hle1 : (1 : ℝ) ≤ 3 := by norm_num
        have hle2 : (n + 8 : ℝ) ≤ (t + 8 : ℝ) := by exact_mod_cast (Nat.add_le_add_right hnt 8)
        exact div_le_div₀ (by positivity) hle1 (by positivity) hle2
      linarith
    · push Not at hNm
      set m : ℕ := kruckebergPrime (t + 1) ^ 2 - 1
      set x : ℕ := N - m
      have hspec_k := kruckebergState_succ_spec (t + 1)
      have hx_le : x ≤ m := by
        have : N ≤ 2 * m := by simpa [hspec_k.2.2.2.2.2.2.2.2] using hk_le
        omega
      have hN_eq : N = m + x := by omega
      have hsplit : A ∩ Set.Icc 1 N ⊆
          ((kruckebergState (t + 1)).A : Set ℕ) ∪ (A ∩ Set.Ioc m (m + x)) := by
        intro a ha
        rcases le_or_gt a m with ham | hma
        · exact Or.inl (kruckeberg_iUnion_inter_Icc_le_m (le_refl m) ⟨ha.1, ha.2.1, ham⟩)
        · exact Or.inr ⟨ha.1, hma, by simpa [← hN_eq] using ha.2.2⟩
      have hfin_uni : (((kruckebergState (t + 1)).A : Set ℕ) ∪ (A ∩ Set.Ioc m (m + x))).Finite :=
        (kruckebergState (t + 1)).A.finite_toSet.union ((Set.finite_Ioc m (m + x)).inter_of_right A)
      have hncard_le : (A ∩ Set.Icc 1 N).ncard ≤
          (kruckebergState (t + 1)).A.card + (A ∩ Set.Ioc m (m + x)).ncard := by
        calc (A ∩ Set.Icc 1 N).ncard
            ≤ (((kruckebergState (t + 1)).A : Set ℕ) ∪ (A ∩ Set.Ioc m (m + x))).ncard :=
              Set.ncard_le_ncard hsplit hfin_uni
          _ ≤ ((kruckebergState (t + 1)).A : Set ℕ).ncard + (A ∩ Set.Ioc m (m + x)).ncard :=
              Set.ncard_union_le _ _
          _ = (kruckebergState (t + 1)).A.card + (A ∩ Set.Ioc m (m + x)).ncard := by
              rw [Set.ncard_coe_finset]
      have hAk_card : (kruckebergState (t + 1)).A.card ≤ (kruckebergState (t + 1)).M := by
        have hsub : (kruckebergState (t + 1)).A ⊆ Finset.Icc 1 (kruckebergState (t + 1)).M :=
          fun a ha => Finset.mem_Icc.mpr ((kruckebergState (t + 1)).hMem a ha)
        simpa using Finset.card_le_card hsub
      have hIoc_le := sidon_card_Ioc_le hA m x
      have hnum_le : ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤
          ((kruckebergState (t + 1)).M : ℝ) + √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
        have hcast : ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤
            ((kruckebergState (t + 1)).M : ℝ) + ((A ∩ Set.Ioc m (m + x)).ncard : ℝ) := by
          exact_mod_cast le_trans hncard_le (Nat.add_le_add_right hAk_card _)
        linarith
      have hstep1 : ((A ∩ Set.Icc 1 N).ncard : ℝ) / √(N : ℝ) ≤
          (((kruckebergState (t + 1)).M : ℝ) + √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1) /
            √((m + x : ℕ) : ℝ) := by
        rw [← hN_eq]
        exact div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
      have hratio := ratio_upper_case2 hspec_k.1 hx_le
      have h3k : 3 / ((t + 1 : ℕ) + 8 : ℝ) ≤ 3 / (n + 8 : ℝ) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact_mod_cast Nat.add_le_add_right hnk 8
      linarith
  · intro ε hε N₀
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hn2 : 2 / (n + 8 : ℝ) ≤ ε := by
      have h1 : (n + 1 : ℝ) ≤ (n + 8 : ℝ) := by norm_num
      have h2 : 2 / (n + 8 : ℝ) ≤ 2 / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      have h3 : 2 / (n + 1 : ℝ) = 2 * (1 / (n + 1 : ℝ)) := by ring
      linarith
    let k := max n N₀
    have hnk : n ≤ k := le_max_left n N₀
    have hN0k : N₀ ≤ k := le_max_right n N₀
    let N := (kruckebergState (k + 1)).M
    have hN0 : N₀ ≤ N := by
      have hk_lt : (kruckebergState k).M < (kruckebergState (k + 1)).M :=
        kruckebergM_strictMono (Nat.lt_succ_self k)
      have hk_le : k ≤ (kruckebergState k).M := k_le_kruckebergM k
      change N₀ ≤ (kruckebergState (k + 1)).M
      omega
    refine ⟨N, hN0, ?_⟩
    unfold Erdos329.sqrtPartialDensity
    have hinter : A ∩ Set.Icc 1 N = ((kruckebergState (k + 1)).A : Set ℕ) :=
      kruckeberg_iUnion_inter_Icc (k + 1)
    have hspec := kruckebergState_succ_spec k
    have hcard : kruckebergPrime k - 2 * (kruckebergState k).M ≤ (A ∩ Set.Icc 1 N).ncard := by
      rw [hinter, Set.ncard_coe_finset]
      exact hspec.2.2.2.2.2.2.2.1
    have hstep : ((kruckebergPrime k - 2 * (kruckebergState k).M : ℕ) : ℝ) /
          √((2 * (kruckebergPrime k ^ 2 - 1) : ℕ) : ℝ) ≤
        ((A ∩ Set.Icc 1 N).ncard : ℝ) / √(N : ℝ) := by
      have hN_eq : N = 2 * (kruckebergPrime k ^ 2 - 1) := hspec.2.2.2.2.2.2.2.2
      rw [← hN_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
    have hratio := ratio_lower hspec.1
    have h2k : 2 / (k + 8 : ℝ) ≤ 2 / (n + 8 : ℝ) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hnk 8
    linarith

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
