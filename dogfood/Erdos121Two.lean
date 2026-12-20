import Mathlib
import FormalConjectures.ErdosProblems.«121»
import AquiferMemo.Squarefree

/-!
次: `dogfood/Erdos121Two.lean` の 1 節（4 `sorry`: `isSquare_mul_iff_sqfreePart_eq`, `F_two_eq_card_squarefree`, `card_squarefree_Icc_eq_sum_moebius`, `hasSum_moebius_div_sq`）を `lean-worker`（`flash`）で埋め、Finish（メモ抽出・`verify L1`・記録・開発計画更新）まで完了する。

# Erdős Problem 121 (`variants.two`): `F 2 N ~ (6 / π^2) * N`

Proof sketch (Erdős–Sós–Sárközy [ESS95]):
1. Using the canonical decomposition `n = sqRootPart n ^ 2 * sqfreePart n` (`AquiferMemo.Squarefree`),
   for nonzero `a, b`, `IsSquare (a * b) ↔ sqfreePart a = sqfreePart b`.
2. Hence `A ⊆ Icc 1 N` has no pair with square product iff `sqfreePart` is injective on `A`,
   whose image lies in `{n ∈ Icc 1 N | Squarefree n}`. Since the squarefree subset itself satisfies
   the condition, `F 2 N = ((Finset.Icc 1 N).filter Squarefree).card` for every `N`.
3. For `1 ≤ n ≤ N`, `d^2 ∣ n ↔ d ∣ sqRootPart n`, so Möbius inversion (`μ * ζ = 1`) yields
   `∑_{d ≤ √N, d^2 ∣ n} μ(d) = 1_{Squarefree n}`. Swapping sums gives
   `Q(N) = ∑_{d=1}^{⌊√N⌋} μ(d) * ⌊N / d^2⌋`.
4. From `LSeries_one_mul_Lseries_moebius`, `LSeries_one_eq_riemannZeta`, and `riemannZeta_two`,
   `HasSum (fun d => (μ d : ℝ) / d^2) (6 / π^2)`.
5. Replacing `⌊N / d^2⌋` by `N / d^2` introduces error `≤ ⌊√N⌋ = o(N)`, so `F 2 N / N → 6 / π^2`
   and `F 2 N ~ (6 / π^2) * N`.
-/

open Filter Topology Finset
open scoped Asymptotics Classical
open AquiferMemo (sqfreePart sqRootPart sqRootPart_sq_mul_sqfreePart)

namespace Erdos121Two

/- ### Section 1: Squarefree characterization, Möbius count, and `∑ μ(d)/d^2 = 6/π^2` -/

/-- For nonzero naturals `a, b`, their product is a square iff they have the same squarefree part. -/
lemma isSquare_mul_iff_sqfreePart_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ sqfreePart a = sqfreePart b := by
  sorry

/-- Exact formula for `F 2 N`: the largest subset of `{1, …, N}` with no two distinct elements
having a square product has size equal to the number of squarefree integers in `{1, …, N}`. -/
lemma F_two_eq_card_squarefree (N : ℕ) :
    Erdos121.F 2 N = ((Finset.Icc 1 N).filter Squarefree).card := by
  sorry

/-- Exact Möbius formula for the number of squarefree integers in `{1, …, N}`:
`Q(N) = ∑_{1 ≤ d ≤ ⌊√N⌋} μ(d) * ⌊N / d^2⌋`. -/
lemma card_squarefree_Icc_eq_sum_moebius (N : ℕ) :
    (((Finset.Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        ArithmeticFunction.moebius d * ((N / d ^ 2 : ℕ) : ℤ) := by
  sorry

/-- The Dirichlet series of the Möbius function at `s = 2` sums to `6 / π^2`. -/
lemma hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  sorry

/-- Error bound between the exact count of squarefree integers in `{1, …, N}` and the
truncated Möbius main term `N * ∑_{1 ≤ d ≤ ⌊√N⌋} μ(d) / d^2`. -/
lemma abs_card_squarefree_sub_mul_sum_moebius_le (N : ℕ) :
    |(((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤
      (Nat.sqrt N : ℝ) := by
  have hcast :
      (((Finset.Icc 1 N).filter Squarefree).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (card_squarefree_Icc_eq_sum_moebius N)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
    exact h
  have hdiff :
      (((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) := by
    rw [hcast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hdiff]
  calc
    |∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) *
          (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)|
      ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
          |(ArithmeticFunction.moebius d : ℝ) *
            (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree d
          · have h1 : |ArithmeticFunction.moebius d| = 1 :=
              ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
            have h2 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
              exact_mod_cast h1
            linarith
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        have hfrac_le : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
          have h := Nat.cast_div_le (m := N) (n := d ^ 2) (α := ℝ)
          rw [Nat.cast_pow] at h
          exact h
        have hfrac_ge : (N : ℝ) / (d : ℝ) ^ 2 - 1 ≤ ((N / d ^ 2 : ℕ) : ℝ) := by
          have hd2_pos : 0 < d ^ 2 := by positivity
          have hlt : N < d ^ 2 * (N / d ^ 2 + 1) :=
            Nat.lt_mul_div_succ N hd2_pos
          have hlt' : (N : ℝ) < (d : ℝ) ^ 2 * (((N / d ^ 2 : ℕ) : ℝ) + 1) := by
            exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          linarith
        have hfrac : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        calc
          |(ArithmeticFunction.moebius d : ℝ)| *
              |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2|
            ≤ 1 * 1 := mul_le_mul hmu hfrac (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (Nat.sqrt N : ℝ) := by simp

/-- `(Nat.sqrt N : ℝ) / (N : ℝ) → 0` as `N → ∞`. -/
lemma tendsto_nat_sqrt_div_atTop :
    Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨(K + 1) ^ 2, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hK1 : K + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hsq_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := by
    have : 1 ≤ Nat.sqrt N := by omega
    positivity
  have hN_ge : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by nlinarith
    positivity
  have hinv : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / (Nat.sqrt N : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hsq_pos]
    nlinarith
  have hlt : 1 / (Nat.sqrt N : ℝ) < ε := by
    rw [div_lt_iff₀ hsq_pos]
    have hK_lt : 1 / ε < (Nat.sqrt N : ℝ) := by
      have : (K : ℝ) < (Nat.sqrt N : ℝ) := by
        exact_mod_cast (by omega : K < Nat.sqrt N)
      linarith
    have := (div_lt_iff₀ hε).mp hK_lt
    linarith
  linarith

/-- The density of squarefree integers in `{1, …, N}` tends to `6 / π^2`. -/
lemma tendsto_card_squarefree_div_atTop :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have h_sum_lim :
      Tendsto (fun N : ℕ =>
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        atTop (nhds (6 / Real.pi ^ 2)) := by
    have h_range :
        Tendsto (fun m : ℕ =>
            ∑ d ∈ Finset.range m,
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
          atTop (nhds (6 / Real.pi ^ 2)) := hasSum_moebius_div_sq.tendsto_sum_nat
    have h_sqrt_top : Tendsto (fun N : ℕ => Nat.sqrt N + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b ^ 2, fun N hN => ?_⟩
      have hle : b ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
      omega
    refine (h_range.comp h_sqrt_top).congr fun N => ?_
    change ∑ d ∈ Finset.range (Nat.sqrt N + 1),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    rw [Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 (Nat.sqrt N + 1) = insert 0 (Finset.Icc 1 (Nat.sqrt N)) := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have h_err :
      Tendsto (fun N : ℕ =>
          (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) -
            ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => (Nat.sqrt N : ℝ) / (N : ℝ)) ?_
      tendsto_nat_sqrt_div_atTop
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrew :
        (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) -
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ((((Finset.Icc 1 N).filter Squarefree).card : ℝ) -
          (N : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (abs_card_squarefree_sub_mul_sum_moebius_le N) hN_pos.le
  have h := h_err.add h_sum_lim
  simpa using h

/-- Erdős Problem 121 (`variants.two`, Erdős–Sós–Sárközy [ESS95]):
`F 2 N ~ (6 / π^2) * N` as `N → ∞`. -/
theorem erdos_121_variants_two :
    (fun N : ℕ => (Erdos121.F 2 N : ℝ)) ~[atTop]
      fun N : ℕ => 6 / Real.pi ^ 2 * (N : ℝ) := by
  have hc_pos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv :
      Tendsto (fun N : ℕ =>
          (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) / (6 / Real.pi ^ 2))
        atTop (nhds ((6 / Real.pi ^ 2) / (6 / Real.pi ^ 2))) :=
    tendsto_card_squarefree_div_atTop.div_const (6 / Real.pi ^ 2)
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr fun N => ?_
  simp only [Pi.div_apply, F_two_eq_card_squarefree N]
  ring

end Erdos121Two
