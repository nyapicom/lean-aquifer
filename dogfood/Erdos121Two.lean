import Mathlib
import FormalConjectures.ErdosProblems.«121»
import AquiferMemo.Squarefree

/-!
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
open AquiferMemo (sqfreePart sqRootPart sqRootPart_sq_mul_sqfreePart
  isSquare_mul_iff_sqfreePart_eq tendsto_card_squarefree_div_atTop)

namespace Erdos121Two

/- ### Section 1: Exact formula for `F 2 N` and asymptotic `6 / π^2 * N` -/

/-- Exact formula for `F 2 N`: the largest subset of `{1, …, N}` with no two distinct elements
having a square product has size equal to the number of squarefree integers in `{1, …, N}`. -/
lemma F_two_eq_card_squarefree (N : ℕ) :
    Erdos121.F 2 N = ((Finset.Icc 1 N).filter Squarefree).card := by
  unfold Erdos121.F
  let A₀ : Finset ℕ := (Finset.Icc 1 N).filter Squarefree
  have hmem : A₀.card ∈ {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = 2 → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m} := by
    refine ⟨A₀, Finset.filter_subset _ _, ?_, rfl⟩
    intro S hS_sub hS_card
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS_card
    have ha_sq : Squarefree a := (Finset.mem_filter.mp (hS_sub (by simp))).2
    have hb_sq : Squarefree b := (Finset.mem_filter.mp (hS_sub (by simp))).2
    rw [Finset.prod_pair hab]
    intro hsq
    exact hab (associated_iff_eq.mp (ha_sq.associated_of_isSquare_mul hb_sq hsq))
  have hub : ∀ m ∈ {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = 2 → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}, m ≤ A₀.card := by
    rintro m ⟨A, hA_sub, hA_free, rfl⟩
    refine Finset.card_le_card_of_injOn sqfreePart ?_ ?_
    · intro a ha
      have ha_icc : a ∈ Finset.Icc 1 N := hA_sub ha
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_icc).1; omega
      obtain ⟨ha_eq, ha_sq, _, ha_rpos, ha_spos⟩ := sqRootPart_sq_mul_sqfreePart ha0
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_spos, ?_⟩, ha_sq⟩
      have hle_a : sqfreePart a ≤ a := by
        calc sqfreePart a = 1 * sqfreePart a := (one_mul _).symm
          _ ≤ sqRootPart a ^ 2 * sqfreePart a := Nat.mul_le_mul_right _ (by nlinarith)
          _ = a := ha_eq
      exact hle_a.trans (Finset.mem_Icc.mp ha_icc).2
    · intro a ha b hb h_eq
      by_contra hab
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA_sub ha)).1; omega
      have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp (hA_sub hb)).1; omega
      have hsq : IsSquare (a * b) := (isSquare_mul_iff_sqfreePart_eq ha0 hb0).mpr h_eq
      have hT_sub : ({a, b} : Finset ℕ) ⊆ A := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h_not := hA_free {a, b} hT_sub (Finset.card_pair hab)
      rw [Finset.prod_pair hab] at h_not
      exact h_not hsq
  exact le_antisymm (csSup_le ⟨A₀.card, hmem⟩ hub) (le_csSup ⟨A₀.card, hub⟩ hmem)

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
