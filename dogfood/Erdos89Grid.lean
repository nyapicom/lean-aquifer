/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/89.lean (Apache-2.0):
`Erdos89.erdos_89.variants.grid_upper_bound`, the Erdős–Moser grid: some `n` points in the plane
determine `O(n / √(log n))` distinct distances (Erdős, Amer. Math. Monthly 53 (1946) 248–250).

Proof plan. `S` = positive sums of two squares, `B x = #(S ∩ [1, x])`.
1. Grid (geometry): for `n ≤ k²`, `n` points of the `k × k` grid have all their distances in
   `√(S ∩ [1, 2k²])`, so `minimalDistinctDistances ℝ² n ≤ B (2k²)` (`minimal_le_B`).
2. Landau's upper bound `B x ≤ C x / √(log x)` (`landau_upper`), elementary:
   a. `f = 1_S` is multiplicative (`Nat.eq_sq_add_sq_iff`) and `f * f = (ζ * χ₄) * h`, where
      `h` is the indicator of `2^a b²` with all primes of `b` ≡ 3 mod 4 (`f_mul_f`; compare
      Euler factors at `p = 2`, `p ≡ 1`, `p ≡ 3`). `ζ * χ₄ ≥ 0` (it is `r₂ / 4`).
   b. Partial sums of `χ₄(d)/d` (Leibniz series) lie in `[0, 1]`, so
      `∑_{n ≤ y} (ζ * χ₄)(n)/n = ∑_{e ≤ y} (1/e) ∑_{d ≤ y/e} χ₄(d)/d ≤ log y + 1`;
      `∑ h(n)/n ≤ 2 ζ(2) ≤ 4`. Hence `(∑_{m ≤ x} f(m)/m)² ≤ ∑_{n ≤ x²} (f*f)(n)/n
      ≤ 4 (2 log x + 1)` (`sum_f_div_sq_le`).
   c. `log n = ∑_{p^k ∥ n} log p^k` and `n/p^k ∈ S` for `n ∈ S`, with Chebyshev
      (`Chebyshev.psi_le_const_mul_self`): `∑_{n ≤ x} f(n) log n ≤ C x ∑_{m ≤ x} f(m)/m`
      (`sum_f_log_le`).
   d. `B x ≤ √x + (2 / log x) ∑_{n ≤ x} f(n) log n ≤ C x / √(log x)`.
3. `2k² ≤ 8n` for `k = ⌈√n⌉`, and `8n / √(log 8n) ≤ C n / √(log n)` (`erdos_89_grid`).
No paper reading: Erdős 1946 only cites Landau for step 2; the route above is ours.

Steps 2a–2d (sums of two squares, Landau) are in the memo `AquiferMemo.SumsOfSquares`.

次: done (verify L1 on 2026-12-16; prior proof exists upstream, not posted).
-/
import FormalConjectures.ErdosProblems.«89»
import AquiferMemo.SumsOfSquares

open Finset Filter Asymptotics

namespace Erdos89Grid

/-- The number of sums of two squares in `[1, x]`. -/
noncomputable def B (x : ℕ) : ℕ := by
  classical exact #{m ∈ Icc 1 x | ∃ a b, m = a ^ 2 + b ^ 2}

/-! #### The grid (Landau's bound is `AquiferMemo.card_sumTwoSq_le`) -/

/-- The point `(i, j)` of the Euclidean plane. -/
noncomputable def gridPt (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), p.2]

/-- `gridPt` is injective. -/
lemma gridPt_injective : Function.Injective gridPt := by
  intro p q h
  have h0 := congrArg (fun v => (EuclideanSpace.equiv (Fin 2) ℝ) v 0) h
  have h1 := congrArg (fun v => (EuclideanSpace.equiv (Fin 2) ℝ) v 1) h
  simp [gridPt] at h0 h1
  exact Prod.ext h0 h1

/-- The distance between grid points is the square root of a sum of two squares of naturals. -/
lemma gridPt_dist_eq (p q : ℕ × ℕ) :
    dist (gridPt p) (gridPt q) =
      √(((Int.natAbs ((p.1 : ℤ) - q.1)) ^ 2 + (Int.natAbs ((p.2 : ℤ) - q.2)) ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp [gridPt, Real.dist_eq, sq_abs, Nat.cast_natAbs]

/-- `n ≤ k²` points of the `k × k` grid: at most `B (2k²)` distinct distances. -/
theorem minimal_le_B (n k : ℕ) (hn : n ≤ k ^ 2) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n ≤ B (2 * k ^ 2) := by
  classical
  set G : Finset (EuclideanSpace ℝ (Fin 2)) := (range k ×ˢ range k).image gridPt with hG
  have hGcard : #G = k ^ 2 := by
    rw [hG, card_image_of_injective _ gridPt_injective, card_product, card_range, sq]
  obtain ⟨P, hPG, hPn⟩ := exists_subset_card_eq (hGcard ▸ hn : n ≤ #G)
  have h1 : minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n ≤ distinctDistances P :=
    Nat.sInf_le ⟨P, hPn, rfl⟩
  refine h1.trans ?_
  set T : Finset ℕ := {m ∈ Icc 1 (2 * k ^ 2) | ∃ a b, m = a ^ 2 + b ^ 2} with hT
  have hsub : distanceSet P ⊆ T.image (fun m : ℕ => √(m : ℝ)) := by
    intro d hd
    simp only [distanceSet, mem_image, mem_offDiag] at hd
    obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := hd
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.1 (hPG hx)
    obtain ⟨⟨i', j'⟩, hq, rfl⟩ := mem_image.1 (hPG hy)
    rw [mem_image]
    refine ⟨_, ?_, (gridPt_dist_eq _ _).symm⟩
    simp only [hT, mem_filter, mem_Icc, mem_product, mem_range] at hp hq ⊢
    refine ⟨⟨?_, ?_⟩, _, _, rfl⟩
    · have hne : ¬ (i = i' ∧ j = j') := by
        rintro ⟨rfl, rfl⟩
        exact hxy rfl
      by_contra H
      apply hne
      have h0 : (Int.natAbs ((i : ℤ) - i')) ^ 2 + (Int.natAbs ((j : ℤ) - j')) ^ 2 = 0 := by
        omega
      simp only [Nat.add_eq_zero_iff, pow_eq_zero_iff two_ne_zero, Int.natAbs_eq_zero,
        sub_eq_zero, Nat.cast_inj] at h0
      exact h0
    · have ha : Int.natAbs ((i : ℤ) - i') ≤ k := by omega
      have hb : Int.natAbs ((j : ℤ) - j') ≤ k := by omega
      have := Nat.pow_le_pow_left ha 2
      have := Nat.pow_le_pow_left hb 2
      omega
  calc distinctDistances P = #(distanceSet P) := rfl
    _ ≤ #(T.image fun m : ℕ => √(m : ℝ)) := card_le_card hsub
    _ ≤ #T := card_image_le
    _ = B (2 * k ^ 2) := by simp only [hT, B]

/-- `B` is monotone. -/
lemma B_mono {x y : ℕ} (h : x ≤ y) : B x ≤ B y := by
  classical
  simp only [B]
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

theorem erdos_89_grid : (fun n => (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)) =O[atTop]
    (fun (n : ℕ) => n / (n : ℝ).log.sqrt) := by
  obtain ⟨C, hC⟩ := AquiferMemo.card_sumTwoSq_le
  refine IsBigO.of_bound (8 * |C|) ?_
  rw [eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  set k := Nat.sqrt n + 1 with hk
  have hnk : n ≤ k ^ 2 := by
    have : n < k * k := Nat.lt_succ_sqrt n
    rw [sq]; omega
  have hk8 : 2 * k ^ 2 ≤ 8 * n := by
    have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
    have h2 := Nat.sqrt_le' n
    have h3 : k ≤ 2 * Nat.sqrt n := by omega
    have := Nat.pow_le_pow_left h3 2
    rw [mul_pow] at this
    omega
  have hB : (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ) ≤ B (8 * n) := by
    exact_mod_cast (minimal_le_B n k hnk).trans (B_mono hk8)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hsqrt : 0 < √(Real.log n) := Real.sqrt_pos.2 hlog
  have hlog8 : Real.log n ≤ Real.log ((8 * n : ℕ) : ℝ) := by
    apply Real.log_le_log (by linarith)
    push_cast; linarith
  have hL : (B (8 * n) : ℝ) ≤ C * ((8 * n : ℕ) : ℝ) / √(Real.log ((8 * n : ℕ) : ℝ)) :=
    hC (8 * n) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ) ≤ B (8 * n) := hB
    _ ≤ C * ((8 * n : ℕ) : ℝ) / √(Real.log ((8 * n : ℕ) : ℝ)) := hL
    _ ≤ |C| * ((8 * n : ℕ) : ℝ) / √(Real.log ((8 * n : ℕ) : ℝ)) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * ((8 * n : ℕ) : ℝ) / √(Real.log n) := by
        gcongr
    _ = 8 * |C| * (n / √(Real.log n)) := by push_cast; ring

example : type_of% @erdos_89_grid = type_of% @Erdos89.erdos_89.variants.grid_upper_bound := rfl

end Erdos89Grid
