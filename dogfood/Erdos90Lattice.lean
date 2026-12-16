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

Steps 1-3 are in the memo `AquiferMemo.Packing` (`N` → `ballCount`, `card_le_of_separated` →
`card_le_of_separated_in_ball`, `finite_of_separated` → `finite_inter_closedBall_of_separated`,
`lintegral_N_ge/le` → `lintegral_ballCount_ge/le`, `exists_gap` → `exists_uniform_ratio_lt`,
`exists_good_center` → `exists_ballCount_shrink_ge`; `Separated` is `Set.Pairwise`).

Palomar に申請済み（2026-12-16、submission `exlpeeg5eoj0`、nyapicom/erdos90-lattice-reduction）。
-/
import FormalConjectures.ErdosProblems.«90»
import AquiferMemo.Packing

open MeasureTheory Metric Filter EuclideanGeometry AquiferMemo
open scoped ENNReal

namespace Erdos90Lattice

/-- Ordered pairs at distance `1` are at most twice the unordered ones (`unitDistNum`). -/
theorem card_ordered_unit_pairs_le {X : Type*} [MetricSpace X] (s : Finset X) :
    (Finset.filter (fun p : X × X => dist p.1 p.2 = 1) (s ×ˢ s)).card ≤ 2 * unitDistNum s := by
  classical
  unfold unitDistNum
  convert card_filter_product_le_two_mul_card_sym2 s (fun x y => dist x y = 1)
    (fun x y h => by rw [dist_comm]; exact h)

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
  classical
  set E := EuclideanSpace ℝ (Fin (2*d))
  set L : Set E := (Λ : Set E)
  have hfr : Module.finrank ℝ E = 2 * d := finrank_euclideanSpace_fin
  have hsep : L.Pairwise fun x y => ρ ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    have := hΛ ⟨x - y, Λ.sub_mem hx hy⟩
      (fun h => hxy (sub_eq_zero.1 (congrArg Subtype.val h)))
    exact this
  obtain ⟨t, ht1, htα⟩ := exists_ballCount_shrink_ge hρ hsep (Λ.zero_mem) hR
  rw [hfr] at htα
  -- the points of `Λ` in a ball around `t`
  have hball : ∀ r : ℝ, ∃ A : Finset Λ, (∀ x : Λ, x ∈ A ↔ ‖(x : E) - t‖ ≤ r) ∧
      A.card = ballCount L t r := by
    intro r
    have hfin := finite_inter_closedBall_of_separated hρ hsep t r
    have hpre := Set.Finite.preimage (f := ((↑) : Λ → E)) Subtype.val_injective.injOn hfin
    refine ⟨hpre.toFinset, fun x => ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    · rw [← Set.ncard_eq_toFinset_card _ hpre,
        Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
      · rfl
      · intro x hx
        exact ⟨⟨x, hx.1⟩, rfl⟩
  obtain ⟨A, hA, hAc⟩ := hball R
  obtain ⟨B, hB, hBc⟩ := hball (R - 1)
  have hUc : (A.image π).card = A.card := Finset.card_image_of_injective _ hπ
  refine ⟨A.image π, ?_, ?_, ?_⟩
  · rw [hUc, hAc]; exact ht1
  · rw [hUc, hAc]; exact (ballCount_le hρ hsep t (by linarith)).trans_eq (by rw [hfr])
  · have hpairs : B.card * S.card ≤
        (Finset.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)
          (A.image π ×ˢ A.image π)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun q : Λ × Λ => (π q.1, π (q.1 + q.2)))
        (fun q hq => ?_) (fun q hq q' hq' h => ?_)
      · rw [Finset.mem_coe, Finset.mem_product] at hq
        have hx := (hB q.1).1 hq.1
        have hv := hS_norm q.2 hq.2
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ ((hA _).2 (by linarith)),
            Finset.mem_image_of_mem _ ((hA _).2 ?_)⟩, ?_⟩
        · rw [Submodule.coe_add]
          calc ‖(q.1 : E) + q.2 - t‖ = ‖((q.1 : E) - t) + q.2‖ := by congr 1; abel
            _ ≤ ‖(q.1 : E) - t‖ + ‖(q.2 : E)‖ := norm_add_le _ _
            _ ≤ R := by linarith
        · show dist (π q.1) (π (q.1 + q.2)) = 1
          rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg, hS_proj q.2 hq.2]
      · simp only [Prod.mk.injEq] at h
        have h1 := hπ h.1
        have h2 := hπ h.2
        rw [h1] at h2
        exact Prod.ext h1 (add_left_cancel h2)
    have hP := card_ordered_unit_pairs_le (A.image π)
    have hpairsR : (B.card : ℝ) * S.card ≤ 2 * (unitDistNum (A.image π) : ℝ) := by
      exact_mod_cast hpairs.trans hP
    rw [hUc]
    rw [← hAc, ← hBc] at htα
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htα hS0]

example : type_of% @sawin_lattice_reduction = type_of% @Erdos90.sawin_lattice_reduction := rfl

end Erdos90Lattice
