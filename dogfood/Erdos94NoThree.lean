/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/94.lean (Apache-2.0):
`Erdos94.erdos_94.variants.no_three_on_a_line` (Lefmann–Thiele 1995):
for any finite planar point set `P ⊂ ℝ²` with no three points collinear (`NonTrilinear P`),
`∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ C * (P.card : ℝ) ^ 3`.

Proof plan (ours; no paper read):
1. `collinear_of_planeOrient_eq_zero`: three points in `ℝ²` with `planeOrient a b c = 0`
   are collinear (`collinear_iff_exists_forall_eq_smul_vadd`).
2. `card_equidistant_le_two`: for `NonTrilinear P` and `x ≠ y`, at most 2 points `z ∈ P`
   satisfy `dist z x = dist z y` (otherwise 3 distinct equidistant points have
   `planeOrient a b c = 0` by `AquiferMemo.eq_of_dist_sq_eq_three`, hence are collinear).
3. `two_mul_distanceMultiplicity_le_sum_deg`: for each `u`,
   `2 * distanceMultiplicity P u ≤ ∑ z ∈ P, deg(z, u)` where
   `deg(z, u) = #{x ∈ P | x ≠ z ∧ dist z x = u}`.
4. `sum_sum_sq_deg_le`: double counting `∑ u, ∑ z, deg(z, u)²` counts triples
   `(z, x, y)` with `x ≠ z, y ≠ z, dist z x = dist z y`. Diagonal (`x = y`) gives
   `|P| * (|P| - 1)` and off-diagonal (`x ≠ y`) gives `≤ 2 * |P| * (|P| - 1)` by step 2,
   so `∑ u, ∑ z, deg(z, u)² ≤ 3 * |P| * (|P| - 1) ≤ 3 * |P|²`.
5. Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) on `∑ z, deg(z, u)` for each `u` and
   summing over `u ∈ distanceSet P` gives `4 * ∑ f(u)² ≤ 3 * |P|³`, i.e., `C = 3 / 4`.
-/
import FormalConjectures.ErdosProblems.«94»
import AquiferMemo.Plane

open EuclideanGeometry AquiferMemo

namespace Erdos94NoThree

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- In a planar point set with no three collinear points, at most two points are equidistant
from any two distinct points `x` and `y`. -/
lemma card_equidistant_le_two {P : Finset Plane}
    (hP : NonTrilinear (P : Set Plane)) {x y : Plane} (hxy : x ≠ y) :
    (P.filter fun z => dist z x = dist z y).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  simp only [Finset.mem_filter] at ha hb hc
  exact hP ha.1 hb.1 hc.1 hab hbc hac (collinear_of_equidistant hxy ha.2 hb.2 hc.2)

/-- Twice the distance multiplicity of `u` in `P` is at most the sum over `z ∈ P` of the
number of other points `x ∈ P` at distance `u` from `z`. -/
lemma two_mul_distanceMultiplicity_le_sum_deg {X : Type*} [MetricSpace X] [DecidableEq X]
    (P : Finset X) (u : ℝ) :
    2 * distanceMultiplicity P u ≤ ∑ z ∈ P, (P.filter fun x => x ≠ z ∧ dist z x = u).card := by
  classical
  unfold distanceMultiplicity
  refine le_trans (Nat.mul_div_le _ 2) ?_
  have hcard : (P.offDiag.filter fun pair => dist pair.1 pair.2 = u).card =
      ∑ z ∈ P, (P.filter fun x => x ≠ z ∧ dist z x = u).card := by
    have hoff : P.offDiag = (P ×ˢ P).filter fun p => p.1 ≠ p.2 := by
      ext ⟨a, b⟩
      simp [Finset.mem_offDiag, and_assoc]
    rw [hoff]
    simp only [Finset.card_filter]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : z ≠ x <;> by_cases h2 : dist z x = u <;> simp [h1, h2, ne_comm]
  exact hcard.le

/-- Double-counting isosceles triples in a `NonTrilinear` planar set `P`:
`∑ u ∈ distanceSet P, ∑ z ∈ P, deg(z, u)² ≤ 3 * |P| * (|P| - 1)`. -/
lemma sum_sum_sq_deg_le {P : Finset Plane} (hP : NonTrilinear (P : Set Plane)) :
    ∑ u ∈ distanceSet P, ∑ z ∈ P, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2 ≤
      3 * P.card * (P.card - 1) := by
  classical
  rw [Finset.sum_comm]
  have hstep : ∀ z ∈ P,
      ∑ u ∈ distanceSet P, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2 ≤
        ∑ p ∈ P ×ˢ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0 := by
    intro z _
    have hsq : ∀ u, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2 =
        ∑ p ∈ P ×ˢ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = u ∧ dist z p.2 = u then 1 else 0 := by
      intro u
      rw [sq, ← Finset.card_product, ← Finset.card_filter]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2
    · have h1 : (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) = 1 := by
        simp [hp]
      rw [h1]
      calc
        ∑ u ∈ distanceSet P,
            (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = u ∧ dist z p.2 = u then 1 else 0)
          ≤ ∑ u ∈ distanceSet P, if dist z p.1 = u then 1 else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs with ha hb
            · exact le_rfl
            · exact False.elim (hb ha.2.2.1)
            · exact Nat.zero_le _
            · exact le_rfl
        _ ≤ 1 := by
            rw [Finset.sum_ite_eq]
            by_cases hm : dist z p.1 ∈ distanceSet P <;> simp [hm]
    · have h0 : (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) = 0 := by
        simp [hp]
      rw [h0]
      have hzero : ∀ u ∈ distanceSet P,
          (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = u ∧ dist z p.2 = u then 1 else 0) = 0 := by
        intro u _
        have hne : ¬ (p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = u ∧ dist z p.2 = u) := by
          rintro ⟨h1, h2, h3, h4⟩
          exact hp ⟨h1, h2, h3.trans h4.symm⟩
        simp [hne]
      rw [Finset.sum_eq_zero hzero]
  calc
    ∑ z ∈ P, ∑ u ∈ distanceSet P, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2
      ≤ ∑ z ∈ P, ∑ p ∈ P ×ˢ P,
          if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0 :=
        Finset.sum_le_sum hstep
    _ = ∑ p ∈ P ×ˢ P, ∑ z ∈ P,
          if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 = p.2), ∑ z ∈ P,
            (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) +
        ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2), ∑ z ∈ P,
            (if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ P.card * (P.card - 1) + 2 * (P.card * (P.card - 1)) := by
        refine add_le_add ?_ ?_
        · have hdiag : ∀ p ∈ (P ×ˢ P).filter (fun p => p.1 = p.2),
              (∑ z ∈ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) ≤
                P.card - 1 := by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_product] at hp
            have hsub : (P.filter fun z => p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2) ⊆
                P.erase p.1 := by
              intro z hz
              simp only [Finset.mem_filter] at hz
              exact Finset.mem_erase.mpr ⟨hz.2.1.symm, hz.1⟩
            calc
              (∑ z ∈ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0)
                = (P.filter fun z => p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2).card :=
                  (Finset.card_filter _ _).symm
              _ ≤ (P.erase p.1).card := Finset.card_le_card hsub
              _ = P.card - 1 := Finset.card_erase_of_mem hp.1.1
          have hcard_diag : ((P ×ˢ P).filter fun p => p.1 = p.2).card = P.card := by
            rw [← Finset.card_image_of_injective P (f := fun x => (x, x)) (fun _ _ h => (Prod.mk.inj h).1)]
            congr 1
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨hx, _⟩, rfl⟩
              exact ⟨x, hx, rfl⟩
            · rintro ⟨a, ha, h⟩
              cases h
              exact ⟨⟨ha, ha⟩, rfl⟩
          calc
            ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 = p.2), _
              ≤ ∑ _p ∈ (P ×ˢ P).filter (fun p => p.1 = p.2), (P.card - 1) :=
                Finset.sum_le_sum hdiag
            _ = P.card * (P.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_diag]
        · have hoff : ∀ p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2),
              (∑ z ∈ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0) ≤ 2 := by
            intro p hp
            simp only [Finset.mem_filter] at hp
            calc
              (∑ z ∈ P, if p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2 then 1 else 0)
                = (P.filter fun z => p.1 ≠ z ∧ p.2 ≠ z ∧ dist z p.1 = dist z p.2).card :=
                  (Finset.card_filter _ _).symm
              _ ≤ (P.filter fun z => dist z p.1 = dist z p.2).card :=
                  Finset.card_le_card (fun z hz => by
                    simp only [Finset.mem_filter] at hz ⊢
                    exact ⟨hz.1, hz.2.2.2⟩)
              _ ≤ 2 := card_equidistant_le_two hP hp.2
          have hcard_off : ((P ×ˢ P).filter fun p => p.1 ≠ p.2).card = P.card * (P.card - 1) := by
            have hoff_eq : (P ×ˢ P).filter (fun p => p.1 ≠ p.2) = P.offDiag := by
              ext ⟨a, b⟩
              simp [Finset.mem_offDiag, and_assoc]
            rw [hoff_eq, Finset.offDiag_card]
            cases h : P.card with
            | zero => simp
            | succ n =>
              rw [← Nat.mul_sub_one]
          calc
            ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2), _
              ≤ ∑ _p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2), 2 := Finset.sum_le_sum hoff
            _ = 2 * (P.card * (P.card - 1)) := by
                rw [Finset.sum_const, smul_eq_mul, hcard_off, mul_comm]
    _ = 3 * P.card * (P.card - 1) := by ring

/-- Lefmann–Thiele (1995) bound (Erdős Problem 94, `no_three_on_a_line` variant):
for every finite planar set `P ⊂ ℝ²` with no three collinear points,
`∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ (3 / 4) * |P|³`. -/
theorem erdos_94_no_three_on_a_line :
    ∃ C > (0 : ℝ), ∀ P : Finset Plane, NonTrilinear (P : Set Plane) →
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤ C * (P.card : ℝ) ^ 3 := by
  classical
  refine ⟨3 / 4, by norm_num, fun P hP => ?_⟩
  have hcs : ∀ u ∈ distanceSet P,
      4 * (distanceMultiplicity P u : ℝ) ^ 2 ≤
        (P.card : ℝ) * ∑ z ∈ P, ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ) ^ 2 := by
    intro u _
    have hmul : (2 * (distanceMultiplicity P u : ℝ)) ≤
        ∑ z ∈ P, ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ) := by
      exact_mod_cast two_mul_distanceMultiplicity_le_sum_deg P u
    have hsq : (2 * (distanceMultiplicity P u : ℝ)) ^ 2 ≤
        (∑ z ∈ P, ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hcheb := sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun z => ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ))
    linarith
  have hsum4 : 4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) * ∑ u ∈ distanceSet P, ∑ z ∈ P,
        ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hcs
  have hdouble_nat :
      ∑ u ∈ distanceSet P, ∑ z ∈ P, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2 ≤
        3 * P.card ^ 2 := by
    calc
      ∑ u ∈ distanceSet P, ∑ z ∈ P, (P.filter fun x => x ≠ z ∧ dist z x = u).card ^ 2
        ≤ 3 * P.card * (P.card - 1) := sum_sum_sq_deg_le hP
      _ ≤ 3 * P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 3 * P.card ^ 2 := by ring
  have hdouble :
      ∑ u ∈ distanceSet P, ∑ z ∈ P,
        ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 2 := by
    exact_mod_cast hdouble_nat
  have h4 : 4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      3 * (P.card : ℝ) ^ 3 := by
    calc
      4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2
        ≤ (P.card : ℝ) * ∑ u ∈ distanceSet P, ∑ z ∈ P,
            ((P.filter fun x => x ≠ z ∧ dist z x = u).card : ℝ) ^ 2 := hsum4
      _ ≤ (P.card : ℝ) * (3 * (P.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg _)
      _ = 3 * (P.card : ℝ) ^ 3 := by ring
  linarith

example : (@Erdos94.erdos_94.variants.no_three_on_a_line : _) = @erdos_94_no_three_on_a_line := rfl

end Erdos94NoThree
