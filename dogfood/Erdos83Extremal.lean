/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/83.lean (Apache-2.0):
`Erdos83.erdos_83.variants.extremal`, the bound `(C(4n,2n) - C(2n,n)²) / 2` of Erdős 83 is
attained by the `2n`-subsets of `[4n]` with at least `n + 1` elements in the first half `L`.

Proof plan (`low A = #(A ∩ L)`, `L = {i | i < 2n}`, `#L = 2n`):
1. Pairwise intersections: `low A, low B ≥ n + 1` inside `L` of size `2n` give `#(A ∩ B ∩ L) ≥ 2`.
2. Complement `A ↦ Aᶜ` keeps `#A = 2n` and sends `low A` to `2n - low A`, so the families
   `low ≥ n + 1` and `low ≤ n - 1` have the same size.
3. Middle: `#{A | #A = i + j, #(A ∩ s) = i} = C(#s, i) C(#sᶜ, j)` via `A ↦ (A ∩ s, A \ s)`.
4. Arithmetic: `2 #F + C(2n,n)² = C(4n,2n)`.

Next: Work (one section, all `sorry`s)
-/
import FormalConjectures.ErdosProblems.«83»

open Finset

namespace Erdos83Extremal

/-! ### Section 1: definitions and pairwise intersections -/

/-- The first half `{i | i < 2n}` of `Fin (4n)`. -/
def L (n : ℕ) : Finset (Fin (4 * n)) := {i | (i : ℕ) < 2 * n}

lemma card_L (n : ℕ) : #(L n) = 2 * n := by
  sorry

/-- The extremal family: `2n`-subsets with at least `n + 1` elements in `L n`. -/
def fam (n : ℕ) : Finset (Finset (Fin (4 * n))) :=
  {A ∈ powersetCard (2 * n) univ | n + 1 ≤ #(A ∩ L n)}

/-- Two subsets each meeting a set of size `m` in more than `m / 2` elements share at least
`a + b - m` of its elements. -/
lemma card_inter_inter_ge {α : Type*} [DecidableEq α] (s A B : Finset α) :
    #(A ∩ s) + #(B ∩ s) ≤ #s + #(A ∩ B ∩ s) := by
  sorry

lemma two_le_card_inter (n : ℕ) {A B : Finset (Fin (4 * n))} (hA : A ∈ fam n) (hB : B ∈ fam n) :
    2 ≤ #(A ∩ B) := by
  sorry

/-! ### Section 2: complement -/

lemma card_compl_inter {α : Type*} [Fintype α] [DecidableEq α] (s A : Finset α) :
    #(Aᶜ ∩ s) = #s - #(A ∩ s) := by
  sorry

/-- The families with at least `n + 1` and at most `n - 1` elements in `L n` have the same size. -/
lemma card_fam_eq_card_low (n : ℕ) :
    #(fam n) = #{A ∈ powersetCard (2 * n) (univ : Finset (Fin (4 * n))) | #(A ∩ L n) + 1 ≤ n} := by
  sorry

/-! ### Section 3: middle layer -/

/-- The number of `(i + j)`-subsets meeting `s` in exactly `i` elements is `C(#s, i) C(#sᶜ, j)`. -/
lemma card_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (i j : ℕ) :
    #{A ∈ powersetCard (i + j) (univ : Finset α) | #(A ∩ s) = i} =
      (#s).choose i * (#sᶜ).choose j := by
  sorry

lemma card_mid (n : ℕ) :
    #{A ∈ powersetCard (2 * n) (univ : Finset (Fin (4 * n))) | #(A ∩ L n) = n} =
      (2 * n).choose n ^ 2 := by
  sorry

/-! ### Section 4: assembly -/

lemma card_split (n : ℕ) :
    2 * #(fam n) + (2 * n).choose n ^ 2 = (4 * n).choose (2 * n) := by
  sorry

theorem erdos_83_extremal (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 := by
  refine ⟨fam n, fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2,
    fun A hA B hB => two_le_card_inter n hA hB, ?_⟩
  have := card_split n
  omega

example : type_of% @erdos_83_extremal = type_of% @Erdos83.erdos_83.variants.extremal := rfl

end Erdos83Extremal
