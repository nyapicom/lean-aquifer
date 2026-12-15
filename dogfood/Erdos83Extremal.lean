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

General lemmas (`card_inter_inter_ge`, `card_compl_inter`, `card_powersetCard_inter_eq`) are in
memo `AquiferMemo.Counting`.
-/
import FormalConjectures.ErdosProblems.«83»
import AquiferMemo.Counting

open Finset

namespace Erdos83Extremal

/-! ### Section 1: definitions and pairwise intersections -/

/-- The first half `{i | i < 2n}` of `Fin (4n)`. -/
def L (n : ℕ) : Finset (Fin (4 * n)) := {i | (i : ℕ) < 2 * n}

lemma card_L (n : ℕ) : #(L n) = 2 * n := by
  rw [L, Fin.card_filter_val_lt]; omega

/-- The extremal family: `2n`-subsets with at least `n + 1` elements in `L n`. -/
def fam (n : ℕ) : Finset (Finset (Fin (4 * n))) :=
  {A ∈ powersetCard (2 * n) univ | n + 1 ≤ #(A ∩ L n)}

lemma two_le_card_inter (n : ℕ) {A B : Finset (Fin (4 * n))} (hA : A ∈ fam n) (hB : B ∈ fam n) :
    2 ≤ #(A ∩ B) := by
  have hA' := (mem_filter.1 hA).2
  have hB' := (mem_filter.1 hB).2
  have h := AquiferMemo.card_inter_inter_ge (L n) A B
  have h1 : #(A ∩ B ∩ L n) ≤ #(A ∩ B) := card_le_card inter_subset_left
  rw [card_L] at h
  omega

/-! ### Section 2: complement -/

/-- The families with at least `n + 1` and at most `n - 1` elements in `L n` have the same size. -/
lemma card_fam_eq_card_low (n : ℕ) :
    #(fam n) = #{A ∈ powersetCard (2 * n) (univ : Finset (Fin (4 * n))) | #(A ∩ L n) + 1 ≤ n} := by
  have hc : ∀ A : Finset (Fin (4 * n)), #A = 2 * n → #Aᶜ = 2 * n := by
    intro A hA
    rw [card_compl, Fintype.card_fin, hA]; omega
  have hle : ∀ A : Finset (Fin (4 * n)), #(A ∩ L n) ≤ 2 * n := fun A =>
    (card_le_card inter_subset_right).trans (card_L n).le
  refine card_nbij' (fun A => Aᶜ) (fun A => Aᶜ) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [fam, coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and]
      at hA ⊢
    refine ⟨hc A hA.1, ?_⟩
    rw [AquiferMemo.card_compl_inter, card_L]
    have := hle A
    omega
  · intro A hA
    simp only [fam, coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and]
      at hA ⊢
    refine ⟨hc A hA.1, ?_⟩
    rw [AquiferMemo.card_compl_inter, card_L]
    omega
  · intro A _; simp
  · intro A _; simp

/-! ### Section 3: middle layer -/

lemma card_mid (n : ℕ) :
    #{A ∈ powersetCard (2 * n) (univ : Finset (Fin (4 * n))) | #(A ∩ L n) = n} =
      (2 * n).choose n ^ 2 := by
  have h := AquiferMemo.card_powersetCard_inter_eq (L n) n n
  rw [show n + n = 2 * n by ring] at h
  rw [h, card_compl, Fintype.card_fin, card_L, show 4 * n - 2 * n = 2 * n by omega, sq]

/-! ### Section 4: assembly -/

lemma card_split (n : ℕ) :
    2 * #(fam n) + (2 * n).choose n ^ 2 = (4 * n).choose (2 * n) := by
  set S := powersetCard (2 * n) (univ : Finset (Fin (4 * n)))
  have hS : #S = (4 * n).choose (2 * n) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have h1 := card_filter_add_card_filter_not (s := S) (fun A => n + 1 ≤ #(A ∩ L n))
  have h2 := card_filter_add_card_filter_not (s := {A ∈ S | ¬ n + 1 ≤ #(A ∩ L n)})
    (fun A => #(A ∩ L n) = n)
  rw [filter_filter, filter_filter] at h2
  have e1 : {A ∈ S | ¬ n + 1 ≤ #(A ∩ L n) ∧ #(A ∩ L n) = n} = {A ∈ S | #(A ∩ L n) = n} :=
    filter_congr (fun A _ => by omega)
  have e2 : {A ∈ S | ¬ n + 1 ≤ #(A ∩ L n) ∧ ¬ #(A ∩ L n) = n} =
      {A ∈ S | #(A ∩ L n) + 1 ≤ n} :=
    filter_congr (fun A _ => by omega)
  rw [e1, e2, card_mid, ← card_fam_eq_card_low] at h2
  have : #(fam n) = #{A ∈ S | n + 1 ≤ #(A ∩ L n)} := rfl
  omega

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
