/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/83.lean (Apache-2.0):
`Erdos83.erdos_83.variants.ahlswede_khachatrian`, the complete intersection theorem
(Ahlswede–Khachatrian, Europ. J. Combin. 18 (1997) 125–136; free copy
https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf).

Proof plan (`pre L = {x | x < L}`, `fam r` = k-sets with `≥ t + r` elements in `pre (t + 2r)`,
`c = k - t + 1`). Only `∃ r` is needed, so no exact optimum, no uniqueness.
0. Small `n` (`n + t ≤ 2k`): every k-set is in `fam (k - t)`.
1. Shifting (`UV.compression {i} {j}`) keeps size, uniformity, t-intersection; an optimal family
   of least weight is left-compressed (`exists_optimal_leftComp`).
2. Complement-reverse duality `𝒜 ↦ {rev Aᶜ}`: optimal, left-compressed for `(n - k, n - 2k + t)`.
3. Lemma 6 of AK (pushing–pulling) as a one-step descent of prefix invariance: optimal +
   left-compressed + `c (t + 2r + 1) < n (r + 1)` + invariant on `pre L` with `L > t + 2r`
   ⇒ invariant on `pre (L - 1)` (`prefix_descent`; paper pp. 129–132, cases (a) and (b)).
   From `L = n` down: invariant on `pre (t + 2r)` (`prefixInv_window`).
4. Choose `r` least with `c (t + 2r + 1) < n (r + 1)`, `ρ ∈ {r, r - 1}` with
   `n ρ < c (t + 2ρ - 1)` (`choose_r`). Apply 3 to `𝒜` at `r` and to its dual at `k - t - ρ`.
5. Lemma 7 of AK in trace form (`cross_union`): a member's trace on `pre a` and another member's
   complement trace on `[b, n)` together have `≥ n - k + t` points. Hence `𝒜 ⊆ fam r` or
   `𝒜 ⊆ fam ρ` (`exists_subset_fam`), and `#F ≤ #𝒜 ≤ #(fam _)`.
Paper notes (steps with page numbers, Mathlib names, edge cases): dogfood/notes/erdos83-ak-paper.md.

次: Work section 1 (subagent): `tinter_compression`, `exists_optimal_leftComp`, `optimal_dual`,
`leftComp_dual`, `prefixInv_of_le`, `subset_fam_small`. Then section 2 (`choose_r`, `cross_union`,
`exists_subset_fam`, `prefixInv_window` from `prefix_descent`), then `prefix_descent` (AK Lemma 6).
-/
import FormalConjectures.ErdosProblems.«83»

open Finset

namespace Erdos83AK

variable {n : ℕ}

/-! ### Definitions -/

/-- All members have `k` elements. -/
def Uniform (k : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop := ∀ A ∈ 𝒜, #A = k

/-- Any two members (possibly equal) share at least `t` elements. -/
def TInter (t : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop := ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B)

/-- `𝒜` is a largest `k`-uniform `t`-intersecting family on `Fin n`. -/
def Optimal (k t : ℕ) (𝒜 : Finset (Finset (Fin n))) : Prop :=
  Uniform k 𝒜 ∧ TInter t 𝒜 ∧ ∀ ℬ : Finset (Finset (Fin n)), Uniform k ℬ → TInter t ℬ → #ℬ ≤ #𝒜

/-- Left-compressed: replacing an element `j` of a member by a smaller unused `i` stays inside. -/
def LeftComp (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜

/-- The prefix `{x | x < L}` of `Fin n`. -/
def pre (n L : ℕ) : Finset (Fin n) := {x | (x : ℕ) < L}

/-- Membership of a `k`-set in `𝒜` depends only on its trace on `pre n L`. -/
def PrefixInv (k : ℕ) (𝒜 : Finset (Finset (Fin n))) (L : ℕ) : Prop :=
  ∀ B C : Finset (Fin n), #B = k → #C = k → B ∩ pre n L = C ∩ pre n L → (B ∈ 𝒜 ↔ C ∈ 𝒜)

/-- The Ahlswede–Khachatrian family, written as in the formal-conjectures statement. -/
def fam (n k t r : ℕ) : Finset (Finset (Fin n)) :=
  {A : Finset (Fin n) | A.card = k ∧ t + r ≤ (A.filter fun i : Fin n => (i : ℕ) < t + 2 * r).card}

/-- Complement, then reverse the ground set: the dual family. -/
def dual (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  𝒜.image fun A => (Aᶜ).map Fin.revPerm.toEmbedding

/-! ### Section 1: shifting, optimal left-compressed families, duality -/

/-- Shifting (UV-compression with singletons) keeps a family `t`-intersecting. -/
lemma tinter_compression {t : ℕ} (i j : Fin n) {𝒜 : Finset (Finset (Fin n))}
    (h : TInter t 𝒜) : TInter t (UV.compression {i} {j} 𝒜) := by
  sorry

/-- There is a largest `k`-uniform `t`-intersecting family that is left-compressed
(take one of least total weight `∑ A, ∑ a ∈ A, a`; a nontrivial shift would lower it). -/
lemma exists_optimal_leftComp (n k t : ℕ) :
    ∃ 𝒜 : Finset (Finset (Fin n)), Optimal k t 𝒜 ∧ LeftComp 𝒜 := by
  sorry

/-- The dual of a largest `k`-uniform `t`-intersecting family is a largest `(n - k)`-uniform
`(n - 2k + t)`-intersecting family. -/
lemma optimal_dual {k t : ℕ} (hkn : k ≤ n) (hn : 2 * k ≤ n + t) {𝒜 : Finset (Finset (Fin n))}
    (h : Optimal k t 𝒜) : Optimal (n - k) (n + t - 2 * k) (dual 𝒜) := by
  sorry

/-- The dual of a left-compressed family is left-compressed. -/
lemma leftComp_dual {𝒜 : Finset (Finset (Fin n))} (h : LeftComp 𝒜) : LeftComp (dual 𝒜) := by
  sorry

/-- Every family is prefix invariant on a prefix covering the ground set. -/
lemma prefixInv_of_le {k L : ℕ} (𝒜 : Finset (Finset (Fin n))) (hL : n ≤ L) :
    PrefixInv k 𝒜 L := by
  sorry

/-! ### Section 3: Lemma 6 of AK (pushing–pulling) as a descent -/

/-- AK Lemma 6, one step: an optimal left-compressed family invariant on `pre L`, with
`L > t + 2r` and `(k - t + 1)(t + 2r + 1) < n (r + 1)`, is invariant on `pre (L - 1)`. -/
lemma prefix_descent {k t r L : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) (hL : t + 2 * r < L) (hinv : PrefixInv k 𝒜 L) :
    PrefixInv k 𝒜 (L - 1) := by
  sorry

/-- AK Lemma 6: an optimal left-compressed family is invariant on `pre (t + 2r)` when
`(k - t + 1)(t + 2r + 1) < n (r + 1)`. -/
lemma prefixInv_window {k t r : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    (hr : (k - t + 1) * (t + 2 * r + 1) < n * (r + 1)) {𝒜 : Finset (Finset (Fin n))}
    (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) : PrefixInv k 𝒜 (t + 2 * r) := by
  sorry

/-! ### Section 2: choice of `r`, Lemma 7 of AK, assembly -/

/-- The two parameters: `r` with `(k-t+1)(t+2r+1) < n (r+1)` and `ρ ≤ r ≤ ρ + 1` with
`n ρ < (k-t+1)(t+2ρ-1)` (the dual condition). False for `t = 1` (`ρ = 0` fails). -/
lemma choose_r {n k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t) :
    ∃ r ρ : ℕ, ρ ≤ r ∧ r ≤ ρ + 1 ∧ ρ ≤ k - t ∧
      (k - t + 1) * (t + 2 * r + 1) < n * (r + 1) ∧ n * ρ < (k - t + 1) * (t + 2 * ρ - 1) := by
  sorry

/-- AK Lemma 7, trace form: for an optimal left-compressed `𝒜` invariant on `pre a`, whose
dual is invariant on `pre b'` (so `𝒜`'s complements are determined on `[n - b', n)`), the trace
of a member `B` on `pre a` and the complement trace of a member `C` on `[n - b', n)` cover
at least `n - k + t` points. -/
lemma cross_union {k t a b' : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜)
    (ha : PrefixInv k 𝒜 a) (hb : PrefixInv (n - k) (dual 𝒜) b') {B C : Finset (Fin n)}
    (hB : B ∈ 𝒜) (hC : C ∈ 𝒜) :
    n - k + t ≤ #((B ∩ pre n a) ∪ (Cᶜ ∩ ({x | n - b' ≤ (x : ℕ)} : Finset (Fin n)))) := by
  sorry

/-- AK §5: an optimal left-compressed family lies inside some `fam n k t r`. -/
lemma exists_subset_fam {k t : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hn : 2 * k < n + t)
    {𝒜 : Finset (Finset (Fin n))} (hopt : Optimal k t 𝒜) (hlc : LeftComp 𝒜) :
    ∃ r, 𝒜 ⊆ fam n k t r := by
  sorry

/-- Small ground sets: every `k`-uniform family lies in `fam n k t (k - t)`. -/
lemma subset_fam_small {k t : ℕ} (htk : t ≤ k) (hn : n + t ≤ 2 * k)
    {F : Finset (Finset (Fin n))} (hF : ∀ A ∈ F, A.card = k) : F ⊆ fam n k t (k - t) := by
  sorry

theorem erdos_83_ak (m k t : ℕ) (ht : 2 ≤ t) (htk : t ≤ k) (hkm : k ≤ m)
    (F : Finset (Finset (Fin m))) (hF : ∀ A ∈ F, A.card = k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card) :
    ∃ r : ℕ, F.card ≤ ({A : Finset (Fin m) | A.card = k ∧
      t + r ≤ (A.filter fun i : Fin m => (i : ℕ) < t + 2 * r).card} : Finset _).card := by
  by_cases hsmall : m + t ≤ 2 * k
  · exact ⟨k - t, card_le_card (subset_fam_small htk hsmall hF)⟩
  · obtain ⟨𝒜, hopt, hlc⟩ := exists_optimal_leftComp m k t
    obtain ⟨r, hr⟩ := exists_subset_fam ht htk (by omega) hopt hlc
    exact ⟨r, (hopt.2.2 F hF hinter).trans (card_le_card hr)⟩

example : type_of% @erdos_83_ak = type_of% @Erdos83.erdos_83.variants.ahlswede_khachatrian := rfl

end Erdos83AK
