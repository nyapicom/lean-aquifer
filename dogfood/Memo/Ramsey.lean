/-
Memo entries on infinite Ramsey theory for sequences of naturals (Aquifer dogfooding, 2026-12).
-/
import Mathlib

/-! Infinite Ramsey for pairs and triples of natural numbers. -/

namespace AquiferMemo

/-- Pigeonhole for sequences: a sequence with values in a finite type is constant along a
strictly increasing subsequence (to extract a monochromatic subsequence). -/
theorem exists_strictMono_const {β : Type*} [Finite β] (b : ℕ → β) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ k, ∀ i, b (ψ i) = k := by
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber b
  have hI : (b ⁻¹' {k}).Infinite := Set.infinite_coe_iff.mp hk
  exact ⟨Nat.nth (· ∈ b ⁻¹' {k}), Nat.nth_strictMono hI, k,
    fun i => by simpa using Nat.nth_mem_of_infinite hI i⟩

/-- The diagonal construction behind infinite Ramsey: if every infinite set of naturals has an
infinite subset `T` with a label `b` such that `Q a T b` (for any given `a`), and `Q` passes to
subsets, then there is an increasing sequence `x` with labels `b i` such that
`Q (x i) {x j | j > i} (b i)` for every `i`. -/
theorem exists_diag_seq {β : Type*} (Q : ℕ → Set ℕ → β → Prop)
    (hQ : ∀ a T T' b, T' ⊆ T → Q a T b → Q a T' b)
    (step : ∀ a (S : Set ℕ), S.Infinite → ∃ T ⊆ S, T.Infinite ∧ ∃ b, Q a T b) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ ∃ b : ℕ → β, ∀ i, Q (x i) (x '' Set.Ioi i) (b i) := by
  have step' : ∀ S : {S : Set ℕ // S.Infinite}, ∃ T : {T : Set ℕ // T.Infinite},
      T.1 ⊆ S.1 \ Set.Iic (sInf S.1) ∧ ∃ b, Q (sInf S.1) T.1 b := by
    intro S
    obtain ⟨T, hTS, hT, b, hb⟩ := step (sInf S.1) _ (S.2.sdiff (Set.finite_Iic _))
    exact ⟨⟨T, hT⟩, hTS, b, hb⟩
  choose g hg using step'
  let f : ℕ → {S : Set ℕ // S.Infinite} := fun n => g^[n] ⟨Set.univ, Set.infinite_univ⟩
  have hf : ∀ n, f (n + 1) = g (f n) := fun n => Function.iterate_succ_apply' g n _
  choose b hb using fun n => (hg (f n)).2
  have hsub : ∀ n, (f (n + 1)).1 ⊆ (f n).1 \ Set.Iic (sInf (f n).1) := fun n => by
    rw [hf]; exact (hg (f n)).1
  have hanti : Antitone fun n => (f n).1 :=
    antitone_nat_of_succ_le fun n => (hsub n).trans Set.sdiff_subset
  have hmem : ∀ n, sInf (f n).1 ∈ (f n).1 := fun n => Nat.sInf_mem (f n).2.nonempty
  refine ⟨fun n => sInf (f n).1, strictMono_nat_of_lt_succ fun n => ?_, b, fun i => ?_⟩
  · have := (hsub n (hmem (n + 1))).2
    simpa using this
  · refine hQ _ (g (f i)).1 _ _ ?_ (hb i)
    rintro _ ⟨j, hj, rfl⟩
    rw [← hf]
    exact hanti (Nat.succ_le_of_lt hj) (hmem j)

/-- Infinite Ramsey theorem for pairs with finitely many colours: a colouring of the pairs `i < j`
of `ℕ` is constant on the pairs of some infinite (strictly increasing) subsequence. Use it to
extract a monochromatic subsequence from a sequence with a pair colouring. -/
theorem ramsey_pairs_nat {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ i j, i < j → c (φ i) (φ j) = k := by
  obtain ⟨x, hx, b, hb⟩ := exists_diag_seq (fun a T k => ∀ y ∈ T, c a y = k)
    (fun a T T' k h hT y hy => hT y (h hy))
    (fun a S hS => by
      have := hS.to_subtype
      obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber (fun y : S => c a y)
      refine ⟨Subtype.val '' ((fun y : S => c a y) ⁻¹' {k}), ?_, ?_, k, ?_⟩
      · rintro _ ⟨y, _, rfl⟩; exact y.2
      · exact (Set.infinite_coe_iff.mp hk).image Subtype.val_injective.injOn
      · rintro _ ⟨y, hy, rfl⟩; exact hy)
  obtain ⟨ψ, hψ, k, hk⟩ := exists_strictMono_const b
  refine ⟨x ∘ ψ, hx.comp hψ, k, fun i j hij => ?_⟩
  rw [← hk i]
  exact hb (ψ i) _ ⟨ψ j, hψ hij, rfl⟩

/-- Infinite Ramsey for pairs inside an infinite set of naturals: a finite colouring of pairs
`y < z` is constant on the pairs of some infinite subset. -/
theorem ramsey_pairs_set {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) {S : Set ℕ} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ k, ∀ y ∈ T, ∀ z ∈ T, y < z → c y z = k := by
  have he : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hS
  obtain ⟨φ, hφ, k, hk⟩ := ramsey_pairs_nat fun i j => c (Nat.nth (· ∈ S) i) (Nat.nth (· ∈ S) j)
  refine ⟨Set.range (Nat.nth (· ∈ S) ∘ φ), ?_,
    Set.infinite_range_of_injective (he.comp hφ).injective, k, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact Nat.nth_mem_of_infinite hS _
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact hk i j ((he.comp hφ).lt_iff_lt.mp h)

open scoped Classical in
/-- Infinite Ramsey theorem for triples with two colours: a colouring (a predicate) of the triples
`i < j < k` of `ℕ` holds on all triples of some infinite subsequence or fails on all of them. -/
theorem ramsey_triples_nat (c : ℕ → ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ i j k, i < j → j < k → c (φ i) (φ j) (φ k)) ∨
        (∀ i j k, i < j → j < k → ¬ c (φ i) (φ j) (φ k))) := by
  obtain ⟨x, hx, b, hb⟩ := exists_diag_seq (β := Bool)
    (fun a T k => ∀ y ∈ T, ∀ z ∈ T, y < z → (c a y z ↔ k = true))
    (fun a T T' k h hT y hy z hz => hT y (h hy) z (h hz))
    (fun a S hS => by
      obtain ⟨T, hTS, hT, k, hk⟩ := ramsey_pairs_set (fun y z => decide (c a y z)) hS
      exact ⟨T, hTS, hT, k, fun y hy z hz hyz => by rw [← hk y hy z hz hyz]; simp⟩)
  obtain ⟨ψ, hψ, k, hk⟩ := exists_strictMono_const b
  have key : ∀ i j l, i < j → j < l → (c (x (ψ i)) (x (ψ j)) (x (ψ l)) ↔ k = true) := by
    intro i j l hij hjl
    rw [← hk i]
    exact hb (ψ i) _ ⟨ψ j, hψ hij, rfl⟩ _ ⟨ψ l, hψ (hij.trans hjl), rfl⟩ (hx (hψ hjl))
  refine ⟨x ∘ ψ, hx.comp hψ, ?_⟩
  cases k
  · right; intro i j l hij hjl h; simpa using (key i j l hij hjl).mp h
  · left; intro i j l hij hjl; exact (key i j l hij hjl).mpr rfl

end AquiferMemo
