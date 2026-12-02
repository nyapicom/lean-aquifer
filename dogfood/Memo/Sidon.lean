/-
Memo entries on Sidon sets (Aquifer dogfooding, 2026-12).
From the proof of Erdős 30 `variants.erdos_turan` (dogfood/Erdos30ErdosTuran.lean). Apache-2.0.
`IsSidon` is formal-conjectures' definition (FormalConjecturesForMathlib).
-/
import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace AquiferMemo

/-- The windows: `sidonWindow A m t` is the set of `a ∈ A` with `a < t ≤ a + m`. -/
def sidonWindow (A : Finset ℕ) (m t : ℕ) : Finset ℕ := A.filter fun a => a < t ∧ t ≤ a + m

/-- Each element lies in exactly `m` windows: `Σ_{t < N + m + 1} |W t| = |A| m`. -/
lemma sum_card_sidonWindow (A : Finset ℕ) (N m : ℕ) (hA : A ⊆ Finset.range (N + 1)) :
    ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card = A.card * m := by
  simp only [sidonWindow, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.card_filter]
  have haN := Finset.mem_range.1 (hA ha)
  have : (Finset.range (N + m + 1)).filter (fun t => a < t ∧ t ≤ a + m) = Finset.Ioc a (a + m) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [this, Nat.card_Ioc]
  omega

/-- In a Sidon set, two distinct elements in the same window are determined by their
distances to the window's right end: `Σ_t |W t| (|W t| - 1) ≤ m (m - 1)`. -/
lemma sum_offDiag_sidonWindow (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ)) :
    ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).offDiag.card ≤ m * m - m := by
  rw [← Finset.card_sigma]
  have hcard : ((Finset.Icc 1 m).offDiag).card = m * m - m := by
    rw [Finset.offDiag_card, Nat.card_Icc]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun x => (x.1 - x.2.1, x.1 - x.2.2)) ?_ ?_
  · rintro ⟨t, a, b⟩ hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, sidonWindow, Finset.mem_filter,
      Finset.mem_Icc] at hx ⊢
    omega
  · rintro ⟨t, a, b⟩ hx ⟨t', a', b'⟩ hy e
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, sidonWindow, Finset.mem_filter] at hx hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, ⟨ha, hat, hta⟩, ⟨hb, hbt, htb⟩, hab⟩ := hx
    obtain ⟨-, ⟨ha', hat', hta'⟩, ⟨hb', hbt', htb'⟩, -⟩ := hy
    have hsum : a + b' = a' + b := by omega
    rcases hS a ha a' ha' b' hb' b hb hsum with h | h
    · obtain ⟨rfl, rfl⟩ := h
      obtain rfl : t = t' := by omega
      rfl
    · exact absurd h.1 hab

/-- **Erdős–Turán inequality** (window counting with Cauchy–Schwarz). A Sidon set
`A ⊆ {0, …, N}` with `k` elements satisfies `k² m ≤ (N + m + 1)(k + m)` for every window length
`m ≥ 1`. Use it to bound the size of a Sidon set (B₂ set) by `√N + O(N^{1/4})`, choosing
`m ≈ N^{3/4}`. -/
theorem sidon_window_bound (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.range (N + 1)) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m + 1) * (A.card + m) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_offDiag_sidonWindow A N m hS
  have hsq : ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card ^ 2 =
      ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).offDiag.card +
        ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.offDiag_card, sq]
    have := Nat.le_mul_self (sidonWindow A m t).card
    omega
  have hcs : (∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card) ^ 2 ≤
      (Finset.range (N + m + 1)).card * ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [h1, Finset.card_range, hsq, h1] at hcs
  refine le_of_mul_le_mul_right ?_ (show 0 < m by omega)
  calc A.card ^ 2 * m * m = (A.card * m) ^ 2 := by ring
    _ ≤ (N + m + 1) * (_ + A.card * m) := hcs
    _ ≤ (N + m + 1) * (m * m + A.card * m) := Nat.mul_le_mul_left _ (by omega)
    _ = (N + m + 1) * (A.card + m) * m := by ring

/-- The real-number step: `k² m ≤ (N + m + 1)(k + m)` with `m = ⌈N^{3/4}⌉` gives
`k ≤ √N + 5 N^{1/4}`. -/
lemma le_sqrt_add_of_window_bound (N k : ℕ) (hN : 1 ≤ N)
    (h : ∀ m : ℕ, 1 ≤ m → k ^ 2 * m ≤ (N + m + 1) * (k + m)) :
    (k : ℝ) ≤ (N : ℝ).sqrt + 5 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hxdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  have hx4 : x ^ 4 = N := by
    have := Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg N) (by norm_num)
    simpa using this
  have hsqrt : (N : ℝ).sqrt = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  set m := ⌈x ^ 3⌉₊ with hmdef
  have hm1 : x ^ 3 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have hmpos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hk : (k : ℝ) ^ 2 * m ≤ (N + m + 1) * (k + m) := by exact_mod_cast h m hmpos
  have hm0 : (0 : ℝ) < m := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (k : ℝ) ^ 2 ≤ (x + 2) * (k + m) := by
    have hNm : (N : ℝ) ≤ x * m := by
      rw [← hx4]; nlinarith
    refine le_of_mul_le_mul_right ?_ hm0
    nlinarith
  have h4 : (k : ℝ) ^ 2 ≤ (x + 2) * (k + x ^ 3 + 1) := by nlinarith
  by_contra hcon
  push Not at hcon
  have hpos : 0 < (k : ℝ) + (x ^ 2 + 5 * x) - x - 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hcon) hpos]

/-- **Erdős–Turán bound for Sidon sets.** A Sidon set (B₂ set) `A ⊆ {0, …, N}` with `N ≥ 1`
has at most `√N + 5 N^{1/4}` elements. Use it for upper bounds on the largest Sidon subset of
an interval, `h(N) ≤ √N + O(N^{1/4})`. -/
theorem sidon_card_le_sqrt_add (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.range (N + 1)) (hN : 1 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + 5 * (N : ℝ) ^ (4⁻¹ : ℝ) :=
  le_sqrt_add_of_window_bound N A.card hN fun _ hm => sidon_window_bound A N _ hS hA hm

end AquiferMemo
