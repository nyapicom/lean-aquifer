/-
Memo entries on Sidon sets (Aquifer dogfooding, 2026-12).
From the proofs of Erdős 30 `variants.erdos_turan` (dogfood/Erdos30ErdosTuran.lean),
`variants.lindstrom` (dogfood/Erdos30Lindstrom.lean) and `variants.balogh_furedi_roy`
(dogfood/Erdos30BFR.lean), the lower bound of `variants.singer` (dogfood/Erdos30Singer.lean), and
Erdős 41 `variants.pairwise` (dogfood/Erdos41Pairwise.lean), Erdős 43 `parts.ii`
(dogfood/Erdos43PartsII.lean), Erdős 329 `variants.lower_bound` (dogfood/Erdos329Lower.lean),
and Erdős 156 `variants.ruzsa_upper_bound` (dogfood/Erdos156Ruzsa.lean).
Apache-2.0.
`IsSidon` is formal-conjectures' definition (FormalConjecturesForMathlib).
-/
import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic
import Compfiles.Imo1974P4
import AquiferMemo.Counting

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

/-- **Translating a Sidon set.** A Sidon set of naturals stays Sidon when all its elements are
shifted down by a constant `c` at most each of them (`A - c`). Use it to move a Sidon set in
`{1, …, N}` (or `{c, …}`) to one starting at `0`. -/
lemma isSidon_image_sub (A : Finset ℕ) (c : ℕ) (hS : IsSidon (A : Set ℕ)) (hc : ∀ a ∈ A, c ≤ a) :
    IsSidon ((A.image fun a => a - c : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  have := hc a₁ ha₁; have := hc b₁ hb₁; have := hc a₂ ha₂; have := hc b₂ hb₂
  rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **Erdős–Turán inequality on `{1, …, N}`.** A Sidon set `A ⊆ {1, …, N}` with `k` elements
satisfies `k² m ≤ (N + m)(k + m)` for every window length `m ≥ 1` (the `{0, …, N}` version
`sidon_window_bound` shifted by one). -/
lemma sidon_window_bound_Icc (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m) * (A.card + m) := by
  have h1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.1 (hA ha)).1
  have hinj : Set.InjOn (fun a => a - 1) (A : Set ℕ) := fun a ha b hb e => by
    have := h1 a ha; have := h1 b hb; simp only at e; omega
  have hcard : (A.image fun a => a - 1).card = A.card := Finset.card_image_of_injOn hinj
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
      have := Finset.mem_Icc.1 (hA ha); omega
    subst this; simp
  have hsub : (A.image fun a => a - 1) ⊆ Finset.range (N - 1 + 1) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have := Finset.mem_Icc.1 (hA ha)
    exact Finset.mem_range.2 (by omega)
  have := AquiferMemo.sidon_window_bound _ (N - 1) m (isSidon_image_sub A 1 hS h1) hsub hm
  rw [hcard, show N - 1 + m + 1 = N + m by omega] at this
  exact this

/-- The real-number step of Lindström's bound: if `k² m ≤ (N + m)(k + m)` for all `m ≥ 1`, then
`k ≤ √N + N^{1/4} + 1` (take `m = ⌈N^{3/4}⌉`). -/
lemma le_sqrt_add_rpow_add_one (N k : ℕ) (hN : 1 ≤ N)
    (h : ∀ m : ℕ, 1 ≤ m → k ^ 2 * m ≤ (N + m) * (k + m)) :
    (k : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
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
  have hk : (k : ℝ) ^ 2 * m ≤ (x ^ 4 + m) * (k + m) := by
    rw [hx4]; exact_mod_cast h m hmpos
  set B : ℝ := x ^ 2 + x + 1 with hB
  set d : ℝ := (m : ℝ) - x ^ 3 with hd
  have hmd : (m : ℝ) = x ^ 3 + d := by rw [hd]; ring
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d < 1 := by rw [hd]; linarith
  -- step 2: m B² ≥ (N + m)(B + m)
  have hf : (x ^ 4 + m) * (B + m) ≤ m * B ^ 2 := by
    have e : (m : ℝ) * B ^ 2 - (x ^ 4 + m) * (B + m) = x ^ 5 + d * (2 * x ^ 2 + x) - d ^ 2 := by
      rw [hmd, hB]; ring
    have : d ^ 2 ≤ d * (2 * x ^ 2 + x) := by nlinarith
    nlinarith [pow_pos (show (0 : ℝ) < x by linarith) 5]
  -- step 3
  by_contra hcon
  push Not at hcon
  have hkB : 0 < (k : ℝ) - B := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h3 : (m : ℝ) * (k + B) ≤ x ^ 4 + m := by
    have : ((k : ℝ) - B) * (m * (k + B) - (x ^ 4 + m)) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hkB (sub_pos.2 hc)]
  have h4 : 2 * x ^ 3 * B ≤ (m : ℝ) * (k + B) := by nlinarith
  have h5 : x ^ 4 + x ^ 3 + 1 < 2 * x ^ 3 * B := by
    rw [hB]; nlinarith [pow_pos (show (0 : ℝ) < x by linarith) 5, pow_pos (show (0 : ℝ) < x by linarith) 4]
  linarith

/-- **Lindström's bound for Sidon sets** (1969). A Sidon set (B₂ set) `A ⊆ {1, …, N}` has at
most `√N + N^{1/4} + 1` elements, for every `N`. Use it for the explicit upper bound
`h(N) ≤ N^{1/2} + N^{1/4} + 1` on the largest Sidon subset of `{1, …, N}`. -/
theorem sidon_card_le_sqrt_add_rpow_add_one (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by simpa using hA
    subst this
    simp only [Finset.card_empty, CharP.cast_eq_zero]
    positivity
  exact le_sqrt_add_rpow_add_one N A.card hN fun m hm => sidon_window_bound_Icc A N m hS hA hm

/-! ### Balogh–Füredi–Roy and O'Bryant: `h(N) ≤ √N + 0.99703 N^{1/4}` for large `N`

From the proofs of Erdős 30 `variants.balogh_furedi_roy` (dogfood/Erdos30BFR.lean, constant 0.998)
and `variants.obryant` (dogfood/Erdos30OBryant.lean: the same argument with tighter constants
reaches O'Bryant's 0.99703), after
Balogh–Füredi–Roy (Amer. Math. Monthly 130 (2023), arXiv:2103.15850), with their case (iii)
replaced by a bound on each of the four end blocks of windows. Two ingredients, each reusable:
the variance of the window counts (`sum_sq_card_sidonWindow_sub_le`, `sidon_window_blocks`) and
Lindström's count of the pairs of order `≤ ℓ` with slack for long pairs (`sidon_lindstrom_slack`).
-/

section BFR

open Finset

-- ### Windows

/-- In a Sidon set, the window counts satisfy `Σ_t |W t|² ≤ k m + m (m - 1)`. -/
lemma sum_sq_card_sidonWindow (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) :
    ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card ^ 2 ≤ A.card * m + (m * m - m) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_offDiag_sidonWindow A N m hS
  have hsq : ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card ^ 2 =
      ∑ t ∈ range (N + m + 1), (sidonWindow A m t).offDiag.card +
        ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [offDiag_card, sq]
    have := Nat.le_mul_self (sidonWindow A m t).card
    omega
  omega

/-- **Variance of the window counts.** For a Sidon set `A ⊆ {0, …, N}`, any set `T` of windows and
any real `c`: `Σ_{t∈T} (|W t| - c)² ≤ k m + m² - 2 c k m + c² (N + m + 1)`. -/
lemma sum_sq_card_sidonWindow_sub_le (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (T : Finset ℕ) (hT : T ⊆ range (N + m + 1)) (c : ℝ) :
    ∑ t ∈ T, (((sidonWindow A m t).card : ℝ) - c) ^ 2 ≤
      A.card * m + m * m - 2 * c * A.card * m + c ^ 2 * (N + m + 1) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_sq_card_sidonWindow A N m hS hA
  have h1' : ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) = A.card * m := by
    exact_mod_cast h1
  have h2' : ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) ^ 2 ≤ A.card * m + m * m := by
    have : ((A.card * m + (m * m - m) : ℕ) : ℝ) ≤ A.card * m + m * m := by
      push_cast [Nat.cast_sub (Nat.le_mul_self m)]
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    exact le_trans (by exact_mod_cast h2) this
  calc ∑ t ∈ T, (((sidonWindow A m t).card : ℝ) - c) ^ 2
      ≤ ∑ t ∈ range (N + m + 1), (((sidonWindow A m t).card : ℝ) - c) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _
    _ = ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) ^ 2 -
          2 * c * ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) +
          c ^ 2 * (N + m + 1) := by
        have e : ∀ t, (((sidonWindow A m t).card : ℝ) - c) ^ 2 =
            ((sidonWindow A m t).card : ℝ) ^ 2 - 2 * c * (sidonWindow A m t).card + c ^ 2 :=
          fun t => by ring
        simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by rw [h1']; linarith

/-- A window ending at `t ≤ m` contains every element below `t`. -/
lemma sidonWindow_of_le (A : Finset ℕ) (m t : ℕ) (ht : t ≤ m) :
    sidonWindow A m t = A.filter (· < t) := by
  ext a
  simp only [sidonWindow, mem_filter]
  constructor
  · rintro ⟨ha, h, -⟩
    exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, h, by omega⟩

/-- A window ending past `N` contains every element of `A ⊆ {0, …, N}` from `t - m` on. -/
lemma sidonWindow_of_gt (A : Finset ℕ) (N m t : ℕ) (hA : A ⊆ range (N + 1)) (ht : N < t) :
    sidonWindow A m t = A.filter (t - m ≤ ·) := by
  ext a
  simp only [sidonWindow, mem_filter]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, by omega⟩
  · rintro ⟨ha, h⟩
    have := mem_range.1 (hA ha)
    exact ⟨ha, by omega⟩

/-- If `y ≤ r`, then `((c - r)⁺)² ≤ (y - c)²`. -/
lemma max_sub_sq_le_of_le {y r c : ℝ} (h : y ≤ r) : max 0 (c - r) ^ 2 ≤ (y - c) ^ 2 := by
  rcases le_total 0 (c - r) with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; simpa using sq_nonneg (y - c)

/-- If `R ≤ y`, then `((R - c)⁺)² ≤ (y - c)²`. -/
lemma max_sub_sq_le_of_ge {y R c : ℝ} (h : R ≤ y) : max 0 (R - c) ^ 2 ≤ (y - c) ^ 2 := by
  rcases le_total 0 (R - c) with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; simpa using sq_nonneg (y - c)

/-- A sum over `B` of terms `≥ v` is at least `|B| v` (real-valued). -/
lemma card_mul_le_sum_of_le {B : Finset ℕ} {g : ℕ → ℝ} {v : ℝ} (h : ∀ t ∈ B, v ≤ g t) :
    (B.card : ℝ) * v ≤ ∑ t ∈ B, g t := by
  simpa [nsmul_eq_mul] using card_nsmul_le_sum B g v h

/-- **Four end blocks of windows.** With `r₁ = #{a < s}`, `R₁ = #{a < m - s}`,
`r₂ = #{a ≥ N + 1 - s}`, `R₂ = #{a ≥ N + s + 1 - m}`, the windows in the four end blocks of
length `s` give `s ((c - r₁)⁺² + (R₁ - c)⁺² + (c - r₂)⁺² + (R₂ - c)⁺²) ≤ km + m² - 2ckm + c²(N+m+1)`. -/
lemma sidon_window_blocks (A : Finset ℕ) (N m s : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hs : 2 * s < m) (hm : m ≤ N) (c : ℝ) :
    (s : ℝ) * (max 0 (c - (A.filter (· < s)).card) ^ 2 +
        max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2 +
        max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2 +
        max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2) ≤
      A.card * m + m * m - 2 * c * A.card * m + c ^ 2 * (N + m + 1) := by
  set g : ℕ → ℝ := fun t => (((sidonWindow A m t).card : ℝ) - c) ^ 2
  have b1 : (s : ℝ) * max 0 (c - (A.filter (· < s)).card) ^ 2 ≤ ∑ t ∈ Icc 1 s, g t := by
    have := card_mul_le_sum_of_le (B := Icc 1 s) (g := g) (v := max 0 (c - (A.filter (· < s)).card) ^ 2)
      fun t ht => by
        have ht := mem_Icc.1 ht
        refine max_sub_sq_le_of_le ?_
        rw [sidonWindow_of_le A m t (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : a < t) => by omega)
    simpa using this
  have b2 : (s : ℝ) * max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2 ≤
      ∑ t ∈ Ico (m - s) m, g t := by
    have := card_mul_le_sum_of_le (B := Ico (m - s) m) (g := g)
      (v := max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2) fun t ht => by
        have ht := mem_Ico.1 ht
        refine max_sub_sq_le_of_ge ?_
        rw [sidonWindow_of_le A m t (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : a < m - s) => by omega)
    rwa [Nat.card_Ico, show m - (m - s) = s by omega] at this
  have b3 : (s : ℝ) * max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2 ≤
      ∑ t ∈ Ioc N (N + s), g t := by
    have := card_mul_le_sum_of_le (B := Ioc N (N + s)) (g := g)
      (v := max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2) fun t ht => by
        have ht := mem_Ioc.1 ht
        refine max_sub_sq_le_of_ge ?_
        rw [sidonWindow_of_gt A N m t hA (by omega)]
        exact_mod_cast card_le_card
          (monotone_filter_right A fun a _ (h : N + s + 1 - m ≤ a) => by omega)
    rwa [Nat.card_Ioc, show N + s - N = s by omega] at this
  have b4 : (s : ℝ) * max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2 ≤
      ∑ t ∈ Ioc (N + m - s) (N + m), g t := by
    have := card_mul_le_sum_of_le (B := Ioc (N + m - s) (N + m)) (g := g)
      (v := max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2) fun t ht => by
        have ht := mem_Ioc.1 ht
        refine max_sub_sq_le_of_le ?_
        rw [sidonWindow_of_gt A N m t hA (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : t - m ≤ a) => by omega)
    rwa [Nat.card_Ioc, show N + m - (N + m - s) = s by omega] at this
  have d12 : Disjoint (Icc 1 s) (Ico (m - s) m) := by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
  have d3 : Disjoint (Icc 1 s ∪ Ico (m - s) m) (Ioc N (N + s)) := by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at h1 h2
    omega
  have d4 : Disjoint (Icc 1 s ∪ Ico (m - s) m ∪ Ioc N (N + s)) (Ioc (N + m - s) (N + m)) := by
    rw [disjoint_left]; intro t h1 h2
    simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at h1 h2
    omega
  have hT : Icc 1 s ∪ Ico (m - s) m ∪ Ioc N (N + s) ∪ Ioc (N + m - s) (N + m) ⊆
      range (N + m + 1) := by
    intro t ht; simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at ht; rw [mem_range]; omega
  have hsum := sum_sq_card_sidonWindow_sub_le A N m hS hA _ hT c
  rw [sum_union d4, sum_union d3, sum_union d12] at hsum
  simp only [g] at b1 b2 b3 b4
  rw [mul_add, mul_add, mul_add]
  linarith

-- ### Lindström's argument with slack

/-- A set of `D` distinct positive integers has sum `≥ D(D+1)/2 + Σ (d - D)⁺`. -/
lemma card_mul_succ_add_le_sum (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
    S.card * (S.card + 1) + 2 * ∑ d ∈ S, (d - S.card) ≤ 2 * ∑ d ∈ S, d := by
  classical
  set D := S.card with hD
  have hex : ∑ d ∈ S, (d - D) = ∑ d ∈ S.filter (D < ·), (d - D) := by
    rw [← sum_filter_add_sum_filter_not S (D < ·), sum_eq_zero (s := S.filter (¬ D < ·)) ?_,
      add_zero]
    intro d hd
    have := (mem_filter.1 hd).2
    omega
  have hbig : ∑ d ∈ S.filter (D < ·), d =
      ∑ d ∈ S.filter (D < ·), (d - D) + (S.filter (D < ·)).card * D := by
    rw [card_eq_sum_ones, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := (mem_filter.1 hd).2
    omega
  have hsmall := Imo1974P4.card_mul_succ_le_two_mul_sum (S.filter (¬ D < ·))
    fun x hx => hS x (mem_filter.1 hx).1
  have hcard := card_filter_add_card_filter_not (s := S) (D < ·)
  have hsplit := sum_filter_add_sum_filter_not S (D < ·) (fun d => d)
  rw [hex, ← hsplit, hbig]
  set L := (S.filter (D < ·)).card
  set L' := (S.filter (¬ D < ·)).card
  have hLL : L ≤ L * L := Nat.le_mul_self L
  have : D * (D + 1) ≤ L' * (L' + 1) + 2 * (L * D) := by
    have hDL : D = L + L' := hcard.symm
    rw [hDL]; nlinarith
  omega

/-- The index orderPairs `(i, j)` with `i < j < k` and `j ≤ i + ℓ`. -/
def orderPairs (k ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + ℓ

/-- Sums over the orderPairs, by the difference `d = j - i ∈ [1, ℓ]`. -/
lemma sum_orderPairs_eq {M : Type*} [AddCommMonoid M] (k ℓ : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ orderPairs k ℓ, g p = ∑ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), g (i, i + d) := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.2 - p.1) (t := Icc 1 ℓ)]
  · refine sum_congr rfl fun d hd => ?_
    have hd := mem_Icc.1 hd
    refine sum_nbij' (fun p => p.1) (fun i => (i, i + d)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · intro i hi
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hi ⊢
      omega
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp
      ext <;> simp; omega
    · intro i _; rfl
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp
      congr 1
      ext <;> simp; omega
  · intro p hp
    simp only [orderPairs, mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢
    omega

/-- `2 Σ_{d=1}^{ℓ} (k - d) + ℓ(ℓ+1) = 2ℓk` for `ℓ ≤ k`. -/
lemma two_mul_sum_Icc_sub (k ℓ : ℕ) (hℓ : ℓ ≤ k) :
    2 * ∑ d ∈ Icc 1 ℓ, (k - d) + ℓ * (ℓ + 1) = 2 * ℓ * k := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ih' := ih (by omega)
    rw [sum_Icc_succ_top (by omega), mul_add]
    have h3 : k - (ℓ + 1) + (ℓ + 1) = k := Nat.sub_add_cancel hℓ
    nlinarith

/-- Gauss: `2 Σ_{d=1}^{ℓ} d = ℓ(ℓ+1)`. -/
lemma two_mul_sum_Icc_id (ℓ : ℕ) : 2 * ∑ d ∈ Icc 1 ℓ, d = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- There are `ℓ k - ℓ(ℓ+1)/2` orderPairs of order at most `ℓ ≤ k`. -/
lemma card_orderPairs (k ℓ : ℕ) (hℓ : ℓ ≤ k) : 2 * (orderPairs k ℓ).card + ℓ * (ℓ + 1) = 2 * ℓ * k := by
  rw [card_eq_sum_ones, sum_orderPairs_eq]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  exact two_mul_sum_Icc_sub k ℓ hℓ

/-- Telescoping with step `d`: `Σ_{i<n} (f (i + d) - f i) = Σ_{j<d} (f (n + j) - f j)`. -/
lemma sum_range_sub_shift (f : ℕ → ℕ) (hf : Monotone f) (n d : ℕ) :
    ∑ i ∈ range n, (f (i + d) - f i) = ∑ j ∈ range d, (f (n + j) - f j) := by
  have h1 : ∀ i, f (i + d) - f i = ∑ j ∈ range d, (f (i + j + 1) - f (i + j)) := fun i => by
    have := sum_range_tsub (f := fun j => f (i + j)) (fun a b hab => hf (by omega)) d
    simpa [add_assoc] using this.symm
  have h2 : ∀ j, f (n + j) - f j = ∑ i ∈ range n, (f (i + j + 1) - f (i + j)) := fun j => by
    have := sum_range_tsub (f := fun i => f (i + j)) (fun a b hab => hf (by omega)) n
    simpa [add_right_comm _ 1 j, add_comm j n] using this.symm
  simp only [h1, h2]
  exact sum_comm

/-- Telescoping: for monotone `f`, the differences over the orderPairs of order `≤ ℓ` sum to at most
`ℓ(ℓ+1)/2 · (f (k-1) - f 0)`. -/
lemma sum_orderPairs_sub_le (f : ℕ → ℕ) (hf : Monotone f) (k ℓ : ℕ) :
    2 * ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1) ≤ ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
  rw [sum_orderPairs_eq]
  have hd : ∀ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), (f (i + d) - f i) ≤ d * (f (k - 1) - f 0) := by
    intro d _
    rw [sum_range_sub_shift f hf]
    by_cases hdk : d ≤ k
    · calc ∑ j ∈ range d, (f (k - d + j) - f j) ≤ ∑ j ∈ range d, (f (k - 1) - f 0) :=
            sum_le_sum fun j hj => by
              have := mem_range.1 hj
              exact tsub_le_tsub (hf (by omega)) (hf (Nat.zero_le _))
        _ = d * (f (k - 1) - f 0) := by simp
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
  calc 2 * ∑ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), (f (i + d) - f i)
      ≤ 2 * ∑ d ∈ Icc 1 ℓ, d * (f (k - 1) - f 0) := Nat.mul_le_mul_left _ (sum_le_sum hd)
    _ = ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
      rw [← sum_mul, ← mul_assoc, two_mul_sum_Icc_id]

/-- **Lindström's inequality with slack.** For a strictly increasing Sidon sequence
`f 0 < … < f (k-1)`: `D(D+1) + 2 Σ_pairs (f j - f i - ℓk)⁺ ≤ ℓ(ℓ+1)(f (k-1) - f 0)`, `D = |orderPairs|`. -/
lemma lindstrom_slack_seq (f : ℕ → ℕ) (hf : StrictMono f) (k ℓ : ℕ) (hℓ : ℓ ≤ k)
    (hSid : ∀ i j i' j', i < k → j < k → i' < k → j' < k → f i + f j = f i' + f j' →
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) :
    (orderPairs k ℓ).card * ((orderPairs k ℓ).card + 1) +
        2 * ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - ℓ * k) ≤ ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
  have hmem : ∀ p ∈ orderPairs k ℓ, p.1 < p.2 ∧ p.2 < k := fun p hp => by
    simp only [orderPairs, mem_filter, mem_product, mem_range] at hp; omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => f p.2 - f p.1) (orderPairs k ℓ) := by
    intro p hp q hq e
    obtain ⟨hp1, hp2⟩ := hmem p hp
    obtain ⟨hq1, hq2⟩ := hmem q hq
    have fp := hf hp1
    have fq := hf hq1
    simp only at e
    have hsum : f p.2 + f q.1 = f q.2 + f p.1 := by omega
    rcases hSid p.2 q.1 q.2 p.1 hp2 (by omega) hq2 (by omega) hsum with h | h
    · exact Prod.ext h.2.symm h.1
    · omega
  set S := (orderPairs k ℓ).image fun p : ℕ × ℕ => f p.2 - f p.1
  have hcard : S.card = (orderPairs k ℓ).card := card_image_of_injOn hinj
  have hpos : ∀ d ∈ S, 1 ≤ d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    have := hf (hmem p hp).1
    omega
  have key := card_mul_succ_add_le_sum S hpos
  rw [hcard, sum_image hinj, sum_image hinj] at key
  have hD : (orderPairs k ℓ).card ≤ ℓ * k := by
    have := card_orderPairs k ℓ hℓ; nlinarith
  have hle : ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - ℓ * k) ≤
      ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - (orderPairs k ℓ).card) :=
    sum_le_sum fun p _ => by omega
  have := sum_orderPairs_sub_le f hf.monotone k ℓ
  omega

/-- The orderPairs `(i, j)` of order `≤ ℓ` with `i < r ≤ R ≤ j` number at least `q²/2`,
`q = (min(r, ℓ + r - R, k - R))⁺`. -/
lemma card_long_orderPairs (k ℓ r R : ℕ) (hrR : r ≤ R) (hRk : R ≤ k) :
    (max 0 (min (min (r : ℝ) (ℓ + r - R)) (k - R))) ^ 2 ≤
      2 * ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card := by
  set q := min (min r (ℓ + r - R)) (k - R) with hq
  have hqr : q ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
  have hqℓ : 0 < q → q + R ≤ ℓ + r := by
    have : q ≤ ℓ + r - R := le_trans (min_le_left _ _) (min_le_right _ _)
    intro hq0
    omega
  have hqk : q + R ≤ k := by
    have : q ≤ k - R := min_le_right _ _
    omega
  have hval : max 0 (min (min (r : ℝ) (ℓ + r - R)) (k - R)) = q := by
    by_cases h : R ≤ ℓ + r
    · have e : ((ℓ + r - R : ℕ) : ℝ) = ℓ + r - R := by push_cast [h]; ring
      have e2 : ((k - R : ℕ) : ℝ) = k - R := by push_cast [hRk]; ring
      have h' : (R : ℝ) ≤ ℓ + r := by exact_mod_cast h
      have hRk' : (R : ℝ) ≤ k := by exact_mod_cast hRk
      rw [hq, Nat.cast_min, Nat.cast_min, e, e2, max_eq_right]
      exact le_min (le_min (by positivity) (by linarith)) (by linarith)
    · have : q = 0 := by omega
      rw [this, Nat.cast_zero, max_eq_left]
      have : (ℓ : ℝ) + r - R < 0 := by
        have : ((ℓ + r : ℕ) : ℝ) < R := by exact_mod_cast (not_le.1 h)
        push_cast at this; linarith
      exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) this.le)
  rw [hval]
  have htri : 2 * ((range q).sigma fun t => range (t + 1)).card = q * (q + 1) := by
    rw [card_sigma]
    simp only [card_range]
    induction q with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  have hinj : ((range q).sigma fun t => range (t + 1)).card ≤
      ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card := by
    refine card_le_card_of_injOn (fun x => (r - q + x.1, R + x.2)) ?_ ?_
    · rintro ⟨t, u⟩ hx
      simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at hx
      simp only [coe_filter, orderPairs, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq]
      have := hqℓ (by omega)
      omega
    · rintro ⟨t, u⟩ hx ⟨t', u'⟩ hy e
      simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at e
      have : t = t' := by omega
      subst this
      have : u = u' := by omega
      subst this
      rfl
  have : (q : ℝ) ^ 2 ≤ q * (q + 1) := by nlinarith
  calc (q : ℝ) ^ 2 ≤ q * (q + 1) := this
    _ = ((q * (q + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 * ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card : ℕ) : ℝ) := by
        exact_mod_cast (htri ▸ Nat.mul_le_mul_left 2 hinj)
    _ = _ := by push_cast; ring

/-- A finite set of naturals, listed in increasing order and continued past its end. -/
lemma exists_strictMono_enum (A : Finset ℕ) (N : ℕ) (hA : A ⊆ range (N + 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i < A.card, f i ∈ A) ∧ A = (range A.card).image f ∧
      f (A.card - 1) - f 0 ≤ N := by
  set k := A.card
  let e := A.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else N + 1 + i
  have hfA : ∀ i (h : i < k), f i ∈ A := fun i h => by
    simp only [f, h, ↓reduceDIte]; exact A.orderEmbOfFin_mem rfl _
  have hfN : ∀ i (h : i < k), f i ≤ N := fun i h => by
    have := mem_range.1 (hA (hfA i h)); omega
  have hf : StrictMono f := by
    intro i j hij
    by_cases hj : j < k
    · have hi : i < k := by omega
      simp only [f, hi, hj, ↓reduceDIte]
      exact e.strictMono (Fin.mk_lt_mk.2 hij)
    · simp only [f, hj, ↓reduceDIte]
      by_cases hi : i < k
      · simp only [hi, ↓reduceDIte]; have := hfN i hi; simp only [f, hi, ↓reduceDIte] at this; omega
      · simp only [hi, ↓reduceDIte]; omega
  refine ⟨f, hf, fun i h => hfA i h, ?_, ?_⟩
  · symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact hfA i (mem_range.1 hi)
    · rw [card_image_of_injective _ hf.injective, card_range]
  · by_cases hk : k = 0
    · rw [hk]; simp
    · have := hfN (k - 1) (by omega); omega

/-- For an increasing sequence, the indices `i < k` with `f i` in a down-set form a prefix. -/
lemma lt_card_filter_iff (f : ℕ → ℕ) (hf : StrictMono f) (k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≤ y → P y → P x) (i : ℕ) (hi : i < k) :
    P (f i) ↔ i < ((range k).filter fun j => P (f j)).card := by
  constructor
  · intro h
    have : range (i + 1) ⊆ (range k).filter fun j => P (f j) := by
      intro j hj
      have := mem_range.1 hj
      exact mem_filter.2 ⟨mem_range.2 (by omega), hP _ _ (hf.monotone (by omega)) h⟩
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro h
    by_contra hn
    have : ((range k).filter fun j => P (f j)) ⊆ range i := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      by_contra hji
      exact hn (hP _ _ (hf.monotone (by simp at hji; omega)) hj2)
    have := card_le_card this
    rw [card_range] at this
    omega

/-- For an increasing sequence, the indices `i < k` with `f i` in an up-set form a suffix. -/
lemma sub_card_filter_le_iff (f : ℕ → ℕ) (hf : StrictMono f) (k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≤ y → P x → P y) (i : ℕ) (hi : i < k) :
    P (f i) ↔ k - ((range k).filter fun j => P (f j)).card ≤ i := by
  constructor
  · intro h
    have : Ico i k ⊆ (range k).filter fun j => P (f j) := by
      intro j hj
      have := mem_Ico.1 hj
      exact mem_filter.2 ⟨mem_range.2 (by omega), hP _ _ (hf.monotone (by omega)) h⟩
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · intro h
    by_contra hn
    have : ((range k).filter fun j => P (f j)) ⊆ Ico (i + 1) k := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [mem_Ico]
      refine ⟨?_, mem_range.1 hj1⟩
      by_contra hji
      exact hn (hP _ _ (hf.monotone (by omega)) hj2)
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- Counting `A ∩ P` through an increasing enumeration `f` of `A`. -/
lemma card_filter_image (A : Finset ℕ) (f : ℕ → ℕ) (hf : StrictMono f)
    (hAf : A = (range A.card).image f) (P : ℕ → Prop) [DecidablePred P] :
    (A.filter P).card = ((range A.card).filter fun j => P (f j)).card := by
  conv_lhs => rw [hAf]
  rw [filter_image, card_image_of_injective _ hf.injective]

/-- **Lindström with long orderPairs** for a Sidon set `A ⊆ {0, …, N}`. -/
lemma sidon_lindstrom_slack (A : Finset ℕ) (N ℓ m s : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hℓ : ℓ ≤ A.card) (hgap : ℓ * A.card + 2 * s ≤ m) (hmN : 2 * m ≤ N)
    (r₁ R₁ r₂ R₂ : ℕ) (hr₁ : (A.filter (· < s)).card = r₁) (hR₁ : (A.filter (· < m - s)).card = R₁)
    (hr₂ : (A.filter (N + 1 - s ≤ ·)).card = r₂) (hR₂ : (A.filter (N + s + 1 - m ≤ ·)).card = R₂) :
    ((ℓ : ℝ) * A.card - ℓ * (ℓ + 1) / 2) * ((ℓ : ℝ) * A.card - ℓ * (ℓ + 1) / 2 + 1) +
        (max 0 (min (min (r₁ : ℝ) (ℓ + r₁ - R₁)) (A.card - R₁)) ^ 2 +
          max 0 (min (min (r₂ : ℝ) (ℓ + r₂ - R₂)) (A.card - R₂)) ^ 2) * (m - 2 * s - ℓ * A.card) ≤
      N * ℓ * (ℓ + 1) := by
  obtain ⟨f, hf, hfA, hAf, hspan⟩ := exists_strictMono_enum A N hA
  set K := A.card with hK
  have er₁ : ∀ i < K, f i < s ↔ i < r₁ := fun i hi => by
    rw [← hr₁, card_filter_image A f hf hAf]
    exact lt_card_filter_iff f hf K (· < s) (fun x y hxy hy => by omega) i hi
  have eR₁ : ∀ i < K, f i < m - s ↔ i < R₁ := fun i hi => by
    rw [← hR₁, card_filter_image A f hf hAf]
    exact lt_card_filter_iff f hf K (· < m - s) (fun x y hxy hy => by omega) i hi
  have er₂ : ∀ i < K, N + 1 - s ≤ f i ↔ K - r₂ ≤ i := fun i hi => by
    rw [← hr₂, card_filter_image A f hf hAf]
    exact sub_card_filter_le_iff f hf K (N + 1 - s ≤ ·) (fun x y hxy hx => by omega) i hi
  have eR₂ : ∀ i < K, N + s + 1 - m ≤ f i ↔ K - R₂ ≤ i := fun i hi => by
    rw [← hR₂, card_filter_image A f hf hAf]
    exact sub_card_filter_le_iff f hf K (N + s + 1 - m ≤ ·) (fun x y hxy hx => by omega) i hi
  have hr₁R₁ : r₁ ≤ R₁ := by
    rw [← hr₁, ← hR₁]; exact card_le_card (monotone_filter_right A fun a _ (h : a < s) => by omega)
  have hR₁K : R₁ ≤ K := by rw [← hR₁]; exact card_filter_le _ _
  have hr₂R₂ : r₂ ≤ R₂ := by
    rw [← hr₂, ← hR₂]
    exact card_le_card (monotone_filter_right A fun a _ (h : N + 1 - s ≤ a) => by omega)
  have hR₂K : R₂ ≤ K := by rw [← hR₂]; exact card_filter_le _ _
  have hSid : ∀ i j i' j', i < K → j < K → i' < K → j' < K → f i + f j = f i' + f j' →
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
    intro i j i' j' hi hj hi' hj' e
    rcases hS (f i) (hfA i hi) (f i') (hfA i' hi') (f j) (hfA j hj) (f j') (hfA j' hj') e with
      h | h
    · exact Or.inl ⟨hf.injective h.1, hf.injective h.2⟩
    · exact Or.inr ⟨hf.injective h.1, hf.injective h.2⟩
  have hseq := lindstrom_slack_seq f hf K ℓ hℓ hSid
  have hcardP := card_orderPairs K ℓ hℓ
  have cL := card_long_orderPairs K ℓ r₁ R₁ hr₁R₁ hR₁K
  have cR := card_long_orderPairs K ℓ (K - R₂) (K - r₂) (by omega) (by omega)
  have hq₂ : max 0 (min (min ((K - R₂ : ℕ) : ℝ) (ℓ + (K - R₂ : ℕ) - (K - r₂ : ℕ)))
      (K - (K - r₂ : ℕ))) = max 0 (min (min (r₂ : ℝ) (ℓ + r₂ - R₂)) (K - R₂)) := by
    have e1 : ((K - R₂ : ℕ) : ℝ) = K - R₂ := by push_cast [hR₂K]; ring
    have e2 : ((K - r₂ : ℕ) : ℝ) = K - r₂ := by push_cast [le_trans hr₂R₂ hR₂K]; ring
    rw [e1, e2, show (ℓ : ℝ) + (K - R₂) - (K - r₂) = ℓ + r₂ - R₂ by ring,
      show (K : ℝ) - (K - r₂) = r₂ by ring, min_comm (min _ _) (r₂ : ℝ),
      min_comm ((K : ℝ) - R₂), ← min_assoc]
  rw [hq₂] at cR
  set P := orderPairs K ℓ
  set G := m - 2 * s - ℓ * K
  have hweight : ∀ p ∈ P, ((if p.1 < r₁ ∧ R₁ ≤ p.2 then 1 else 0) +
      (if p.1 < K - R₂ ∧ K - r₂ ≤ p.2 then 1 else 0)) * G ≤ f p.2 - f p.1 - ℓ * K := by
    intro p hp
    simp only [P, orderPairs, mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h12, -⟩ := hp
    have hlt := hf h12
    have a1 := er₁ p.1 h1
    have a2 := eR₁ p.2 h2
    have a3 := er₂ p.2 h2
    have a4 := eR₂ p.1 h1
    split_ifs with c1 c2 c2 <;> omega
  have hLR : ((P.filter fun p => p.1 < r₁ ∧ R₁ ≤ p.2).card +
      (P.filter fun p => p.1 < K - R₂ ∧ K - r₂ ≤ p.2).card) * G ≤
      ∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) := by
    rw [card_filter, card_filter, ← sum_add_distrib, sum_mul]
    exact sum_le_sum hweight
  -- to the reals
  have hG : (G : ℝ) = m - 2 * s - ℓ * K := by
    simp only [G]
    rw [Nat.cast_sub (by omega : ℓ * K ≤ m - 2 * s), Nat.cast_sub (by omega : 2 * s ≤ m)]
    push_cast; ring
  have hD : ((P.card : ℕ) : ℝ) = ℓ * K - ℓ * (ℓ + 1) / 2 := by
    have : ((2 * P.card + ℓ * (ℓ + 1) : ℕ) : ℝ) = ((2 * ℓ * K : ℕ) : ℝ) := by rw [hcardP]
    push_cast at this
    linarith
  have hseq' : ((P.card : ℕ) : ℝ) * (P.card + 1) + 2 * ((∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) : ℕ) : ℝ)
      ≤ ℓ * (ℓ + 1) * N := by
    have : ℓ * (ℓ + 1) * (f (K - 1) - f 0) ≤ ℓ * (ℓ + 1) * N := Nat.mul_le_mul_left _ hspan
    exact_mod_cast hseq.trans this
  have hLR' : (((P.filter fun p => p.1 < r₁ ∧ R₁ ≤ p.2).card : ℕ) +
      ((P.filter fun p => p.1 < K - R₂ ∧ K - r₂ ≤ p.2).card : ℕ) : ℝ) * (G : ℝ) ≤
      ((∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) : ℕ) : ℝ) := by
    exact_mod_cast hLR
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  rw [hD] at hseq'
  rw [hG] at hLR' hG0
  have hq := mul_le_mul_of_nonneg_right (add_le_add cL cR) hG0
  linarith

-- ### The real-number step and the theorem

/-- Real step 1: the window inequality with `k > x² + 0.99703 x` leaves little room for the end
blocks: `U ≤ 0.15 x²`. -/
lemma bfr_real_window (x k m s U : ℝ) (hx : 10 ^ 10 ≤ x) (hm : x ^ 3 ≤ m) (hm' : m ≤ x ^ 3 + 1)
    (hs : x ^ 3 / 25 - 1 ≤ s) (hk : x ^ 2 + 99703 / 100000 * x < k)
    (hW : s * U ≤ k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1)) :
    U ≤ 3 / 20 * x ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hT : (1 - 2 * x) * k + m + x ^ 2 ≤ -x ^ 3 + 297 / 50000 * x ^ 2 + x + 1 := by nlinarith
  have hB : -x ^ 3 + 297 / 50000 * x ^ 2 + x + 1 ≤ 0 := by nlinarith
  have hm0 : 0 ≤ m := by nlinarith
  have hR : k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1) ≤
      297 / 50000 * x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 := by
    have e : k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1) =
        m * ((1 - 2 * x) * k + m + x ^ 2) + x ^ 6 + x ^ 2 := by ring
    have h1 : m * ((1 - 2 * x) * k + m + x ^ 2) ≤ m * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) :=
      mul_le_mul_of_nonneg_left hT hm0
    have h2 : m * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) ≤ x ^ 3 * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) :=
      mul_le_mul_of_nonpos_right hm hB
    nlinarith
  by_contra hU
  push Not at hU
  have hs0 : 0 ≤ x ^ 3 / 25 - 1 := by nlinarith
  have h3 : (x ^ 3 / 25 - 1) * (3 / 20 * x ^ 2) ≤ s * U :=
    mul_le_mul hs hU.le (by positivity) (by linarith)
  have hx4 : 10 ^ 10 * x ^ 4 ≤ x ^ 5 := by
    have : 0 ≤ x ^ 4 := by positivity
    nlinarith
  have hx3 : x ^ 3 ≤ x ^ 4 := by nlinarith [pow_le_pow_right₀ hx1 (show 3 ≤ 4 by norm_num)]
  have hx2 : x ^ 2 ≤ x ^ 3 := by nlinarith [pow_le_pow_right₀ hx1 (show 2 ≤ 3 by norm_num)]
  nlinarith

/-- `q ≥ ℓ - (x - r)⁺ - (R - x)⁺` for the long-pair parameter `q = (min(r, ℓ + r - R, k - R))⁺`. -/
lemma bfr_q_ge (x k l r R : ℝ) (hl : l ≤ x) (hk : x + l ≤ k) :
    l - max 0 (x - r) - max 0 (R - x) ≤ max 0 (min (min r (l + r - R)) (k - R)) := by
  have h1 := le_max_right 0 (x - r)
  have h2 := le_max_right 0 (R - x)
  have h3 := le_max_left 0 (x - r)
  have h4 := le_max_left 0 (R - x)
  refine le_max_of_le_right (le_min (le_min ?_ ?_) ?_) <;> linarith

/-- Core of real step 2: `Q₁ ≥ ℓ - a - b`, `Q₂ ≥ ℓ - c - d`, `a² + b² + c² + d² ≤ 0.105 x²` give
`Q₁² + Q₂² ≥ 0.42 x²`. -/
lemma bfr_real_long_pairs_core (x l a b c d Q₁ Q₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hl : 17 * x / 20 - 1 ≤ l) (q1 : l - a - b ≤ Q₁) (q2 : l - c - d ≤ Q₂)
    (hU : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 3 / 20 * x ^ 2) :
    21 / 50 * x ^ 2 ≤ Q₁ ^ 2 + Q₂ ^ 2 := by
  have hsum : (a + b + c + d) ^ 2 ≤ 4 * (3 / 20 * x ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have hx0 : 0 ≤ x := by linarith
  have he : a + b + c + d ≤ 31 / 40 * x := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ 31 / 40 * x := by linarith
    have := mul_lt_mul'' h h h0 h0
    nlinarith
  have hq : 23 / 25 * x ≤ Q₁ + Q₂ := by linarith
  have h2 : (23 / 25 * x) ^ 2 ≤ (Q₁ + Q₂) ^ 2 := by
    have : 0 ≤ 23 / 25 * x := by linarith
    exact pow_le_pow_left₀ this hq 2
  nlinarith [sq_nonneg (Q₁ - Q₂)]

/-- Real step 2: with `U ≤ 0.15 x²`, the long orderPairs give `q₁² + q₂² ≥ 0.42 x²`. -/
lemma bfr_real_long_pairs (x k l r₁ R₁ r₂ R₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hl : 17 * x / 20 - 1 ≤ l) (hl' : l ≤ 17 * x / 20) (hk : x ^ 2 ≤ k)
    (hU : max 0 (x - r₁) ^ 2 + max 0 (R₁ - x) ^ 2 + max 0 (x - r₂) ^ 2 + max 0 (R₂ - x) ^ 2 ≤
      3 / 20 * x ^ 2) :
    21 / 50 * x ^ 2 ≤ max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
      max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2 := by
  have hxl : l ≤ x := by linarith
  have hxk : x + l ≤ k := by nlinarith
  exact bfr_real_long_pairs_core x l _ _ _ _ _ _ hx hl (bfr_q_ge x k l r₁ R₁ hxl hxk) (bfr_q_ge x k l r₂ R₂ hxl hxk) hU

/-- Real step 3: the long orderPairs are long, `m - 2s - ℓk ≥ 0.069 x³`. -/
lemma bfr_real_gap (x k m s l : ℝ) (hx : 10 ^ 10 ≤ x) (hm : x ^ 3 ≤ m) (hs' : s ≤ x ^ 3 / 25)
    (hl' : l ≤ 17 * x / 20) (hk0 : 0 ≤ k) (hk : k ≤ x ^ 2 + 5 * x) :
    69 / 1000 * x ^ 3 ≤ m - 2 * s - l * k := by
  have hlk : l * k ≤ 17 * x / 20 * (x ^ 2 + 5 * x) := mul_le_mul hl' hk hk0 (by positivity)
  have hx1 : 1 ≤ x := by linarith
  have hx2 : x ^ 2 ≤ x ^ 3 / 2000 := by nlinarith
  have hx3 : x ≤ x ^ 2 := by nlinarith
  nlinarith

/-- Real step 4: Lindström's count at `k > x² + 0.99703 x` leaves `x⁴ ℓ(ℓ+1) - D(D+1) ≤ 0.024 x⁵`. -/
lemma bfr_real_lindstrom (x k l : ℝ) (hx : 10 ^ 10 ≤ x) (hl : 17 * x / 20 - 1 ≤ l)
    (hl' : l ≤ 17 * x / 20) (hk : x ^ 2 + 99703 / 100000 * x < k) :
    x ^ 4 * l * (l + 1) - (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) ≤
      24 / 1000 * x ^ 5 := by
  set y := 99703 / 100000 * x - (l + 1) / 2 with hy
  have hl0 : 0 ≤ l := by linarith
  have hy0 : 572 / 1000 * x - 1 / 2 ≤ y := by rw [hy]; linarith
  have hD0 : l * (x ^ 2 + y) ≤ l * k - l * (l + 1) / 2 := by
    have : l * (x ^ 2 + 99703 / 100000 * x) ≤ l * k := mul_le_mul_of_nonneg_left hk.le hl0
    rw [hy]; nlinarith
  have hD0' : 0 ≤ l * (x ^ 2 + y) := by
    have : 0 ≤ y := by nlinarith
    positivity
  have hDD : (l * (x ^ 2 + y)) ^ 2 ≤
      (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) := by nlinarith
  have hly : 9724 / 10000 * x ^ 2 - 2 * x ≤ 2 * l * y := by nlinarith
  have hmain : x ^ 4 * l * (l + 1) - (l * (x ^ 2 + y)) ^ 2 ≤ l * x ^ 2 * (x ^ 2 - 2 * l * y) := by
    have : 0 ≤ l * (l * y ^ 2) := by positivity
    rw [hy] at this ⊢; nlinarith
  have hx1 : 1 ≤ x := by linarith
  have h5 : l * x ^ 2 * (x ^ 2 - 2 * l * y) ≤ 17 * x / 20 * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) := by
    have hb : x ^ 2 - 2 * l * y ≤ 276 / 10000 * x ^ 2 + 2 * x := by linarith
    have hb0 : 0 ≤ 276 / 10000 * x ^ 2 + 2 * x := by positivity
    calc l * x ^ 2 * (x ^ 2 - 2 * l * y) ≤ l * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 17 * x / 20 * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (by positivity)) hb0
  have hx4 : 10 ^ 10 * x ^ 4 ≤ x ^ 5 := by
    have : 0 ≤ x ^ 4 := by positivity
    nlinarith
  nlinarith

/-- **The real-number step of Balogh–Füredi–Roy.** `x = N^{1/4}`, `m ≈ x³`, `s ≈ x³/25`,
`ℓ ≈ 17x/20`, `c = x`; the window inequality (`hW`) and Lindström with long orderPairs (`hP`) force
`k ≤ x² + 0.99703 x` (O'Bryant's constant; the constants have slack down to about 0.9965). -/
lemma bfr_real (x k m s l r₁ R₁ r₂ R₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hm : x ^ 3 ≤ m) (hm' : m ≤ x ^ 3 + 1) (hs : x ^ 3 / 25 - 1 ≤ s) (hs' : s ≤ x ^ 3 / 25)
    (hl : 17 * x / 20 - 1 ≤ l) (hl' : l ≤ 17 * x / 20) (hk0 : 0 ≤ k) (hk : k ≤ x ^ 2 + 5 * x)
    (hW : s * (max 0 (x - r₁) ^ 2 + max 0 (R₁ - x) ^ 2 + max 0 (x - r₂) ^ 2 + max 0 (R₂ - x) ^ 2) ≤
      k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1))
    (hP : (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) +
        (max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
          max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2) * (m - 2 * s - l * k) ≤
      x ^ 4 * l * (l + 1)) :
    k ≤ x ^ 2 + 0.99703 * x := by
  by_contra hcon
  have hk' : x ^ 2 + 99703 / 100000 * x < k := by norm_num at hcon ⊢; linarith
  have hU := bfr_real_window x k m s _ hx hm hm' hs hk' hW
  have hQ := bfr_real_long_pairs x k l r₁ R₁ r₂ R₂ hx hl hl' (by nlinarith) hU
  have hG := bfr_real_gap x k m s l hx hm hs' hl' hk0 hk
  have hL := bfr_real_lindstrom x k l hx hl hl' hk'
  have hx5 : 0 < x ^ 5 := by positivity
  have : 21 / 50 * x ^ 2 * (69 / 1000 * x ^ 3) ≤
      (max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
        max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2) * (m - 2 * s - l * k) :=
    mul_le_mul hQ hG (by positivity) (by positivity)
  have e : 21 / 50 * x ^ 2 * (69 / 1000 * x ^ 3) = 1449 / 50000 * x ^ 5 := by ring
  linarith

/-- **O'Bryant's bound for Sidon sets** (2022), by the method of Balogh–Füredi–Roy. A Sidon set
(B₂ set) `A ⊆ {0, …, N}` with `N ≥ 10⁴⁰` has at most `√N + 0.99703 N^{1/4}` elements. -/
theorem sidon_card_le_obryant (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hN : 10 ^ 40 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (0.99703 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  set k := A.card
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hxdef
  have hx4 : x ^ 4 = N := by
    have := Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg N) (by norm_num)
    simpa using this
  have hx0 : 0 ≤ x := by positivity
  have hsqrt : (N : ℝ).sqrt = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hx : 10 ^ 10 ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hx0 ?_
    rw [hx4]
    have : ((10 ^ 40 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    norm_num at this ⊢
    linarith
  rw [hsqrt]
  by_cases hsmall : (k : ℝ) ≤ x ^ 2 + 0.99703 * x
  · exact hsmall
  push Not at hsmall
  have hk5 : (k : ℝ) ≤ x ^ 2 + 5 * x := by
    have := sidon_card_le_sqrt_add A N hS hA (by omega)
    rwa [hsqrt] at this
  have hx3 : 0 ≤ x ^ 3 := by positivity
  set m := ⌈x ^ 3⌉₊ with hmdef
  set s := ⌊x ^ 3 / 25⌋₊ with hsdef
  set ℓ := ⌊17 * x / 20⌋₊ with hℓdef
  have hm : x ^ 3 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) < x ^ 3 + 1 := Nat.ceil_lt_add_one hx3
  have hs : x ^ 3 / 25 - 1 ≤ s := by
    have := Nat.lt_floor_add_one (x ^ 3 / 25); linarith
  have hs' : (s : ℝ) ≤ x ^ 3 / 25 := Nat.floor_le (by positivity)
  have hl : 17 * x / 20 - 1 ≤ ℓ := by
    have := Nat.lt_floor_add_one (17 * x / 20); linarith
  have hl' : (ℓ : ℝ) ≤ 17 * x / 20 := Nat.floor_le (by positivity)
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hxxx : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx34 : 2 * x ^ 3 + 2 ≤ x ^ 4 := by nlinarith
  have hG := bfr_real_gap x k m s ℓ hx hm hs' hl' (by positivity) hk5
  have hgap : ℓ * k + 2 * s ≤ m := by
    have : (ℓ : ℝ) * k + 2 * s ≤ m := by nlinarith
    exact_mod_cast this
  have hℓk : ℓ ≤ k := by
    have : (ℓ : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hmN : 2 * m ≤ N := by
    have : (2 * m : ℝ) ≤ N := by rw [← hx4]; linarith
    exact_mod_cast this
  have hs2 : 2 * s < m := by
    have : (2 * s : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hW := sidon_window_blocks A N m s hS hA hs2 (by omega) x
  have hP := sidon_lindstrom_slack A N ℓ m s hS hA hℓk hgap hmN _ _ _ _ rfl rfl rfl rfl
  rw [← hx4] at hW hP
  exact bfr_real x k m s ℓ _ _ _ _ hx hm hm'.le hs hs' hl hl' (by positivity) hk5 hW hP

/-- **Balogh–Füredi–Roy bound for Sidon sets** (2023). A Sidon set (B₂ set) `A ⊆ {0, …, N}` with
`N ≥ 10⁴⁰` has at most `√N + 0.998 N^{1/4}` elements (a corollary of `sidon_card_le_obryant`). -/
theorem sidon_card_le_bfr (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hN : 10 ^ 40 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (0.998 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine (sidon_card_le_obryant A N hS hA hN).trans ?_
  gcongr
  norm_num

end BFR

/-! ### Lower bounds: the Bose–Chowla construction, `h(N) ≥ (1 - o(1)) √N`

From Erdős 30 `variants.singer` (dogfood/Erdos30Singer.lean) and `variants.isEquivalent_sqrt`
(dogfood/Erdos30IsEquivalentSqrt.lean). -/

section BoseChowla

open Finset Filter Asymptotics

/-- **Products of linear factors over a subfield.** If `θ` lies outside the image of the subfield
`F` and `(θ + x)(θ + y) = (θ + u)(θ + v)` with `x, y, u, v ∈ F`, then `{x, y} = {u, v}`. This is
the step behind the Bose–Chowla and Singer Sidon sets (`θ` a generator of a field extension). -/
lemma bose_pair_eq {F K : Type*} [Field F] [Field K] [Algebra F K] {θ : K}
    (hθ : ∀ c : F, θ ≠ algebraMap F K c) {x y u v : F}
    (h : (θ + algebraMap F K x) * (θ + algebraMap F K y) =
      (θ + algebraMap F K u) * (θ + algebraMap F K v)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hlin : (algebraMap F K (x + y - u - v)) * θ = algebraMap F K (u * v - x * y) := by
    simp only [map_sub, map_add, map_mul]; linear_combination h
  have hs : x + y - u - v = 0 := by
    by_contra hs
    apply hθ ((u * v - x * y) / (x + y - u - v))
    rw [map_div₀, ← hlin, mul_div_cancel_left₀]
    exact (map_ne_zero _).2 hs
  have hp : u * v - x * y = 0 := by
    rw [hs, map_zero, zero_mul, eq_comm, map_eq_zero] at hlin; exact hlin
  have hq : (x - u) * (x - v) = 0 := by linear_combination x * hs + hp
  rcases mul_eq_zero.1 hq with h1 | h1
  · exact Or.inl ⟨by linear_combination h1, by linear_combination hs - h1⟩
  · exact Or.inr ⟨by linear_combination h1, by linear_combination hs - h1⟩

/-- **Bose–Chowla set modulo `p² - 1`.** For every prime `p` there are `p` residues below `p² - 1`
whose pairwise sums are distinct modulo `p² - 1`. -/
lemma exists_modSidon_card_prime (p : ℕ) [Fact p.Prime] :
    ∃ S : Finset ℕ, S ⊆ range (p ^ 2 - 1) ∧ S.card = p ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (a + b) % (p ^ 2 - 1) = (c + d) % (p ^ 2 - 1) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by norm_num)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hK]
  have hθ : ∀ c : ZMod p, (g : K) ≠ algebraMap (ZMod p) K c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : g ^ (p - 1) = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, hc, ← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one,
        Units.val_one]
    have h2 := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    have : p < p ^ 2 := by nlinarith
    omega
  have hex : ∀ x : ZMod p, ∃ n < p ^ 2 - 1, (g : K) ^ n = g + algebraMap (ZMod p) K x := by
    intro x
    have hne : (g : K) + algebraMap (ZMod p) K x ≠ 0 := by
      intro h0
      exact hθ (-x) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0)
    have hmem := (isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.1
      (hg (Units.mk0 _ hne))
    obtain ⟨n, hn, hgn⟩ := Finset.mem_image.1 hmem
    refine ⟨n, hord ▸ Finset.mem_range.1 hn, ?_⟩
    have := congrArg Units.val hgn
    simpa using this
  choose f hf hfx using hex
  have hfinj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    have := (hfx x).symm.trans (hxy ▸ hfx y)
    exact (algebraMap (ZMod p) K).injective (add_left_cancel this)
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    exact mem_range.2 (hf x)
  · rw [card_image_of_injective _ hfinj, card_univ, ZMod.card]
  · intro a ha b hb c hc d hd he
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := mem_image.1 hb
    obtain ⟨u, -, rfl⟩ := mem_image.1 hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hd
    have hg' : g ^ (f x + f y) = g ^ (f u + f v) := by
      rw [pow_inj_mod, hord]; exact he
    have hprod : ((g : K) + algebraMap (ZMod p) K x) * (g + algebraMap (ZMod p) K y) =
        (g + algebraMap (ZMod p) K u) * (g + algebraMap (ZMod p) K v) := by
      rw [← hfx, ← hfx, ← hfx, ← hfx, ← pow_add, ← pow_add]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hg'
    rcases bose_pair_eq hθ hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- **Bose–Chowla Sidon set.** For every prime `p` there is a Sidon set of `p` naturals below
`p² - 1`. Use it for lower bounds on the largest Sidon subset of an interval, `h(N) ≥ (1 - o(1))√N`
(with primes in short intervals), as in Singer's construction. -/
lemma exists_sidon_card_prime (p : ℕ) [hp : Fact p.Prime] :
    ∃ A : Finset ℕ, A ⊆ range (p ^ 2 - 1) ∧ A.card = p ∧ IsSidon (A : Set ℕ) := by
  obtain ⟨S, hS, hcard, hmod⟩ := exists_modSidon_card_prime p
  refine ⟨S, hS, hcard, ?_⟩
  intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ e
  exact hmod i₁ h₁ i₂ h₃ j₁ h₂ j₂ h₄ (congrArg (· % (p ^ 2 - 1)) e)

/-- **A largest Sidon subset exists**: some Sidon `B ⊆ s` has `|B| = s.maxSidonSubsetCard`. Use it to
turn a bound on `maxSidonSubsetCard` into a Sidon set (Erdős 44 `empty_start`). -/
lemma exists_isSidon_card_eq_maxSidonSubsetCard {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset α) :
    ∃ B ⊆ s, IsSidon (B : Set α) ∧ B.card = s.maxSidonSubsetCard := by
  have hne : (s.powerset.filter fun B : Finset α => IsSidon (B : Set α)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  exact ⟨B, hB.1, hB.2, hBeq.symm⟩

/-- **Lower bound for the largest Sidon subset from a Sidon set.** If `A ⊆ {0, …, M - 1}` is Sidon
and `M ≤ N`, then the largest Sidon subset of `{1, …, N}` (`h(N)`) has at least `|A|` elements
(shift `A` by one). Use it to turn a construction into a lower bound on `h(N)`. -/
lemma card_le_maxSidonSubsetCard_Icc (A : Finset ℕ) (M N : ℕ) (hA : A ⊆ range M) (hS : IsSidon (A : Set ℕ))
    (hMN : M ≤ N) : A.card ≤ (Finset.Icc 1 N).maxSidonSubsetCard := by
  classical
  have hB : A.image (· + 1) ⊆ Icc 1 N := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    have := mem_range.1 (hA ha)
    simp only [mem_Icc]; omega
  have hBS : IsSidon ((A.image (· + 1) : Finset ℕ) : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ he
    simp only [coe_image, Set.mem_image, mem_coe] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a₁, ha₁, rfl⟩ := hi₁
    obtain ⟨b₁, hb₁, rfl⟩ := hj₁
    obtain ⟨a₂, ha₂, rfl⟩ := hi₂
    obtain ⟨b₂, hb₂, rfl⟩ := hj₂
    have := hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega)
    omega
  have hcard : (A.image (· + 1)).card = A.card := card_image_of_injective _ (add_left_injective 1)
  rw [← hcard]
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 hB, hBS⟩)

/-- **Upper bound for the largest Sidon subset of `{1, …, N}`** (Lindström): `h(N) ≤ √N + N^{1/4} + 1`
for every `N`. -/
lemma maxSidonSubsetCard_Icc_le (N : ℕ) :
    ((Finset.Icc 1 N).maxSidonSubsetCard : ℝ) ≤ √(N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  obtain ⟨B, hB, hS, hcard⟩ := exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 N)
  rw [← hcard]
  exact sidon_card_le_sqrt_add_rpow_add_one B N hS hB

/-- **`h(N) ≥ (1 - ε)√N` for large `N`** (Singer; here by the Bose–Chowla construction and primes in
short intervals): for every `ε > 0`, eventually `(1 - ε)√N ≤ h(N)`, where `h(N)` is the largest
Sidon subset of `{1, …, N}`. -/
lemma eventually_le_maxSidonSubsetCard_Icc {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) * √(N : ℝ) ≤ (Finset.Icc 1 N).maxSidonSubsetCard := by
  have hx : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hx.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hε)] with N ⟨p, hp, h1, h2⟩
  haveI := Fact.mk hp
  obtain ⟨A, hA, hcard, hS⟩ := exists_sidon_card_prime p
  have hpN : p ^ 2 - 1 ≤ N := by
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have : ((p : ℝ)) ^ 2 ≤ (N : ℝ) + 1 := by
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt ((N : ℝ) + 1)) ^ 2 := by gcongr
        _ = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have : p ^ 2 ≤ N + 1 := by exact_mod_cast this
    omega
  have hle := card_le_maxSidonSubsetCard_Icc A _ N hA hS hpN
  rw [hcard] at hle
  calc (1 - ε) * (N : ℝ).sqrt ≤ p := by
        rcases le_or_gt ε 1 with h | h
        · calc (1 - ε) * (N : ℝ).sqrt ≤ (1 - ε) * Real.sqrt ((N : ℝ) + 1) := by
                gcongr; linarith
            _ ≤ p := h1.le
        · have : (1 - ε) * (N : ℝ).sqrt ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
          linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    _ ≤ _ := by exact_mod_cast hle

/-- **`h(N) ~ √N`** (Erdős–Turán, Singer): the largest Sidon subset of `{1, …, N}` has
`(1 + o(1))√N` elements. -/
lemma maxSidonSubsetCard_Icc_isEquivalent_sqrt :
    (fun N : ℕ => ((Finset.Icc 1 N).maxSidonSubsetCard : ℝ)) ~[atTop] fun N => √(N : ℝ) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsq : ∀ N : ℕ, ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 = √(N : ℝ) := by
    intro N
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < (1 - a) / 2 := by linarith
    filter_upwards [eventually_le_maxSidonSubsetCard_Icc hε, eventually_ge_atTop 1] with N hN h1
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h1)
    simp only [Pi.div_apply]
    rw [lt_div_iff₀ hs]
    nlinarith
  · intro a ha
    filter_upwards [hy.eventually_ge_atTop (2 / (a - 1) + 1)] with N hN
    have hδ : 0 < a - 1 := by linarith
    set y := (N : ℝ) ^ (4⁻¹ : ℝ)
    have hy1 : 1 ≤ y := le_trans (by have := div_pos two_pos hδ; linarith) hN
    have hs : 0 < √(N : ℝ) := by rw [← hsq]; positivity
    simp only [Pi.div_apply]
    rw [div_lt_iff₀ hs, ← hsq]
    have hup : ((Finset.Icc 1 N).maxSidonSubsetCard : ℝ) ≤ y ^ 2 + y + 1 := by
      have := maxSidonSubsetCard_Icc_le N
      rw [← hsq] at this
      exact this
    have h2 : 2 ≤ (a - 1) * (y - 1) := by
      have := (div_le_iff₀' hδ).1 (by linarith : 2 / (a - 1) ≤ y - 1); linarith
    show _ < a * y ^ 2
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ y)]

end BoseChowla

section SparseInfinitely

/-! From Erdős 41 `variants.pairwise` (dogfood/Erdos41Pairwise.lean), and Erdős 43 `parts.ii`
(dogfood/Erdos43PartsII.lean). -/

open Finset Filter Classical

/-- A subset of a Sidon set is Sidon (finset of naturals inside a set). -/
lemma isSidon_filter_mem (A : Set ℕ) (hS : IsSidon A) (s : Finset ℕ) :
    IsSidon ((s.filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
  have mem : ∀ x ∈ ((s.filter (· ∈ A) : Finset ℕ) : Set ℕ), x ∈ A := by
    intro x hx; simp only [coe_filter, Set.mem_setOf_eq] at hx; exact hx.2
  intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ he
  exact hS i₁ (mem _ h₁) j₁ (mem _ h₂) i₂ (mem _ h₃) j₂ (mem _ h₄) he

/-- **Elements far from the right end fill whole windows.** Every `a ∈ B` with `x < a` and
`a + m ≤ y` lies in the `m` windows `t ∈ (a, a + m] ⊆ (x, y]`, so
`m · #{a ∈ B : x < a, a + m ≤ y} ≤ Σ_{t ∈ (x, y]} |W t|`. -/
lemma mul_card_filter_le_sum_card_sidonWindow (B : Finset ℕ) (m x y : ℕ) :
    m * (B.filter fun a => x < a ∧ a + m ≤ y).card ≤
      ∑ t ∈ Ioc x y, (sidonWindow B m t).card := by
  simp only [sidonWindow, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · rw [mul_one, ← card_filter]
    calc m = (Ioc a (a + m)).card := by simp
      _ ≤ _ := card_le_card fun t ht => by
        simp only [mem_Ioc, mem_filter] at ht ⊢; omega
  · simp

/-- `|A ∩ [1, N]| ≤ 3 √N` for a Sidon set (Lindström's bound, memo). -/
lemma card_filter_Icc_le_three_sqrt (A : Set ℕ) (hS : IsSidon A) (N : ℕ) :
    (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ 3 * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := sidon_card_le_sqrt_add_rpow_add_one _ N (isSidon_filter_mem A hS _) (filter_subset _ _)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (N : ℝ) ^ (4 : ℝ)⁻¹ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  linarith

/-- The sums over the consecutive blocks `(m K^j, m K^{j+1}]`, `j < J`, add up to the sum over
`(m, m K^J]`. -/
lemma sum_Ioc_geom_blocks (f : ℕ → ℕ) (m K : ℕ) (hK : 1 ≤ K) (J : ℕ) :
    ∑ j ∈ range J, ∑ t ∈ Ioc (m * K ^ j) (m * K ^ (j + 1)), f t =
      ∑ t ∈ Ioc m (m * K ^ J), f t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, sum_Ioc_consecutive]
    · exact Nat.le_mul_of_pos_right m (Nat.one_le_pow _ _ hK)
    · exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right hK (Nat.le_succ J))

/-- **A dense infinite Sidon set is impossible.** No Sidon set `A ⊆ ℕ` satisfies
`|A ∩ [1, n]| ≥ c √n` for all large `n` (`c > 0`). -/
theorem sidon_not_eventually_ge_mul_sqrt (A : Set ℕ) (hS : IsSidon A) {c : ℝ} (hc : 0 < c) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, c * Real.sqrt n ≤ ((Finset.Icc 1 n).filter (· ∈ A)).card) : False := by
  obtain ⟨K, hK2, hKc⟩ : ∃ K : ℕ, 2 ≤ K ∧ 32 ≤ c ^ 2 * K := by
    refine ⟨⌈32 / c ^ 2⌉₊ + 2, by omega, ?_⟩
    have h1 := Nat.le_ceil (32 / c ^ 2)
    have hc2 : 0 < c ^ 2 := by positivity
    have : c ^ 2 * (32 / c ^ 2) = 32 := by field_simp
    push_cast
    nlinarith
  set J := 4 * K + 1 with hJ
  set m := max n₀ (K ^ J) + 1 with hm
  set N := m * K ^ J with hN
  set B := (Finset.Icc 1 N).filter (· ∈ A) with hB
  have hm1 : 1 ≤ m := by omega
  have hKJ : K ^ J ≤ m := by omega
  have hBS : IsSidon (B : Set ℕ) := isSidon_filter_mem A hS _
  have hBr : B ⊆ range (N + 1) := fun a ha => by
    simp only [hB, mem_filter, mem_Icc] at ha; simp only [mem_range]; omega
  -- the window sum of squares is at most 4 m²
  have hBc : B.card ≤ 3 * m := by
    have h3 := card_filter_Icc_le_three_sqrt A hS N
    have hsq : Real.sqrt N ≤ m := by
      rw [Real.sqrt_le_left (by positivity)]
      have : N ≤ m * m := Nat.mul_le_mul_left m hKJ
      exact_mod_cast (by nlinarith : N ≤ m ^ 2)
    have : (B.card : ℝ) ≤ 3 * m := by linarith
    exact_mod_cast this
  have hup := sum_sq_card_sidonWindow B N m hBS hBr
  have hup' : ∑ t ∈ Ioc m N, (sidonWindow B m t).card ^ 2 ≤ 4 * (m * m) := by
    calc _ ≤ ∑ t ∈ range (N + m + 1), (sidonWindow B m t).card ^ 2 :=
          sum_le_sum_of_subset fun t ht => by simp only [mem_Ioc, mem_range] at ht ⊢; omega
      _ ≤ _ := hup
      _ ≤ 4 * (m * m) := by
        have : m * m - m ≤ m * m := Nat.sub_le _ _
        nlinarith
  -- each block contributes at least m² / K
  have hblock : ∀ j ∈ range J, m * m ≤
      K * ∑ t ∈ Ioc (m * K ^ j) (m * K ^ (j + 1)), (sidonWindow B m t).card ^ 2 := by
    intro j hj
    simp only [mem_range] at hj
    set x := m * K ^ j with hx
    have hxm : m ≤ x := Nat.le_mul_of_pos_right m (Nat.one_le_pow _ _ (by omega))
    have hKx : m * K ^ (j + 1) = K * x := by rw [hx, pow_succ]; ring
    have hKxN : K * x ≤ N := by
      rw [← hKx, hN]; exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hj)
    set n := (B.filter fun a => x < a ∧ a + m ≤ K * x).card with hn
    -- n² ≥ x
    have hnx : x ≤ n ^ 2 := by
      have h2x : 2 * x ≤ K * x := Nat.mul_le_mul_right x hK2
      have hP := h (K * x - m) (by omega)
      have hQ := card_filter_Icc_le_three_sqrt A hS x
      have hsub : (Finset.Icc 1 (K * x - m)).filter (· ∈ A) ⊆
          (Finset.Icc 1 x).filter (· ∈ A) ∪ B.filter fun a => x < a ∧ a + m ≤ K * x := by
        intro a ha
        simp only [mem_filter, mem_Icc, mem_union, hB] at ha ⊢
        by_cases hax : a ≤ x
        · left; exact ⟨⟨ha.1.1, hax⟩, ha.2⟩
        · right; refine ⟨⟨⟨ha.1.1, by omega⟩, ha.2⟩, by omega, by omega⟩
      have hcard := (card_le_card hsub).trans (card_union_le _ _)
      have hcard' : (((Finset.Icc 1 (K * x - m)).filter (· ∈ A)).card : ℝ) ≤
          ((Finset.Icc 1 x).filter (· ∈ A)).card + n := by exact_mod_cast hcard
      have hx0 : (0 : ℝ) ≤ x := by positivity
      have hcast : ((K * x - m : ℕ) : ℝ) = K * x - m := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hbig : (K : ℝ) * x - m ≥ K * x / 2 := by
        have : (m : ℝ) ≤ x := by exact_mod_cast hxm
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
        nlinarith
      have h4 : 4 * Real.sqrt x ≤ c * Real.sqrt (K * x - m : ℕ) := by
        rw [hcast]
        have hs : 0 ≤ Real.sqrt ((K : ℝ) * x - m) := Real.sqrt_nonneg _
        have hs2 : Real.sqrt ((K : ℝ) * x - m) ^ 2 = K * x - m := Real.sq_sqrt (by linarith)
        have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
        have : (4 * Real.sqrt x) ^ 2 ≤ (c * Real.sqrt ((K : ℝ) * x - m)) ^ 2 := by
          rw [mul_pow, mul_pow, hs2, hx2]; nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
      have hn' : Real.sqrt x ≤ n := by linarith
      have : (x : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
        nlinarith [Real.sqrt_nonneg (x : ℝ)]
      exact_mod_cast this
    -- Cauchy–Schwarz on the block
    have hS1 := mul_card_filter_le_sum_card_sidonWindow B m x (K * x)
    have hCS : (∑ t ∈ Ioc x (K * x), (sidonWindow B m t).card) ^ 2 ≤
        (Ioc x (K * x)).card * ∑ t ∈ Ioc x (K * x), (sidonWindow B m t).card ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hT : (Ioc x (K * x)).card ≤ K * x := by rw [Nat.card_Ioc]; omega
    rw [hKx]
    have hx0 : 0 < x := by omega
    have key : x * (m * m) ≤ x * (K * ∑ t ∈ Ioc x (K * x), (sidonWindow B m t).card ^ 2) := by
      calc x * (m * m) ≤ (m * n) ^ 2 := by nlinarith
        _ ≤ (∑ t ∈ Ioc x (K * x), (sidonWindow B m t).card) ^ 2 := Nat.pow_le_pow_left hS1 2
        _ ≤ _ := hCS
        _ ≤ (K * x) * ∑ t ∈ Ioc x (K * x), (sidonWindow B m t).card ^ 2 := Nat.mul_le_mul_right _ hT
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left key hx0
  -- sum over the blocks
  have htot : J * (m * m) ≤ K * (4 * (m * m)) := by
    calc J * (m * m) = ∑ j ∈ range J, m * m := by simp
      _ ≤ ∑ j ∈ range J, K * ∑ t ∈ Ioc (m * K ^ j) (m * K ^ (j + 1)),
            (sidonWindow B m t).card ^ 2 := sum_le_sum hblock
      _ = K * ∑ t ∈ Ioc m N, (sidonWindow B m t).card ^ 2 := by
            rw [← mul_sum, sum_Ioc_geom_blocks _ m K (by omega) J]
      _ ≤ _ := Nat.mul_le_mul_left K hup'
  have : 1 ≤ m * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

/-- `|A ∩ [1, N]|` as a `Finset` count. -/
lemma ncard_inter_Icc_eq_card_filter (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Icc 1 N).ncard = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_setOf_eq]
  tauto

/-- **An infinite Sidon set is infinitely often sparse** (Erdős): for a Sidon set `A ⊆ ℕ`,
`liminf |A ∩ [1, N]| / √N = 0`. Use it to show that no Sidon sequence has `A(N) ≥ c√N` for all
large `N` (compare `h(N) ~ √N` for finite Sidon sets). -/
theorem sidon_liminf_ncard_div_sqrt_eq_zero (A : Set ℕ) (hS : IsSidon A) :
    Filter.atTop.liminf (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ).sqrt) = 0 := by
  set u := fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt with hu
  have hnn : ∀ N, 0 ≤ u N := fun N => by positivity
  have hle : ∀ N, u N ≤ 3 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hu]
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    simp only [hu, ncard_inter_Icc_eq_card_filter]
    rw [div_le_iff₀ hs]
    exact card_filter_Icc_le_three_sqrt A hS N
  have hfreq : ∀ ε > 0, ∃ᶠ N in atTop, u N ≤ ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro n₀
    by_contra hcon
    push_neg at hcon
    refine sidon_not_eventually_ge_mul_sqrt A hS hε (max n₀ 1) fun n hn => ?_
    have h1 := hcon n (le_of_max_le_left hn)
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (le_of_max_le_right hn))
    simp only [hu, ncard_inter_Icc_eq_card_filter] at h1
    rw [lt_div_iff₀ hs] at h1
    exact h1.le
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge (Eventually.of_forall hnn)
  apply le_antisymm
  · by_contra hpos
    push_neg at hpos
    have := liminf_le_of_frequently_le (hfreq _ (half_pos hpos)) hbdd
    linarith
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hle) (Eventually.of_forall hnn)

end SparseInfinitely


section DisjointDifferences

open Finset Filter Asymptotics
open scoped Pointwise

/-- **Rotating a modular Sidon set.** If the pairwise sums of `S` are distinct modulo `m`, so are
those of its rotation `x ↦ (x + t) % m`, and the rotation is a Sidon set of naturals below `m`. -/
lemma isSidon_rotate {S : Finset ℕ} {m : ℕ} (t : ℕ)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (a + b) % m = (c + d) % m →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    IsSidon ((S.image fun x => (x + t) % m : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a, ha, rfl⟩ := hi₁
  obtain ⟨c, hc, rfl⟩ := hj₁
  obtain ⟨b, hb, rfl⟩ := hi₂
  obtain ⟨d, hd, rfl⟩ := hj₂
  have e1 : (a + t) % m + (b + t) % m ≡ a + b + 2 * t [MOD m] := by
    have := (Nat.mod_modEq (a + t) m).add (Nat.mod_modEq (b + t) m)
    convert this using 1; ring
  have e2 : (c + t) % m + (d + t) % m ≡ c + d + 2 * t [MOD m] := by
    have := (Nat.mod_modEq (c + t) m).add (Nat.mod_modEq (d + t) m)
    convert this using 1; ring
  have e3 : a + b + 2 * t ≡ c + d + 2 * t [MOD m] := e1.symm.trans (e ▸ e2)
  rcases hS a ha b hb c hc d hd (Nat.ModEq.add_right_cancel' _ e3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The rotation `x ↦ (x + t) % m` is injective on naturals below `m`. -/
lemma card_image_rotate {S : Finset ℕ} {m : ℕ} (hS : S ⊆ range m) (t : ℕ) :
    (S.image fun x => (x + t) % m).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_range.1 (hS hx); have hy' := mem_range.1 (hS hy)
  have : x ≡ y [MOD m] := Nat.ModEq.add_right_cancel' t hxy
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this

/-- **A balanced rotation.** For `S ⊆ [0, 2h)` there is a rotation `x ↦ (x + t) % 2h` putting
exactly `|S| / 2` elements of `S` in the lower half `[0, h)`. -/
lemma exists_rotate_half {S : Finset ℕ} {h : ℕ} (hS : S ⊆ range (2 * h)) :
    ∃ t, (S.filter fun a => (a + t) % (2 * h) < h).card = S.card / 2 := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : S = ∅ := by simpa using hS
    subst this; exact ⟨0, by simp⟩
  set m := 2 * h with hm
  have inj : ∀ a ∈ S, ∀ b ∈ S, ∀ s, (a + s) % m = (b + s) % m → a = b := by
    intro a ha b hb s hab
    have ha' := mem_range.1 (hS ha); have hb' := mem_range.1 (hS hb)
    have : a ≡ b [MOD m] := Nat.ModEq.add_right_cancel' s hab
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
  have one : ∀ s r, (S.filter fun a => (a + s) % m = r).card ≤ 1 := by
    intro s r
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [mem_filter] at ha hb
    exact inj a ha.1 b hb.1 s (ha.2.trans hb.2.symm)
  have succ_mod : ∀ x, ((x + 1) % m = 0 ∧ x % m + 1 = m) ∨ (x + 1) % m = x % m + 1 := by
    intro x
    have hlt := Nat.mod_lt x (show 0 < m by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
    rcases Nat.lt_or_ge (x % m + 1) m with h1 | h1
    · right; exact Nat.mod_eq_of_lt h1
    · left; rw [show x % m + 1 = m by omega, Nat.mod_self]; omega
  let g : ℕ → ℕ := fun t => (S.filter fun a => (a + t) % m < h).card
  have step : ∀ t, g (t + 1) ≤ g t + 1 ∧ g t ≤ g (t + 1) + 1 := by
    intro t
    constructor
    · calc g (t + 1) ≤ ((S.filter fun a => (a + t) % m < h) ∪
            (S.filter fun a => (a + t) % m = m - 1)).card := by
            apply card_le_card
            intro a ha
            simp only [mem_filter, mem_union] at ha ⊢
            rw [← add_assoc] at ha
            rcases succ_mod (a + t) with h0 | h0
            · right; exact ⟨ha.1, by omega⟩
            · left; exact ⟨ha.1, by omega⟩
        _ ≤ g t + 1 := (card_union_le _ _).trans (Nat.add_le_add_left (one t (m - 1)) _)
    · calc g t ≤ ((S.filter fun a => (a + (t + 1)) % m < h) ∪
            (S.filter fun a => (a + t) % m = h - 1)).card := by
            apply card_le_card
            intro a ha
            simp only [mem_filter, mem_union] at ha ⊢
            by_cases he : (a + t) % m = h - 1
            · right; exact ⟨ha.1, he⟩
            · left; refine ⟨ha.1, ?_⟩
              rw [← add_assoc]
              rcases succ_mod (a + t) with h0 | h0 <;> omega
        _ ≤ g (t + 1) + 1 :=
            (card_union_le _ _).trans (Nat.add_le_add_left (one t (h - 1)) _)
  have hsum : g 0 + g h = S.card := by
    have e0 : (S.filter fun a => (a + 0) % m < h) = S.filter fun a => a < h := by
      apply filter_congr; intro a ha
      rw [add_zero, Nat.mod_eq_of_lt (mem_range.1 (hS ha))]
    have eh : (S.filter fun a => (a + h) % m < h) = S.filter fun a => ¬ a < h := by
      apply filter_congr; intro a ha
      have ha' := mem_range.1 (hS ha)
      rcases Nat.lt_or_ge a h with h1 | h1
      · rw [Nat.mod_eq_of_lt (show a + h < m by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (show m ≤ a + h by omega),
          Nat.mod_eq_of_lt (show a + h - m < m by omega)]; omega
    show (S.filter fun a => (a + 0) % m < h).card + (S.filter fun a => (a + h) % m < h).card = _
    rw [e0, eh, card_filter_add_card_filter_not]
  obtain ⟨t, -, ht⟩ := exists_eq_of_step_le_one g step h (S.card / 2) (by omega)
  exact ⟨t, ht⟩

/-- A subset of a Sidon set is Sidon. -/
lemma isSidon_mono {A B : Finset ℕ} (hBA : B ⊆ A) (hA : IsSidon (A : Set ℕ)) :
    IsSidon (B : Set ℕ) := by
  intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ e
  exact hA i₁ (hBA h₁) j₁ (hBA h₂) i₂ (hBA h₃) j₂ (hBA h₄) e

/-- Shifting a Sidon set up keeps it Sidon. -/
lemma isSidon_image_add (A : Finset ℕ) (c : ℕ) (hS : IsSidon (A : Set ℕ)) :
    IsSidon ((A.image (· + c) : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **Disjoint parts of a Sidon set have disjoint difference sets.** If `X` and `Y` are disjoint
nonempty subsets of a Sidon set of naturals, `(X - X) ∩ (Y - Y) = {0}` (truncated subtraction). -/
lemma sub_inter_sub_eq_zero {R X Y : Finset ℕ} (hR : IsSidon (R : Set ℕ)) (hX : X ⊆ R) (hY : Y ⊆ R)
    (hXY : Disjoint X Y) (hXn : X.Nonempty) (hYn : Y.Nonempty) : (X - X) ∩ (Y - Y) = {0} := by
  ext x
  simp only [mem_inter, Finset.mem_sub, mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, a', ha', rfl⟩, b, hb, b', hb', e⟩
    by_contra hx
    have h1 := hR a (hX ha) b (hY hb) b' (hY hb') a' (hX ha') (by omega)
    rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Finset.disjoint_left.1 hXY ha hb
    · omega
  · rintro rfl
    obtain ⟨a, ha⟩ := hXn; obtain ⟨b, hb⟩ := hYn
    exact ⟨⟨a, ha, a, ha, by simp⟩, b, hb, b, hb, by simp⟩

/-- Shifting up keeps the difference set. -/
lemma image_add_sub_self (X : Finset ℕ) (c : ℕ) :
    X.image (· + c) - X.image (· + c) = X - X := by
  ext x
  simp only [Finset.mem_sub, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega⟩

/-- Shifting down (all elements at least `c`) keeps the difference set. -/
lemma image_sub_sub_self (X : Finset ℕ) (c : ℕ) (hc : ∀ x ∈ X, c ≤ x) :
    X.image (· - c) - X.image (· - c) = X - X := by
  ext x
  simp only [Finset.mem_sub, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have := hc a ha; have := hc b hb
    exact ⟨a, ha, b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have := hc a ha; have := hc b hb
    exact ⟨a - c, ⟨a, ha, rfl⟩, b - c, ⟨b, hb, rfl⟩, by omega⟩

/-- **Two Sidon sets with disjoint difference sets, nearly as large as possible together.** For an
odd prime `p` there are Sidon sets `A, B ⊆ {1, …, (p² - 1)/2}` with `(p - 1)/2` elements each and
`(A - A) ∩ (B - B) = {0}`: rotate a Bose–Chowla set so that half of it lies in the lower half of
`[0, p² - 1)`, then take the two halves. Together `C(|A|, 2) + C(|B|, 2) ~ C(h(N), 2)`, which answers
Erdős 43 (ii) negatively. -/
lemma exists_sidon_pair_disjoint_differences (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 ((p ^ 2 - 1) / 2) ∧ B ⊆ Icc 1 ((p ^ 2 - 1) / 2) ∧
      IsSidon (A : Set ℕ) ∧ IsSidon (B : Set ℕ) ∧ A.card = (p - 1) / 2 ∧ B.card = (p - 1) / 2 ∧
      (A - A) ∩ (B - B) = {0} := by
  classical
  have hpp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hsq : 3 * p ≤ p ^ 2 := by nlinarith
  set h := (p ^ 2 - 1) / 2 with hh
  have hm : p ^ 2 - 1 = 2 * h := by
    have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    omega
  obtain ⟨S, hS, hcard, hmod⟩ := exists_modSidon_card_prime p
  rw [hm] at hS hmod
  obtain ⟨t, ht⟩ := exists_rotate_half hS
  set rot : ℕ → ℕ := fun x => (x + t) % (2 * h) with hrot
  have hR : IsSidon ((S.image rot : Finset ℕ) : Set ℕ) := isSidon_rotate t hmod
  have hinj : Set.InjOn rot S := by
    intro x hx y hy hxy
    have hx' := mem_range.1 (hS hx); have hy' := mem_range.1 (hS hy)
    have : x ≡ y [MOD 2 * h] := Nat.ModEq.add_right_cancel' t hxy
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  have hpos : 0 < 2 * h := by omega
  set X := (S.filter fun a => rot a < h).image rot with hX
  set Yf := (S.filter fun a => ¬ rot a < h).image rot with hYf
  have hXc : X.card = (p - 1) / 2 := by
    rw [hX, card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_filter.1 hx).1)), ht, hcard]
    omega
  have hYfc : (p - 1) / 2 ≤ Yf.card := by
    rw [hYf, card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_filter.1 hx).1))]
    have : _ = S.card := card_filter_add_card_filter_not (fun a => rot a < h)
    have ht' : (S.filter fun a => rot a < h).card = S.card / 2 := ht
    omega
  obtain ⟨Y, hYYf, hYc⟩ := exists_subset_card_eq hYfc
  have hXR : X ⊆ S.image rot := image_subset_image (filter_subset _ _)
  have hYR : Y ⊆ S.image rot := hYYf.trans (image_subset_image (filter_subset _ _))
  have hXlt : ∀ x ∈ X, x < h := by
    intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 ha).2
  have hYge : ∀ y ∈ Y, h ≤ y ∧ y < 2 * h := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := mem_image.1 (hYYf hy)
    exact ⟨by have := (mem_filter.1 ha).2; omega, Nat.mod_lt _ hpos⟩
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro a ha hb
    have := hXlt a ha; have := (hYge a hb).1; omega
  have hk : 1 ≤ (p - 1) / 2 := by omega
  have hXn : X.Nonempty := card_pos.1 (by omega)
  have hYn : Y.Nonempty := card_pos.1 (by omega)
  refine ⟨X.image (· + 1), Y.image (· - (h - 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    have := hXlt x hx; rw [mem_Icc]; omega
  · intro a ha; obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    have := hYge y hy; rw [mem_Icc]; omega
  · exact isSidon_image_add X 1 (isSidon_mono hXR hR)
  · exact isSidon_image_sub Y (h - 1) (isSidon_mono hYR hR) (fun y hy => by
      have := hYge y hy; omega)
  · rw [card_image_of_injective _ (add_left_injective 1), hXc]
  · rw [card_image_of_injOn, hYc]
    intro a ha b hb e
    have := hYge a ha; have := hYge b hb
    simp only at e; omega
  · rw [image_add_sub_self, image_sub_sub_self Y (h - 1) (fun y hy => by
      have := hYge y hy; omega)]
    exact sub_inter_sub_eq_zero hR hXR hYR hdisj hXn hYn

/-- **`h(N) ≤ (1 + δ)√N` for large `N`**: the largest Sidon subset of `{1, …, N}` has at most
`(1 + δ)√N` elements eventually (from `h(N) ~ √N`). -/
lemma eventually_maxSidonSubsetCard_Icc_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((Finset.Icc 1 N).maxSidonSubsetCard : ℝ) ≤ (1 + δ) * √(N : ℝ) := by
  have hne : ∀ᶠ N : ℕ in atTop, √(N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).1
    maxSidonSubsetCard_Icc_isEquivalent_sqrt
  filter_upwards [ht.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith)),
    eventually_ge_atTop 1] with N hN h1
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h1)
  simp only [Pi.div_apply] at hN
  rw [div_lt_iff₀ hs] at hN
  exact hN.le

end DisjointDifferences

/-! ### Building infinite Sidon sets by separated blocks

From the proof of Erdős 329 `variants.lower_bound` (dogfood/Erdos329Lower.lean): pruning close
neighbors in a Sidon set, taking the union of two well-separated Sidon sets, and taking a monotone
union of Sidon sets. -/

/-- **Few elements of a Sidon set have a close neighbor above.** In a finite Sidon set `B ⊆ ℕ`, at
most `M` elements `b ∈ B` have another element `b' ∈ B` with `b < b' ≤ b + M` (each gives a
distinct positive difference `b' - b ∈ [1, M]`). Use it to prune elements of a Sidon set that lie
within distance `M` of another element while losing at most `M` elements (e.g., before taking a
union with a smaller Sidon set). -/
lemma sidon_card_close_le (B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) (M : ℕ) :
    (B.filter fun b => ∃ b' ∈ B, b < b' ∧ b' ≤ b + M).card ≤ M := by
  let S := B.filter fun b => ∃ b' ∈ B, b < b' ∧ b' ≤ b + M
  let f : ℕ → ℕ := fun b =>
    if h : ∃ b' ∈ B, b < b' ∧ b' ≤ b + M then Classical.choose h - b else 0
  calc S.card ≤ (Finset.Icc 1 M).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro b hb
          simp only [S, Finset.mem_coe, Finset.mem_filter] at hb
          have hspec := Classical.choose_spec hb.2
          simp only [f, dite_eq_left hb.2, Finset.mem_coe, Finset.mem_Icc]
          omega
        · intro b₁ hb₁ b₂ hb₂ heq
          simp only [S, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
          obtain ⟨h₁'B, h₁lt, _⟩ := Classical.choose_spec hb₁.2
          obtain ⟨h₂'B, h₂lt, _⟩ := Classical.choose_spec hb₂.2
          simp only [f, dite_eq_left hb₁.2, dite_eq_left hb₂.2] at heq
          have hsum : Classical.choose hb₁.2 + b₂ = Classical.choose hb₂.2 + b₁ := by omega
          have hsid := (Set.isSidon_iff_le (B : Set ℕ)).mp hB
          rcases le_total (Classical.choose hb₁.2) b₂ with hle₁ | hle₁ <;>
            rcases le_total (Classical.choose hb₂.2) b₁ with hle₂ | hle₂
          · exact (hsid _ h₁'B _ hb₂.1 _ h₂'B _ hb₁.1 hle₁ hle₂ hsum).2.symm
          · have := (hsid _ h₁'B _ hb₂.1 _ hb₁.1 _ h₂'B hle₁ hle₂ (by omega)).1; omega
          · have := (hsid _ hb₂.1 _ h₁'B _ h₂'B _ hb₁.1 hle₁ hle₂ (by omega)).1; omega
          · exact (hsid _ hb₂.1 _ h₁'B _ hb₁.1 _ h₂'B hle₁ hle₂ (by omega)).1.symm
    _ = M := by simp

/-- **Union of two well-separated Sidon sets.** If `A ⊆ [0, M]` and `B ⊆ [L, U)` are Sidon sets of
naturals with `2 * M < L`, `M + U ≤ 2 * L`, and every two distinct elements of `B` more than `M`
apart (`b < b' → b + M < b'`), then `A ∪ B` is Sidon. Use it to glue a new Sidon block `B` at a
larger scale onto an existing bounded Sidon set `A` (e.g., when building an infinite Sidon set
inductively). -/
lemma isSidon_union_far {A B : Set ℕ} {M L U : ℕ}
    (hA : IsSidon A) (hAM : ∀ a ∈ A, a ≤ M)
    (hB : IsSidon B) (hBlo : ∀ b ∈ B, L ≤ b) (hBhi : ∀ b ∈ B, b < U)
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b < b' → b + M < b')
    (hL : 2 * M < L) (hU : M + U ≤ 2 * L) :
    IsSidon (A ∪ B) := by
  rw [Set.isSidon_iff_le] at hA hB ⊢
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
  rcases ha₁ with ha₁ | ha₁
  · rcases hb₁ with hb₁ | hb₁
    · rcases ha₂ with ha₂ | ha₂ <;> rcases hb₂ with hb₂ | hb₂
      · exact hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
      · have := hAM a₁ ha₁; have := hAM b₁ hb₁; have := hBlo b₂ hb₂; omega
      · have := hAM b₂ hb₂; have := hBlo a₂ ha₂; omega
      · have := hAM a₁ ha₁; have := hAM b₁ hb₁; have := hBlo a₂ ha₂; have := hBlo b₂ hb₂; omega
    · rcases ha₂ with ha₂ | ha₂ <;> rcases hb₂ with hb₂ | hb₂
      · have := hBlo b₁ hb₁; have := hAM a₂ ha₂; have := hAM b₂ hb₂; omega
      · rcases lt_trichotomy b₁ b₂ with hlt | rfl | hlt
        · have := hBsep b₁ hb₁ b₂ hb₂ hlt; have := hAM a₁ ha₁; omega
        · exact ⟨by omega, rfl⟩
        · have := hBsep b₂ hb₂ b₁ hb₁ hlt; have := hAM a₂ ha₂; omega
      · have := hAM b₂ hb₂; have := hBlo a₂ ha₂; omega
      · have := hAM a₁ ha₁; have := hBhi b₁ hb₁; have := hBlo a₂ ha₂; have := hBlo b₂ hb₂; omega
  · rcases hb₁ with hb₁ | hb₁
    · have := hAM b₁ hb₁; have := hBlo a₁ ha₁; omega
    · rcases ha₂ with ha₂ | ha₂ <;> rcases hb₂ with hb₂ | hb₂
      · have := hBlo a₁ ha₁; have := hBlo b₁ hb₁; have := hAM a₂ ha₂; have := hAM b₂ hb₂; omega
      · have := hBlo a₁ ha₁; have := hBlo b₁ hb₁; have := hAM a₂ ha₂; have := hBhi b₂ hb₂; omega
      · have := hAM b₂ hb₂; have := hBlo a₂ ha₂; omega
      · exact hB a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum

/-- **Increasing union of Sidon sets is Sidon.** If `A : ι → Set α` is a monotone family of Sidon
sets indexed by a semilattice (for instance `ℕ → Set ℕ`), then `⋃ i, A i` is Sidon: any four
elements lie in a common `A K`. Use it when building an infinite Sidon set as the union of an
increasing chain of finite Sidon sets. -/
lemma isSidon_iUnion {ι α : Type*} [SemilatticeSup ι] [AddCommMonoid α]
    {A : ι → Set α} (hmono : Monotone A) (hS : ∀ i, IsSidon (A i)) :
    IsSidon (⋃ i, A i) := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hsum
  obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp ha₁
  obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp ha₂
  obtain ⟨k₃, hk₃⟩ := Set.mem_iUnion.mp hb₁
  obtain ⟨k₄, hk₄⟩ := Set.mem_iUnion.mp hb₂
  let K := (k₁ ⊔ k₂) ⊔ (k₃ ⊔ k₄)
  exact hS K a₁ (hmono (le_trans le_sup_left le_sup_left) hk₁)
    a₂ (hmono (le_trans le_sup_right le_sup_left) hk₂)
    b₁ (hmono (le_trans le_sup_left le_sup_right) hk₃)
    b₂ (hmono (le_trans le_sup_right le_sup_right) hk₄) hsum

/-! ### Maximal Sidon extensions, residue-class bounds, modular lifts, and vertex-disjoint triples

From the proof of Erdős 156 `variants.ruzsa_upper_bound` (dogfood/Erdos156Ruzsa.lean): extending
a finite Sidon set to an inclusion-maximal Sidon subset, bounding elements of a Sidon set in a
subset of residue classes modulo `M`, lifting a modular Sidon set by arbitrary multiples of `M`,
and finding many vertex-disjoint representations `r = x + y - z` in a Bose–Chowla modular Sidon
set. -/

/-- **Extending a Sidon set to a maximal Sidon subset.** Any Sidon subset `A₀` of a finite set `U`
in an additive commutative monoid extends to a Sidon subset `A ⊆ U` containing `A₀` that is
inclusion-maximal in `U` (no `x ∈ U \ A` can be inserted while remaining Sidon). Use it when
completing an explicit Sidon construction (such as a modular lift) to a maximal Sidon set in
`{1, …, N}`. -/
lemma exists_maximal_sidon_subset {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {U A₀ : Finset α} (hsub : A₀ ⊆ U) (hsid : IsSidon (A₀ : Set α)) :
    ∃ A : Finset α, A₀ ⊆ A ∧ A ⊆ U ∧ IsSidon (A : Set α) ∧
      ∀ x ∈ U, x ∉ A → ¬ IsSidon ((insert x A : Finset α) : Set α) := by
  classical
  let ℱ : Finset (Finset α) := U.powerset.filter fun A => A₀ ⊆ A ∧ IsSidon (A : Set α)
  have hA₀_mem : A₀ ∈ ℱ := by
    simp [ℱ, Finset.mem_powerset, hsub, hsid]
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨A₀, hA₀_mem⟩
  simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hA_mem
  rcases hA_mem with ⟨hAsub, hA₀A, hAsid⟩
  refine ⟨A, hA₀A, hAsub, hAsid, ?_⟩
  intro x hxU hxA hsid'
  have hB_mem : insert x A ∈ ℱ := by
    simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset_iff.mpr ⟨hxU, hAsub⟩,
      hA₀A.trans (Finset.subset_insert x A), hsid'⟩
  have hle : (insert x A).card ≤ A.card := hA_max (insert x A) hB_mem
  have hlt : A.card < (insert x A).card := Finset.card_lt_card (Finset.ssubset_insert hxA)
  omega

/-- **Elements of a Sidon set in restricted residue classes modulo `M`.** A Sidon set `A ⊆ [0, N]`
has at most `|T| + N / M` elements whose residues modulo `M` lie in `T ⊆ ZMod M`: within each
residue class `t ∈ T`, pairs `b < a` produce distinct positive multiples of `M` at most `N`, giving
`∑ |A_t| ≤ ∑ (1 + |P_t|) ≤ |T| + N / M`. Use it to upper-bound a Sidon set forced into a small set
of residue classes (e.g., Ruzsa's maximal Sidon upper bound). -/
lemma sidon_card_mod_subset_le {M N : ℕ} (hM : 1 ≤ M) (T : Finset (ZMod M))
    {A : Finset ℕ} (hbound : ∀ a ∈ A, a ≤ N) (hsid : IsSidon (A : Set ℕ)) :
    (A.filter fun (a : ℕ) => (a : ZMod M) ∈ T).card ≤ T.card + N / M := by
  let A_T : Finset ℕ := A.filter fun (a : ℕ) => (a : ZMod M) ∈ T
  let F : ZMod M → Finset ℕ := fun t => A_T.filter fun (a : ℕ) => (a : ZMod M) = t
  let P : Finset ℕ → Finset (ℕ × ℕ) := fun S => (S ×ˢ S).filter fun p => p.1 < p.2
  have hcard_fiber : A_T.card = ∑ t ∈ T, (F t).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun (a : ℕ) => (a : ZMod M))
      (s := A_T) (t := T) (fun a ha => (Finset.mem_filter.mp ha).2)
  have hS_le : ∀ S : Finset ℕ, S.card ≤ 1 + (P S).card := by
    intro S
    by_cases hne : S.Nonempty
    · let m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      have himg_sub : (S.erase m).image (fun a => (m, a)) ⊆ P S := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rcases Finset.mem_erase.mp ha with ⟨ham, haS⟩
        have hle : m ≤ a := Finset.min'_le S a haS
        simp only [P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmS, haS⟩, lt_of_le_of_ne hle (Ne.symm ham)⟩
      have hcard_img : ((S.erase m).image (fun a => (m, a))).card = (S.erase m).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      have hle_P : (S.erase m).card ≤ (P S).card := by
        rw [← hcard_img]
        exact Finset.card_le_card himg_sub
      have herase : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem hmS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  let Q : Finset (ℕ × ℕ) :=
    (A_T ×ˢ A_T).filter fun p => p.1 < p.2 ∧ (p.1 : ZMod M) = (p.2 : ZMod M)
  have hdisj : Set.PairwiseDisjoint (T : Set (ZMod M)) (fun t => P (F t)) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P, F, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact hne (hp₁.1.1.2.symm.trans hp₂.1.1.2)
  have hbiUnion_sub : T.biUnion (fun t => P (F t)) ⊆ Q := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
    simp only [P, F, Finset.mem_filter, Finset.mem_product] at hpt
    simp only [Q, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hpt.1.1.1, hpt.1.2.1⟩, hpt.2, hpt.1.1.2.trans hpt.1.2.2.symm⟩
  have hsum_P_le : ∑ t ∈ T, (P (F t)).card ≤ Q.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hbiUnion_sub
  have hdvd_of_Q : ∀ p ∈ Q, M ∣ p.2 - p.1 := by
    intro p hp
    simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp
    have hlt : p.1 < p.2 := hp.2.1
    have hmod : (p.1 : ZMod M) = (p.2 : ZMod M) := hp.2.2
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (le_of_lt hlt), hmod, sub_self]
  have hQ_le : Q.card ≤ N / M := by
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => (p.2 - p.1) / M) (Q : Set (ℕ × ℕ))
        (Finset.Icc 1 (N / M) : Set ℕ) := by
      intro p hp
      have hp' : p ∈ Q := hp
      have hdvd : M ∣ p.2 - p.1 := hdvd_of_Q p hp'
      simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp'
      have hlt : p.1 < p.2 := hp'.2.1
      have haN : p.2 ≤ N := hbound p.2 hp'.1.2.1
      have hM_le : M ≤ p.2 - p.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.div_pos hM_le (by omega), Nat.div_le_div_right (by omega)⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 - p.1) / M) (Q : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hdvd₁ : M ∣ p₁.2 - p₁.1 := hdvd_of_Q p₁ hp₁
      have hdvd₂ : M ∣ p₂.2 - p₂.1 := hdvd_of_Q p₂ hp₂
      have hsub_eq : p₁.2 - p₁.1 = p₂.2 - p₂.1 := by
        dsimp only at heq
        calc p₁.2 - p₁.1 = M * ((p₁.2 - p₁.1) / M) := (Nat.mul_div_cancel' hdvd₁).symm
          _ = M * ((p₂.2 - p₂.1) / M) := by rw [heq]
          _ = p₂.2 - p₂.1 := Nat.mul_div_cancel' hdvd₂
      have hp₁' : p₁ ∈ Q := hp₁
      have hp₂' : p₂ ∈ Q := hp₂
      simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp₁' hp₂'
      have hsum_eq : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by omega
      have hcase := hsid p₁.2 hp₁'.1.2.1 p₂.2 hp₂'.1.2.1 p₂.1 hp₂'.1.1.1 p₁.1 hp₁'.1.1.1 hsum_eq
      rcases hcase with ⟨h2, h1⟩ | ⟨hcontra, _⟩
      · exact Prod.ext h1.symm h2
      · omega
    calc Q.card ≤ (Finset.Icc 1 (N / M)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = N / M := by simp
  calc A_T.card = ∑ t ∈ T, (F t).card := hcard_fiber
    _ ≤ ∑ t ∈ T, (1 + (P (F t)).card) := Finset.sum_le_sum fun t _ => hS_le (F t)
    _ = T.card + ∑ t ∈ T, (P (F t)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ T.card + Q.card := Nat.add_le_add_left hsum_P_le T.card
    _ ≤ T.card + N / M := Nat.add_le_add_left hQ_le T.card

/-- **Lifting a modular Sidon set by arbitrary multiples of `M`.** If `S ⊆ ℕ` has pairwise sums
distinct modulo `M`, then for any function `k : ℕ → ℕ`, the lifted set `{s + M * k s | s ∈ S}` is
a Sidon set of naturals (reducing a sum equality modulo `M` recovers the summands in `S`). Use it
when constructing Sidon sets in `[1, N]` by choosing independent quotient digits `k s` for each
residue of a modular Sidon set. -/
lemma isSidon_image_add_mul_of_modSidon {M : ℕ} {S : Finset ℕ}
    (hmod : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      ((a : ZMod M) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (k : ℕ → ℕ) :
    IsSidon ((S.image fun s => s + M * k s : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
  rcases Finset.mem_image.mp hi₁ with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hj₁ with ⟨t₁, ht₁, rfl⟩
  rcases Finset.mem_image.mp hi₂ with ⟨s₂, hs₂, rfl⟩
  rcases Finset.mem_image.mp hj₂ with ⟨t₂, ht₂, rfl⟩
  have hcast : ((s₁ + M * k s₁ + (s₂ + M * k s₂) : ℕ) : ZMod M) =
      ((t₁ + M * k t₁ + (t₂ + M * k t₂) : ℕ) : ZMod M) := congrArg Nat.cast heq
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
  rcases hmod s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hcast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Shifted Bose–Chowla modular Sidon set in `[1, p² - 1]`.** For every prime `p`, there is a
set `S₁ ⊆ {1, …, p² - 1}` of size `p` that injects into `ZMod (p² - 1)` and has pairwise sums
distinct in `ZMod (p² - 1)` (obtained by shifting `exists_modSidon_card_prime` by `+1`). Use it
when working with positive integers in `{1, …, N}` and `ZMod (p² - 1)` arithmetic simultaneously. -/
lemma exists_modSidon_Icc_card_prime (p : ℕ) [Fact p.Prime] :
    ∃ S₁ : Finset ℕ, S₁ ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ S₁.card = p ∧
      Set.InjOn (Nat.cast : ℕ → ZMod (p ^ 2 - 1)) (S₁ : Set ℕ) ∧
      ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
        ((a : ZMod (p ^ 2 - 1)) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨S, hSsub, hScard, hSsid⟩ := exists_modSidon_card_prime p
  refine ⟨S.image (· + 1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hs' : s < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hs)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), hScard]
  · intro a ha b hb hcast
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨sb, hsb, rfl⟩
    have hsa' : sa < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hsa)
    have hsb' : sb < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hsb)
    have hcast' : (sa : ZMod (p ^ 2 - 1)) = (sb : ZMod (p ^ 2 - 1)) := by
      simpa [Nat.cast_add] using hcast
    have hmod : sa % (p ^ 2 - 1) = sb % (p ^ 2 - 1) :=
      (ZMod.natCast_eq_natCast_iff' sa sb (p ^ 2 - 1)).mp hcast'
    rw [Nat.mod_eq_of_lt hsa', Nat.mod_eq_of_lt hsb'] at hmod
    omega
  · intro a ha b hb c hc d hd hcast
    rcases Finset.mem_image.mp ha with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨sb, hsb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨sc, hsc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨sd, hsd, rfl⟩
    have hcast' : ((sa + sb : ℕ) : ZMod (p ^ 2 - 1)) = ((sc + sd : ℕ) : ZMod (p ^ 2 - 1)) := by
      have h1 : ((sa + sb : ℕ) : ZMod (p ^ 2 - 1)) + 2 =
          ((sc + sd : ℕ) : ZMod (p ^ 2 - 1)) + 2 := by
        push_cast at hcast ⊢
        linear_combination hcast
      exact add_right_cancel h1
    have hmod : (sa + sb) % (p ^ 2 - 1) = (sc + sd) % (p ^ 2 - 1) :=
      (ZMod.natCast_eq_natCast_iff' (sa + sb) (sc + sd) (p ^ 2 - 1)).mp hcast'
    rcases hSsid sa hsa sb hsb sc hsc sd hsd hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- **Pairwise vertex-disjointness of a finite family of triples.** Every two distinct triples
`t₁ ≠ t₂` in `ℳ` share no coordinate (`Disjoint {t₁.1, t₁.2.1, t₁.2.2} {t₂.1, t₂.2.1, t₂.2.2}`). -/
def TriplesDisjoint {α : Type*} [DecidableEq α] (ℳ : Finset (α × α × α)) : Prop :=
  ∀ t₁ ∈ ℳ, ∀ t₂ ∈ ℳ, t₁ ≠ t₂ →
    Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset α) {t₂.1, t₂.2.1, t₂.2.2}

/-- **Many vertex-disjoint representations `r = x + y - z` from a dense modular Sidon set.** Given
a modular Sidon set `S_z ⊆ ZMod (p² - 1)` of size `p` (`p ≥ 2`), there is a small bad set
`T_z ⊇ S_z` of size `≤ 7 * p` such that every residue `r ∉ T_z` admits a vertex-disjoint family `ℳ`
of `> p / 48` triples `(x, y, z) ∈ S_z³` with `x, y, z` pairwise distinct and `x + y - z = r`. Use
it to obtain independent 3-term covering events for random lifts of a modular Sidon set. -/
lemma exists_disjoint_triples_of_modSidon (p : ℕ) (hp : 2 ≤ p)
    (S_z : Finset (ZMod (p ^ 2 - 1))) (hcard : S_z.card = p)
    (hsid : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    ∃ T_z : Finset (ZMod (p ^ 2 - 1)), S_z ⊆ T_z ∧ T_z.card ≤ 7 * p ∧
      ∀ r : ZMod (p ^ 2 - 1), r ∉ T_z →
        ∃ ℳ : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)),
          p < 48 * ℳ.card ∧
          TriplesDisjoint ℳ ∧
          ∀ t ∈ ℳ, t.1 ∈ S_z ∧ t.2.1 ∈ S_z ∧ t.2.2 ∈ S_z ∧
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            t.1 + t.2.1 - t.2.2 = r := by
  classical
  have hp2_ge : 4 ≤ p ^ 2 := by nlinarith
  have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
  have hdiff : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a ≠ b → a - b = c - d → a = c ∧ b = d := by
    intro a ha b hb c hc d hd hab heq
    have hsum : a + d = c + b := by linear_combination heq
    rcases hsid a ha d hd c hc b hb hsum with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h1 hab
  let D : Finset (ZMod (p ^ 2 - 1)) := S_z.offDiag.image (fun xy => xy.1 - xy.2)
  have hD_card : D.card = p * p - p := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.offDiag_card, hcard]
    · intro xy₁ h₁ xy₂ h₂ heq
      rcases Finset.mem_offDiag.mp h₁ with ⟨ha₁, hb₁, hne₁⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨ha₂, hb₂, _⟩
      obtain ⟨h1, h2⟩ := hdiff xy₁.1 ha₁ xy₁.2 hb₁ xy₂.1 ha₂ xy₂.2 hb₂ hne₁ heq
      exact Prod.ext h1 h2
  let R : Finset (ZMod (p ^ 2 - 1)) := Finset.univ \ D
  have hR_card : R.card = p - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hD_card]
    have hsq : p ^ 2 = p * p := sq p
    have hple : p ≤ p * p := by nlinarith
    omega
  let f₁ : ZMod (p ^ 2 - 1) → ℕ := fun r => (S_z.filter (fun x => r - x ∈ R)).card
  let T₁ : Finset (ZMod (p ^ 2 - 1)) := Finset.univ.filter (fun r => p ≤ 2 * f₁ r)
  have hsum_f₁ : ∑ r : ZMod (p ^ 2 - 1), f₁ r = p * (p - 1) := by
    have h1 : ∑ r : ZMod (p ^ 2 - 1), f₁ r =
        ∑ r : ZMod (p ^ 2 - 1), ∑ x ∈ S_z, if r - x ∈ R then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have hinner : ∀ x ∈ S_z,
        (∑ r : ZMod (p ^ 2 - 1), if r - x ∈ R then 1 else 0) = R.card := by
      intro x _
      rw [← Finset.card_filter]
      have heq : Finset.univ.filter (fun r : ZMod (p ^ 2 - 1) => r - x ∈ R) = R.image (· + x) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr
          exact ⟨r - x, hr, sub_add_cancel r x⟩
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
      rw [heq, Finset.card_image_of_injective _ (add_left_injective x)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard, hR_card]
  have hT₁_card : T₁.card ≤ 2 * p := by
    have hle : p * T₁.card ≤ p * (2 * p) := calc
      p * T₁.card = ∑ _r ∈ T₁, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ T₁, 2 * f₁ r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : ZMod (p ^ 2 - 1), 2 * f₁ r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * ∑ r : ZMod (p ^ 2 - 1), f₁ r := (Finset.mul_sum _ _ _).symm
      _ = 2 * (p * (p - 1)) := by rw [hsum_f₁]
      _ ≤ p * (2 * p) := by
        have hsub : p - 1 ≤ p := Nat.sub_le p 1
        nlinarith
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  let f₂ : ZMod (p ^ 2 - 1) → ℕ :=
    fun r => ((S_z ×ˢ S_z).filter (fun xz => 2 * xz.1 - xz.2 = r)).card
  let T₂ : Finset (ZMod (p ^ 2 - 1)) := Finset.univ.filter (fun r => p ≤ 4 * f₂ r)
  have hsum_f₂ : ∑ r : ZMod (p ^ 2 - 1), f₂ r = p * p := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun xz : ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) => 2 * xz.1 - xz.2)
      (s := S_z ×ˢ S_z) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [← hfib, Finset.card_product, hcard]
  have hT₂_card : T₂.card ≤ 4 * p := by
    have hle : p * T₂.card ≤ p * (4 * p) := calc
      p * T₂.card = ∑ _r ∈ T₂, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ T₂, 4 * f₂ r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : ZMod (p ^ 2 - 1), 4 * f₂ r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 4 * ∑ r : ZMod (p ^ 2 - 1), f₂ r := (Finset.mul_sum _ _ _).symm
      _ = 4 * (p * p) := by rw [hsum_f₂]
      _ = p * (4 * p) := by ring
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  let T_z : Finset (ZMod (p ^ 2 - 1)) := S_z ∪ T₁ ∪ T₂
  refine ⟨T_z, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · calc
      T_z.card ≤ (S_z ∪ T₁).card + T₂.card := Finset.card_union_le _ _
      _ ≤ S_z.card + T₁.card + T₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ p + 2 * p + 4 * p := by omega
      _ = 7 * p := by ring
  · intro r hr
    have hrS : r ∉ S_z := fun h => hr (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hrT₁ : r ∉ T₁ := fun h => hr (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hrT₂ : r ∉ T₂ := fun h => hr (Finset.mem_union_right _ h)
    have hf₁_lt : 2 * f₁ r < p := by
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrT₁
      exact hrT₁
    have hf₂_lt : 4 * f₂ r < p := by
      simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrT₂
      exact hrT₂
    let Tri : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      (S_z ×ˢ S_z ×ˢ S_z).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.1 + t.2.1 - t.2.2 = r
    let B : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      (S_z ×ˢ S_z).filter fun xz => 2 * xz.1 - xz.2 = r
    let A_D : Finset (ZMod (p ^ 2 - 1)) := S_z.filter fun x => r - x ∈ D
    have hAD_add : A_D.card + f₁ r = p := by
      have hR_iff : ∀ x, r - x ∈ R ↔ r - x ∉ D := fun x => by
        simp [R, Finset.mem_sdiff]
      have hf₁_eq : f₁ r = (S_z.filter fun x => ¬ (r - x ∈ D)).card := by
        simp only [f₁, hR_iff]
      rw [hf₁_eq, Finset.card_filter_add_card_filter_not, hcard]
    have hAD_sub : A_D ⊆ Tri.image Prod.fst ∪ B.image Prod.fst := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hrxD⟩
      rcases Finset.mem_image.mp hrxD with ⟨⟨y, z⟩, hyz, hyz_eq⟩
      rcases Finset.mem_offDiag.mp hyz with ⟨hyS, hzS, hyz_ne⟩
      have hxyz_eq : x + y - z = r := by linear_combination hyz_eq
      have hxz_ne : x ≠ z := by
        intro hxz
        subst hxz
        have hyr : y = r := by linear_combination hxyz_eq
        exact hrS (hyr ▸ hyS)
      by_cases hxy : x = y
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(x, z), ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hxS, hzS⟩, ?_⟩
        linear_combination hxyz_eq + hxy
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨(x, y, z), ?_, rfl⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hxS, hyS, hzS⟩, hxy, hxz_ne, hyz_ne, hxyz_eq⟩
    have hAD_le : A_D.card ≤ Tri.card + f₂ r := calc
      A_D.card ≤ (Tri.image Prod.fst ∪ B.image Prod.fst).card := Finset.card_le_card hAD_sub
      _ ≤ (Tri.image Prod.fst).card + (B.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ Tri.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Tri.card + f₂ r := rfl
    have hTri_gt : p < 4 * Tri.card := by omega
    let Tri_v : ZMod (p ^ 2 - 1) →
        Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      fun v => Tri.filter fun t => t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v
    have hTri_v_le : ∀ v : ZMod (p ^ 2 - 1), (Tri_v v).card ≤ 4 := by
      intro v
      let C₁ := Tri.filter fun t => t.1 = v
      let C₂ := Tri.filter fun t => t.2.1 = v
      let C₃ := Tri.filter fun t => t.2.2 = v
      have hC₁ : C₁.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁T, ht₁v⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂T, ht₂v⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₁T ht₂T
        rcases ht₁T with ⟨⟨_, hy₁, hz₁⟩, _, _, hyz₁, heq₁⟩
        rcases ht₂T with ⟨⟨_, hy₂, hz₂⟩, _, _, _, heq₂⟩
        have hsub_eq : t₁.2.1 - t₁.2.2 = t₂.2.1 - t₂.2.2 := by
          linear_combination heq₁ - heq₂ - ht₁v + ht₂v
        obtain ⟨h1, h2⟩ := hdiff t₁.2.1 hy₁ t₁.2.2 hz₁ t₂.2.1 hy₂ t₂.2.2 hz₂ hyz₁ hsub_eq
        exact Prod.ext (ht₁v.trans ht₂v.symm) (Prod.ext h1 h2)
      have hC₂ : C₂.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁T, ht₁v⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂T, ht₂v⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₁T ht₂T
        rcases ht₁T with ⟨⟨hx₁, _, hz₁⟩, _, hxz₁, _, heq₁⟩
        rcases ht₂T with ⟨⟨hx₂, _, hz₂⟩, _, _, _, heq₂⟩
        have hsub_eq : t₁.1 - t₁.2.2 = t₂.1 - t₂.2.2 := by
          linear_combination heq₁ - heq₂ - ht₁v + ht₂v
        obtain ⟨h1, h2⟩ := hdiff t₁.1 hx₁ t₁.2.2 hz₁ t₂.1 hx₂ t₂.2.2 hz₂ hxz₁ hsub_eq
        exact Prod.ext h1 (Prod.ext (ht₁v.trans ht₂v.symm) h2)
      have hC₃ : C₃.card ≤ 2 := by
        by_cases hne : C₃.Nonempty
        · obtain ⟨t₀, ht₀⟩ := hne
          rcases Finset.mem_filter.mp ht₀ with ⟨ht₀T, ht₀v⟩
          simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₀T
          rcases ht₀T with ⟨⟨hx₀, hy₀, _⟩, _, _, _, heq₀⟩
          have hsub : C₃ ⊆ {(t₀.1, t₀.2.1, v), (t₀.2.1, t₀.1, v)} := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htT, htv⟩
            simp only [Tri, Finset.mem_filter, Finset.mem_product] at htT
            rcases htT with ⟨⟨hx, hy, _⟩, _, _, _, heq⟩
            have hsum_eq : t.1 + t.2.1 = t₀.1 + t₀.2.1 := by
              linear_combination heq - heq₀ + htv - ht₀v
            rcases hsid t.1 hx t.2.1 hy t₀.1 hx₀ t₀.2.1 hy₀ hsum_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              left
              exact Prod.ext h1 (Prod.ext h2 htv)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              right
              exact Prod.ext h1 (Prod.ext h2 htv)
          calc
            C₃.card ≤ ({(t₀.1, t₀.2.1, v), (t₀.2.1, t₀.1, v)} : Finset _).card :=
              Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le 2
      have hsub_v : Tri_v v ⊆ C₁ ∪ C₂ ∪ C₃ := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, h1 | h2 | h3⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htT, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, h3⟩)
      calc
        (Tri_v v).card ≤ (C₁ ∪ C₂ ∪ C₃).card := Finset.card_le_card hsub_v
        _ ≤ (C₁ ∪ C₂).card + C₃.card := Finset.card_union_le _ _
        _ ≤ C₁.card + C₂.card + C₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + 1 + 2 := by omega
        _ = 4 := rfl
    let ℱ : Finset (Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1))) :=
      Tri.powerset.filter TriplesDisjoint
    have h_empty : ∅ ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, fun t₁ ht₁ => absurd ht₁ (Finset.notMem_empty _)⟩
    obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, h_empty⟩
    simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hℳ_mem
    rcases hℳ_mem with ⟨hℳ_sub, hℳ_disj⟩
    have hTri_cover : Tri ⊆ ℳ.biUnion fun m => Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2 := by
      intro t ht
      by_contra hnot
      have hdisj_all : ∀ m ∈ ℳ,
          Disjoint ({t.1, t.2.1, t.2.2} : Finset _) {m.1, m.2.1, m.2.2} := by
        intro m hm
        rw [Finset.disjoint_left]
        intro v hvt hvm
        apply hnot
        refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
        have ht_in : t ∈ Tri_v v := by
          refine Finset.mem_filter.mpr ⟨ht, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
        rcases hvm with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht_in)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ht_in)
        · exact Finset.mem_union_right _ ht_in
      have ht_not_mem : t ∉ ℳ := by
        intro htℳ
        have hd := hdisj_all t htℳ
        exact (Finset.disjoint_left.mp hd) (by simp : t.1 ∈ _) (by simp)
      have hins_mem : insert t ℳ ∈ ℱ := by
        simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨ht, hℳ_sub⟩, ?_⟩
        intro t₁ ht₁ t₂ ht₂ hne
        rcases Finset.mem_insert.mp ht₁ with rfl | ht₁'
        · rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
          · exact absurd rfl hne
          · exact hdisj_all t₂ ht₂'
        · rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
          · exact (hdisj_all t₁ ht₁').symm
          · exact hℳ_disj t₁ ht₁' t₂ ht₂' hne
      have hle : (insert t ℳ).card ≤ ℳ.card := hℳ_max (insert t ℳ) hins_mem
      have hlt : ℳ.card < (insert t ℳ).card := Finset.card_lt_card (Finset.ssubset_insert ht_not_mem)
      omega
    have hTri_le : Tri.card ≤ 12 * ℳ.card := calc
      Tri.card ≤ (ℳ.biUnion fun m => Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card :=
        Finset.card_le_card hTri_cover
      _ ≤ ∑ m ∈ ℳ, (Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ ℳ, 12 := Finset.sum_le_sum fun m _ => calc
          (Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card
            ≤ (Tri_v m.1 ∪ Tri_v m.2.1).card + (Tri_v m.2.2).card := Finset.card_union_le _ _
          _ ≤ (Tri_v m.1).card + (Tri_v m.2.1).card + (Tri_v m.2.2).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 4 + 4 + 4 := by
              have h1 := hTri_v_le m.1
              have h2 := hTri_v_le m.2.1
              have h3 := hTri_v_le m.2.2
              omega
          _ = 12 := rfl
      _ = 12 * ℳ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨ℳ, by omega, hℳ_disj, ?_⟩
    intro t ht
    have htT := hℳ_sub ht
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at htT
    rcases htT with ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Vertex-disjoint modular triples lifted back to `S₁ ⊆ [1, p² - 1]`.** Combines
`exists_modSidon_Icc_card_prime` and `exists_disjoint_triples_of_modSidon`: for every prime `p`,
there exist a modular Sidon set `S₁ ⊆ [1, p² - 1]` of size `p` and a bad residue set
`T_z ⊆ ZMod (p² - 1)` of size `≤ 7 * p` containing the residues of `S₁` such that every `r ∉ T_z`
has `> p / 48` vertex-disjoint triples `(x, y, z) ∈ S₁³` of distinct naturals satisfying
`(x : ZMod (p² - 1)) + y - z = r`. Use it directly as the input to a Ruzsa-style probabilistic lift
on `[1, N]`. -/
lemma exists_disjoint_triples_nat (p : ℕ) [Fact p.Prime] :
    ∃ (S₁ : Finset ℕ) (T_z : Finset (ZMod (p ^ 2 - 1))),
      S₁ ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ S₁.card = p ∧
      (∀ s ∈ S₁, (s : ZMod (p ^ 2 - 1)) ∈ T_z) ∧ T_z.card ≤ 7 * p ∧
      (∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
        ((a : ZMod (p ^ 2 - 1)) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      ∀ r : ZMod (p ^ 2 - 1), r ∉ T_z →
        ∃ ℳ : Finset (ℕ × ℕ × ℕ),
          p < 48 * ℳ.card ∧
          TriplesDisjoint ℳ ∧
          ∀ t ∈ ℳ, t.1 ∈ S₁ ∧ t.2.1 ∈ S₁ ∧ t.2.2 ∈ S₁ ∧
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            ((t.1 : ZMod (p ^ 2 - 1)) + t.2.1 - t.2.2 = r) := by
  classical
  obtain ⟨S₁, hS₁sub, hS₁card, hS₁inj, hS₁sid⟩ := exists_modSidon_Icc_card_prime p
  let S_z : Finset (ZMod (p ^ 2 - 1)) := S₁.image (Nat.cast : ℕ → ZMod (p ^ 2 - 1))
  have hSz_card : S_z.card = p := by
    rw [Finset.card_image_of_injOn hS₁inj, hS₁card]
  have hSz_sid : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd heq
    rcases Finset.mem_image.mp ha with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨sb, hsb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨sc, hsc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨sd, hsd, rfl⟩
    rcases hS₁sid sa hsa sb hsb sc hsc sd hsd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨T_z, hSzT, hTz_card, hTz_triples⟩ :=
    exists_disjoint_triples_of_modSidon p hp2 S_z hSz_card hSz_sid
  let inv : ZMod (p ^ 2 - 1) → ℕ :=
    fun z => if h : z ∈ S_z then (Finset.mem_image.mp h).choose else 0
  have hinv_mem : ∀ z ∈ S_z, inv z ∈ S₁ := by
    intro z hz
    simp only [inv, hz, ↓reduceDIte]
    exact (Finset.mem_image.mp hz).choose_spec.1
  have hinv_cast : ∀ z ∈ S_z, (inv z : ZMod (p ^ 2 - 1)) = z := by
    intro z hz
    simp only [inv, hz, ↓reduceDIte]
    exact (Finset.mem_image.mp hz).choose_spec.2
  refine ⟨S₁, T_z, hS₁sub, hS₁card, ?_, hTz_card, hS₁sid, ?_⟩
  · intro s hs
    exact hSzT (Finset.mem_image_of_mem _ hs)
  · intro r hr
    obtain ⟨ℳ_z, hℳz_card, hℳz_disj, hℳz_prop⟩ := hTz_triples r hr
    let lift : ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) → ℕ × ℕ × ℕ :=
      fun t => (inv t.1, inv t.2.1, inv t.2.2)
    let ℳ : Finset (ℕ × ℕ × ℕ) := ℳ_z.image lift
    have hℳ_card : ℳ.card = ℳ_z.card := by
      refine Finset.card_image_of_injOn ?_
      intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨h1₁, h2₁, h3₁, _⟩ := hℳz_prop t₁ ht₁
      obtain ⟨h1₂, h2₂, h3₂, _⟩ := hℳz_prop t₂ ht₂
      have hc1 : t₁.1 = t₂.1 := by
        rw [← hinv_cast t₁.1 h1₁, ← hinv_cast t₂.1 h1₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.1 : ZMod (p ^ 2 - 1))) heq
      have hc2 : t₁.2.1 = t₂.2.1 := by
        rw [← hinv_cast t₁.2.1 h2₁, ← hinv_cast t₂.2.1 h2₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.2.1 : ZMod (p ^ 2 - 1))) heq
      have hc3 : t₁.2.2 = t₂.2.2 := by
        rw [← hinv_cast t₁.2.2 h3₁, ← hinv_cast t₂.2.2 h3₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.2.2 : ZMod (p ^ 2 - 1))) heq
      exact Prod.ext hc1 (Prod.ext hc2 hc3)
    refine ⟨ℳ, by omega, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_image.mp hu₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨t₂, ht₂, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hne (congrArg lift h)
      have hdz := hℳz_disj t₁ ht₁ t₂ ht₂ ht_ne
      obtain ⟨h1₁, h2₁, h3₁, _⟩ := hℳz_prop t₁ ht₁
      obtain ⟨h1₂, h2₂, h3₂, _⟩ := hℳz_prop t₂ ht₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx₁z : (x : ZMod (p ^ 2 - 1)) ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset _) := by
        simp only [lift, Finset.mem_insert, Finset.mem_singleton] at hx₁ ⊢
        rcases hx₁ with rfl | rfl | rfl
        · exact Or.inl (hinv_cast _ h1₁)
        · exact Or.inr (Or.inl (hinv_cast _ h2₁))
        · exact Or.inr (Or.inr (hinv_cast _ h3₁))
      have hx₂z : (x : ZMod (p ^ 2 - 1)) ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset _) := by
        simp only [lift, Finset.mem_insert, Finset.mem_singleton] at hx₂ ⊢
        rcases hx₂ with rfl | rfl | rfl
        · exact Or.inl (hinv_cast _ h1₂)
        · exact Or.inr (Or.inl (hinv_cast _ h2₂))
        · exact Or.inr (Or.inr (hinv_cast _ h3₂))
      exact Finset.disjoint_left.mp hdz hx₁z hx₂z
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨tz, htz, rfl⟩
      obtain ⟨h1, h2, h3, hne12, hne13, hne23, heq⟩ := hℳz_prop tz htz
      refine ⟨hinv_mem _ h1, hinv_mem _ h2, hinv_mem _ h3, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hne12 (by rw [← hinv_cast _ h1, ← hinv_cast _ h2]; exact congrArg Nat.cast h)
      · intro h
        exact hne13 (by rw [← hinv_cast _ h1, ← hinv_cast _ h3]; exact congrArg Nat.cast h)
      · intro h
        exact hne23 (by rw [← hinv_cast _ h2, ← hinv_cast _ h3]; exact congrArg Nat.cast h)
      · simp only [lift, hinv_cast _ h1, hinv_cast _ h2, hinv_cast _ h3, heq]

/-- **Upper bound `|A ∩ [1, N]| / √N ≤ 3` for Sidon sets.** For any Sidon set `A ⊆ ℕ` and
`N ≥ 1`, `(A ∩ Set.Icc 1 N).ncard / Real.sqrt N ≤ 3`. Use it to supply
`Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop _` when applying
`sidon_liminf_ncard_div_sqrt_eq_zero` in `ℝ`. -/
theorem sidon_ncard_Icc_div_sqrt_le_three (A : Set ℕ) (hA : IsSidon A) (N : ℕ) (hN : 1 ≤ N) :
    ((A ∩ Set.Icc 1 N).ncard : ℝ) / Real.sqrt (N : ℝ) ≤ 3 := by
  rw [ncard_inter_Icc_eq_card_filter, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))]
  exact card_filter_Icc_le_three_sqrt A hA N

section
open scoped Classical

/-- **Shifted Lindström bound on an open interval `(a, a + m)`.** Any Sidon set `A ⊆ ℕ` has
at most `3 √m` elements in `(a, a + m)`. Use it to bound Sidon counts on shifted open intervals
without manually translating to `[1, m]`. -/
theorem sidon_card_Ioo_le_three_sqrt (A : Set ℕ) (hA : IsSidon A) (a m : ℕ) :
    (((Finset.Ioo a (a + m)).filter (· ∈ A)).card : ℝ) ≤ (3 : ℝ) * Real.sqrt m := by
  let A' : Set ℕ := {y : ℕ | y + a ∈ A}
  have hA' : IsSidon A' := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    have h := hA (i₁ + a) hi₁ (j₁ + a) hj₁ (i₂ + a) hi₂ (j₂ + a) hj₂ (by omega)
    omega
  have hcard : ((Finset.Ioo a (a + m)).filter (· ∈ A)).card ≤
      ((Finset.Icc 1 m).filter (· ∈ A')).card := by
    refine Finset.card_le_card_of_injOn (fun x => x - a) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc, A',
        Set.mem_ofPred_eq] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa [Nat.sub_add_cancel (le_of_lt hx.1.1)] using hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hx₁ hx₂
      dsimp only at heq
      omega
  exact le_trans (Nat.cast_le.mpr hcard) (card_filter_Icc_le_three_sqrt A' hA' m)

private lemma sidon_geom_block_sq_sum_le (A : Set ℕ) (hA : IsSidon A) (J : ℕ) :
    let m := 4 ^ J
    let B : Finset ℕ := (Finset.range (m * 4 ^ J + 1)).filter (· ∈ A)
    let b : ℕ → ℕ := fun j => (B.filter (fun a => m * 4 ^ j < a ∧ a + m ≤ m * 4 ^ (j + 1))).card
    ∑ j ∈ Finset.range J, ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) ≤ 15 * (m : ℝ) := by
  intro m B b
  have hm_pos_nat : 0 < m := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hB_sub : B ⊆ Finset.range (m * 4 ^ J + 1) := Finset.filter_subset _ _
  have hB_sid : IsSidon (B : Set ℕ) :=
    Set.IsSidon.subset hA fun x hx => by
      simp only [Finset.mem_coe, B, Finset.mem_filter] at hx
      exact hx.2
  have hB_card : (B.card : ℝ) ≤ 3 * (m : ℝ) + 1 := by
    have hsub : B ⊆ insert 0 ((Finset.Icc 1 (m * 4 ^ J)).filter (· ∈ A)) := by
      intro x hx
      simp only [B, Finset.mem_filter, Finset.mem_range] at hx
      rcases Nat.eq_zero_or_pos x with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.lt_succ_iff.mp hx.1⟩, hx.2⟩)
    have hle : B.card ≤ ((Finset.Icc 1 (m * 4 ^ J)).filter (· ∈ A)).card + 1 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have h3 := card_filter_Icc_le_three_sqrt A hA (m * 4 ^ J)
    have hsqrt : Real.sqrt ((m * 4 ^ J : ℕ) : ℝ) = (m : ℝ) := by
      have : ((m * 4 ^ J : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by simp [m]
      rw [this, Real.sqrt_mul_self (le_of_lt hm_pos)]
    rw [hsqrt] at h3
    have hle' : (B.card : ℝ) ≤ (((Finset.Icc 1 (m * 4 ^ J)).filter (· ∈ A)).card : ℝ) + 1 := by
      exact_mod_cast hle
    linarith
  have hstep : ∀ j ∈ Finset.range J,
      (m : ℝ) / 3 * ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) ≤
        ∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
          ((sidonWindow B m t).card : ℝ) ^ 2 := by
    intro j _
    have hwin := mul_card_filter_le_sum_card_sidonWindow B m (m * 4 ^ j) (m * 4 ^ (j + 1))
    have hwinR : (m : ℝ) * (b j : ℝ) ≤
        ∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
          ((sidonWindow B m t).card : ℝ) := by
      exact_mod_cast hwin
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)))
      (f := fun t => ((sidonWindow B m t).card : ℝ))
    have hcard : (Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1))).card = 3 * m * 4 ^ j := by
      rw [Nat.card_Ioc]
      have : m * 4 ^ (j + 1) = m * 4 ^ j + 3 * m * 4 ^ j := by ring
      omega
    have hsq : ((m : ℝ) * (b j : ℝ)) ^ 2 ≤
        ((3 * m * 4 ^ j : ℕ) : ℝ) *
          ∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
            ((sidonWindow B m t).card : ℝ) ^ 2 := by
      calc ((m : ℝ) * (b j : ℝ)) ^ 2
          ≤ (∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
              ((sidonWindow B m t).card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hwinR 2
        _ ≤ _ := by rw [← hcard]; exact hcs
    have hden_pos : (0 : ℝ) < 3 * (m : ℝ) * (4 : ℝ) ^ j := by positivity
    have hcast : ((3 * m * 4 ^ j : ℕ) : ℝ) = 3 * (m : ℝ) * (4 : ℝ) ^ j := by push_cast; ring
    rw [hcast] at hsq
    rw [show (m : ℝ) / 3 * ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) =
        ((m : ℝ) * (b j : ℝ)) ^ 2 / (3 * (m : ℝ) * (4 : ℝ) ^ j) by field_simp]
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hsum_blocks :
      ∑ j ∈ Finset.range J, ∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
        ((sidonWindow B m t).card : ℝ) ^ 2 ≤
        (B.card : ℝ) * (m : ℝ) + (m : ℝ) * (m : ℝ) := by
    have hnat_eq := sum_Ioc_geom_blocks
      (fun t => (sidonWindow B m t).card ^ 2) m 4 (by norm_num) J
    have hnat_sub :
        ∑ t ∈ Finset.Ioc m (m * 4 ^ J), (sidonWindow B m t).card ^ 2 ≤
          ∑ t ∈ Finset.range (m * 4 ^ J + m + 1), (sidonWindow B m t).card ^ 2 := by
      refine Finset.sum_le_sum_of_subset (fun t ht => ?_)
      simp only [Finset.mem_Ioc, Finset.mem_range] at ht ⊢
      omega
    have hnat_sq := sum_sq_card_sidonWindow B (m * 4 ^ J) m hB_sid hB_sub
    have hnat :
        ∑ j ∈ Finset.range J, ∑ t ∈ Finset.Ioc (m * 4 ^ j) (m * 4 ^ (j + 1)),
          (sidonWindow B m t).card ^ 2 ≤ B.card * m + m * m := by
      rw [hnat_eq]
      exact le_trans hnat_sub (le_trans hnat_sq (Nat.add_le_add_left (Nat.sub_le _ _) _))
    exact_mod_cast hnat
  have hcomb :
      (m : ℝ) / 3 * ∑ j ∈ Finset.range J, ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) ≤
        (B.card : ℝ) * (m : ℝ) + (m : ℝ) * (m : ℝ) := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum hstep) hsum_blocks
  have hrhs : (B.card : ℝ) * (m : ℝ) + (m : ℝ) * (m : ℝ) ≤ 5 * (m : ℝ) * (m : ℝ) := by
    nlinarith
  have hfinal : (m : ℝ) / 3 * ∑ j ∈ Finset.range J, ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) ≤
      (m : ℝ) / 3 * (15 * (m : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- **Erdős–Sárközy–Sós `√(N / log N)` bound infinitely often.** Every Sidon set `A ⊆ ℕ`
satisfies `|A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) ≤ 20` for arbitrarily large `N ≥ N₀`.
Use it to deduce `liminf_{N → ∞} |A ∩ [0, N)| · N^(-1/2) · (log N)^(1/2) < ∞` or
`O(√(N / log N))` upper bounds along a subsequence of `N`. -/
theorem sidon_exists_small_ratio (A : Set ℕ) (hA : IsSidon A) (N₀ : ℕ) :
    ∃ N ≥ N₀,
      ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) * Real.log (N : ℝ) ^ (1 / 2 : ℝ) ≤ 20 := by
  by_contra hcon
  push Not at hcon
  set J : ℕ := max 100 N₀
  have hJ100 : 100 ≤ J := le_max_left 100 N₀
  have hJN₀ : N₀ ≤ J := le_max_right 100 N₀
  have hJ1 : 1 ≤ J := by omega
  set m : ℕ := 4 ^ J
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have h2J_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hm_sq : (m : ℝ) = ((2 : ℝ) ^ J) ^ 2 := by
    simp only [m]
    push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 J]
  have hsqrt_m : Real.sqrt (m : ℝ) = (2 : ℝ) ^ J := by
    rw [hm_sq, Real.sqrt_sq (le_of_lt h2J_pos)]
  have hN₀_le_m : N₀ ≤ m := by
    have hlt : J < 4 ^ J := Nat.lt_pow_self (by norm_num : 1 < 4)
    omega
  set B : Finset ℕ := (Finset.range (m * 4 ^ J + 1)).filter (· ∈ A)
  set b : ℕ → ℕ := fun j => (B.filter (fun a => m * 4 ^ j < a ∧ a + m ≤ m * 4 ^ (j + 1))).card
  set x : ℕ → ℕ := fun j => m * 4 ^ j
  set c : ℕ → ℝ := fun j => ((A ∩ Set.Iio (x j)).ncard : ℝ)
  have hncard_eq : ∀ N : ℕ, (A ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ A)).card := by
    intro N
    have hset : A ∩ Set.Iio N = (((Finset.range N).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
      ext a
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset]
  -- Step 1: Bulk count vs increment `c (j + 1) - c j`.
  have hc_step : ∀ j ∈ Finset.range J, c (j + 1) - c j ≤ (b j : ℝ) + 4 * (2 : ℝ) ^ J := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hxj_le : x j ≤ x (j + 1) := by
      simp only [x]
      exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hm_le_x : m ≤ x (j + 1) := by
      simp only [x]
      exact Nat.le_mul_of_pos_right m (by positivity)
    have hxj1_le_xJ : x (j + 1) ≤ m * 4 ^ J := by
      simp only [x]
      exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by norm_num) hjlt)
    have hpart : ((Finset.range (x (j + 1))).filter (· ∈ A)).card ≤
        ((Finset.range (x j)).filter (· ∈ A)).card +
          ((Finset.Ico (x j) (x (j + 1))).filter (· ∈ A)).card := by
      have hsub : (Finset.range (x (j + 1))).filter (· ∈ A) ⊆
          (Finset.range (x j)).filter (· ∈ A) ∪ (Finset.Ico (x j) (x (j + 1))).filter (· ∈ A) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at ha ⊢
        by_cases hlt : a < x j
        · exact Or.inl ⟨hlt, ha.2⟩
        · exact Or.inr ⟨⟨Nat.le_of_not_lt hlt, ha.1⟩, ha.2⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hico : ((Finset.Ico (x j) (x (j + 1))).filter (· ∈ A)).card ≤
        b j + ((Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A)).card + 1 := by
      have hsub : (Finset.Ico (x j) (x (j + 1))).filter (· ∈ A) ⊆
          insert (x j) (B.filter (fun a => m * 4 ^ j < a ∧ a + m ≤ m * 4 ^ (j + 1)) ∪
            (Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha
        rcases eq_or_lt_of_le ha.1.1 with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hbulk : a + m ≤ x (j + 1)
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hlt, hbulk⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha.2⟩
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ha.1.2⟩, ha.2⟩)
            omega
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le (x j)
        (B.filter (fun a => m * 4 ^ j < a ∧ a + m ≤ m * 4 ^ (j + 1)) ∪
          (Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A))
      have h3 := Finset.card_union_le
        (B.filter (fun a => m * 4 ^ j < a ∧ a + m ≤ m * 4 ^ (j + 1)))
        ((Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A))
      exact le_trans h1 (le_trans h2 (Nat.add_le_add_right h3 1))
    have htail : (((Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A)).card : ℝ) ≤
        3 * (2 : ℝ) ^ J := by
      have h := sidon_card_Ioo_le_three_sqrt A hA (x (j + 1) - m) m
      rw [Nat.sub_add_cancel hm_le_x, hsqrt_m] at h
      exact h
    have hnat_comb : ((Finset.range (x (j + 1))).filter (· ∈ A)).card ≤
        ((Finset.range (x j)).filter (· ∈ A)).card + b j +
          ((Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A)).card + 1 := by omega
    have hR : c (j + 1) ≤ c j + (b j : ℝ) +
        (((Finset.Ioo (x (j + 1) - m) (x (j + 1))).filter (· ∈ A)).card : ℝ) + 1 := by
      simp only [c, hncard_eq]
      exact_mod_cast hnat_comb
    linarith
  -- Step 2: Bound `c 0 ≤ 4 * 2 ^ J`.
  have hc0 : c 0 ≤ 4 * (2 : ℝ) ^ J := by
    have hsub : (Finset.range (x 0)).filter (· ∈ A) ⊆
        insert 0 ((Finset.Icc 1 m).filter (· ∈ A)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, x, pow_zero, mul_one] at ha
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpos, le_of_lt ha.1⟩, ha.2⟩)
    have hle : ((Finset.range (x 0)).filter (· ∈ A)).card ≤
        ((Finset.Icc 1 m).filter (· ∈ A)).card + 1 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have h3 := card_filter_Icc_le_three_sqrt A hA m
    rw [hsqrt_m] at h3
    have hR : c 0 ≤ (((Finset.Icc 1 m).filter (· ∈ A)).card : ℝ) + 1 := by
      simp only [c, hncard_eq]
      exact_mod_cast hle
    linarith
  -- Step 3: Geometric weight sum `∑_{j < J} 1 / 2^j ≤ 2`.
  have hgeom : ∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
    have haux : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ j = 2 - 2 / (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [haux]
    have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ J := by positivity
    linarith
  -- Step 4: Lower bound on `c j / 2 ^ j` for `1 ≤ j < J`.
  have hlog4 : Real.log 4 ≤ 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul he1 (le_of_lt he1) (by norm_num) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have := Real.log_lt_log (by norm_num) he2
    rw [Real.log_exp] at this
    exact le_of_lt this
  have hc_lb : ∀ j ∈ Finset.Ico 1 J, 10 * (2 : ℝ) ^ J / Real.sqrt (J : ℝ) ≤ c j / (2 : ℝ) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjlt : j < J := (Finset.mem_Ico.mp hj).2
    have hxj_ge : N₀ ≤ x j := le_trans hN₀_le_m (Nat.le_mul_of_pos_right m (by positivity))
    have hlt := hcon (x j) hxj_ge
    have hxj_eq : (x j : ℝ) = ((2 : ℝ) ^ (J + j)) ^ 2 := by
      simp only [x, m]
      push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring
    have hxj_pos : (0 : ℝ) < (x j : ℝ) := by rw [hxj_eq]; positivity
    have hxj_rpow : (x j : ℝ) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (J + j))⁻¹ := by
      rw [hxj_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (J + j)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    have hxj_le : (x j : ℝ) ≤ (4 : ℝ) ^ (2 * J) := by
      have hnat : x j ≤ 4 ^ (2 * J) := by
        simp only [x, m]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hlog_le : Real.log (x j : ℝ) ≤ 4 * (J : ℝ) := by
      calc Real.log (x j : ℝ)
          ≤ Real.log ((4 : ℝ) ^ (2 * J)) := Real.log_le_log hxj_pos hxj_le
        _ = ((2 * J : ℕ) : ℝ) * Real.log 4 := Real.log_pow 4 (2 * J)
        _ = 2 * (J : ℝ) * Real.log 4 := by push_cast; ring
        _ ≤ 2 * (J : ℝ) * 2 := by nlinarith
        _ = 4 * (J : ℝ) := by ring
    have hlog_rpow_le : Real.log (x j : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt (J : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (Real.log (x j : ℝ))
          ≤ Real.sqrt (4 * (J : ℝ)) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 4 * Real.sqrt (J : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (J : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc_nonneg : 0 ≤ c j := Nat.cast_nonneg _
    have h20 : 20 ≤ c j * ((2 : ℝ) ^ (J + j))⁻¹ * (2 * Real.sqrt (J : ℝ)) := by
      have h1 : c j * (x j : ℝ) ^ (-1 / 2 : ℝ) * Real.log (x j : ℝ) ^ (1 / 2 : ℝ) ≤
          c j * ((2 : ℝ) ^ (J + j))⁻¹ * (2 * Real.sqrt (J : ℝ)) := by
        rw [hxj_rpow]
        exact mul_le_mul_of_nonneg_left hlog_rpow_le (by positivity)
      linarith
    have hsqrtJ_pos : (0 : ℝ) < Real.sqrt (J : ℝ) := by positivity
    rw [div_le_div_iff₀ hsqrtJ_pos (by positivity)]
    have hpow_add : (2 : ℝ) ^ (J + j) = (2 : ℝ) ^ J * (2 : ℝ) ^ j := pow_add 2 J j
    rw [hpow_add, mul_inv] at h20
    have hmul : 20 * ((2 : ℝ) ^ J * (2 : ℝ) ^ j) ≤ c j * (2 * Real.sqrt (J : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h20 (show (0 : ℝ) ≤ (2 : ℝ) ^ J * (2 : ℝ) ^ j by positivity)
      have hsimp : c j * (((2 : ℝ) ^ J)⁻¹ * ((2 : ℝ) ^ j)⁻¹) * (2 * Real.sqrt (J : ℝ)) *
          ((2 : ℝ) ^ J * (2 : ℝ) ^ j) = c j * (2 * Real.sqrt (J : ℝ)) := by
        field_simp
      linarith
    nlinarith
  -- Step 5: Combine Abel summation with `hc_step` and `hc_lb`.
  have hsum_b_lb : 8 * Real.sqrt (J : ℝ) * (2 : ℝ) ^ J ≤
      ∑ j ∈ Finset.range J, (b j : ℝ) / (2 : ℝ) ^ j := by
    have habel := abel_sum_pow_two_inv c J
    have hstep_div :
        ∑ j ∈ Finset.range J, (c (j + 1) - c j) / (2 : ℝ) ^ j ≤
          ∑ j ∈ Finset.range J, ((b j : ℝ) / (2 : ℝ) ^ j + 4 * (2 : ℝ) ^ J * ((1 : ℝ) / (2 : ℝ) ^ j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h := hc_step j hj
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have := div_le_div_of_nonneg_right h (le_of_lt hpos)
      calc (c (j + 1) - c j) / (2 : ℝ) ^ j
          ≤ ((b j : ℝ) + 4 * (2 : ℝ) ^ J) / (2 : ℝ) ^ j := this
        _ = (b j : ℝ) / (2 : ℝ) ^ j + 4 * (2 : ℝ) ^ J * ((1 : ℝ) / (2 : ℝ) ^ j) := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, habel] at hstep_div
    have hsum_ico :
        ((J - 1 : ℕ) : ℝ) * (10 * (2 : ℝ) ^ J / Real.sqrt (J : ℝ)) ≤
          ∑ j ∈ Finset.Ico 1 J, c j / (2 : ℝ) ^ j := by
      have := Finset.sum_le_sum hc_lb
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      exact this
    have hcJ_nonneg : 0 ≤ c J / (2 : ℝ) ^ (J - 1) := by positivity
    have hJ_real : (100 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ100
    have hsqrtJ_ge10 : (10 : ℝ) ≤ Real.sqrt (J : ℝ) := by
      rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrtJ_pos : (0 : ℝ) < Real.sqrt (J : ℝ) := by linarith
    have hJ_sub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := Nat.cast_sub hJ1
    have hmain_ge : 8 * Real.sqrt (J : ℝ) * (2 : ℝ) ^ J + 12 * (2 : ℝ) ^ J ≤
        ((J - 1 : ℕ) : ℝ) * (10 * (2 : ℝ) ^ J / Real.sqrt (J : ℝ)) := by
      rw [hJ_sub, mul_div_assoc', le_div_iff₀ hsqrtJ_pos]
      have hsq : Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) = (J : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have h1 : 8 * Real.sqrt (J : ℝ) * (2 : ℝ) ^ J * Real.sqrt (J : ℝ) =
          8 * (J : ℝ) * (2 : ℝ) ^ J := by nlinarith [hsq]
      have h2 : 12 * Real.sqrt (J : ℝ) ≤ 2 * (J : ℝ) - 10 := by nlinarith [hsq]
      nlinarith [h2J_pos]
    nlinarith [hgeom, hc0, hcJ_nonneg, hsum_ico, hstep_div, hmain_ge]
  -- Step 6: Cauchy–Schwarz contradiction with `sidon_geom_block_sq_sum_le`.
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun j => (b j : ℝ) / (2 : ℝ) ^ j)
  rw [Finset.card_range] at hcs
  have hsq_eq : ∑ j ∈ Finset.range J, ((b j : ℝ) / (2 : ℝ) ^ j) ^ 2 =
      ∑ j ∈ Finset.range J, ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  rw [hsq_eq] at hcs
  have hquad := sidon_geom_block_sq_sum_le A hA J
  have hlhs_sq : (8 * Real.sqrt (J : ℝ) * (2 : ℝ) ^ J) ^ 2 ≤
      (∑ j ∈ Finset.range J, (b j : ℝ) / (2 : ℝ) ^ j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_b_lb 2
  have hlhs_val : (8 * Real.sqrt (J : ℝ) * (2 : ℝ) ^ J) ^ 2 = 64 * (J : ℝ) * (m : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hm_sq]
    ring
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have h15 : (J : ℝ) * ∑ j ∈ Finset.range J, ((b j : ℝ) ^ 2 / (4 : ℝ) ^ j) ≤
      15 * (J : ℝ) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hquad (le_of_lt hJ_pos)
    linarith
  nlinarith [hlhs_val, hlhs_sq, hcs, h15, hm_pos, hJ_pos]

end

/-- **Shifted Lindström bound on `(m, m + x]`.** Any Sidon set `A ⊆ ℕ` has at most
`√x + x^(1/4) + 1` elements in `Set.Ioc m (m + x)`. Use it to get the sharp Lindström
`√x + O(x^{1/4})` upper bound on a shifted half-open interval `(m, m + x]` (as `Set.ncard`)
when a coarse `3 √x` bound (such as `sidon_card_Ioo_le_three_sqrt`) is too weak. -/
theorem sidon_card_Ioc_le {A : Set ℕ} (hA : IsSidon A) (m x : ℕ) :
    ((A ∩ Set.Ioc m (m + x)).ncard : ℝ) ≤ √(x : ℝ) + (x : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  have hfin : (A ∩ Set.Ioc m (m + x)).Finite := (Set.finite_Ioc m (m + x)).inter_of_right A
  let S : Finset ℕ := hfin.toFinset
  have hS_mem : ∀ a, a ∈ S ↔ a ∈ A ∧ m < a ∧ a ≤ m + x := by
    intro a
    simp [S, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Ioc]
  have hS_sidon : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd
    rw [Finset.mem_coe, hS_mem] at ha hb hc hd
    exact hA a ha.1 b hb.1 c hc.1 d hd.1
  let T : Finset ℕ := S.image (· - m)
  have hT_sidon : IsSidon (T : Set ℕ) :=
    isSidon_image_sub S m hS_sidon fun a ha => by
      rw [hS_mem] at ha
      omega
  have hT_sub : T ⊆ Finset.Icc 1 x := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [hS_mem] at ha
    rw [Finset.mem_Icc]
    omega
  have hcard : (A ∩ Set.Ioc m (m + x)).ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    change S.card = T.card
    symm
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rw [Finset.mem_coe, hS_mem] at ha hb
    omega
  rw [hcard]
  exact sidon_card_le_sqrt_add_rpow_add_one T x hT_sidon hT_sub

open scoped Classical in
/-- **Counting Sidon subsets of `{1, …, N}` from a modular Sidon set.** Given a modular Sidon
set `S₁ ⊆ {1, …, M}` (injecting into `ZMod M`) and `k * M ≤ N`, choosing at most one lift
`s + r * M` (`0 ≤ r < k`) per element `s ∈ S₁` produces `(k + 1) ^ S₁.card` distinct Sidon
subsets of `{1, …, N}`. Use it to turn any modular Sidon set into an exponential lower bound on
the total number of Sidon subsets of `{1, …, N}`. -/
theorem card_sidon_subsets_ge_of_modSidon {M k N : ℕ} (hkM : k * M ≤ N)
    (S₁ : Finset ℕ) (hS₁_sub : S₁ ⊆ Finset.Icc 1 M)
    (hS₁_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S₁ : Set ℕ))
    (hS₁_sidon : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      (a : ZMod M) + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    (k + 1) ^ S₁.card ≤
      ((Finset.Icc 1 N).powerset.filter (fun (A : Finset ℕ) => IsSidon (A : Set ℕ))).card := by
  by_cases hS₁_empty : S₁ = ∅
  · subst hS₁_empty
    simp only [Finset.card_empty, pow_zero]
    refine Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro _ ha
    simp at ha
  obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS₁_empty
  have hM : 0 < M := by
    have := Finset.mem_Icc.mp (hS₁_sub hs₀)
    omega
  let sidonSubsets : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun (A : Finset ℕ) => IsSidon (A : Set ℕ))
  let lift : (S₁ → Option (Fin k)) → Finset ℕ := fun f =>
    S₁.attach.biUnion (fun s => match f s with
      | none => ∅
      | some r => {s.1 + r.1 * M})
  have hmem : ∀ f, lift f ∈ sidonSubsets := by
    intro f
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨a, ha, hxa⟩
      cases hf : f ⟨a, ha⟩ with
      | none => simp [hf] at hxa
      | some r =>
        simp only [hf, Finset.mem_singleton] at hxa
        subst hxa
        have ha_mem := Finset.mem_Icc.mp (hS₁_sub ha)
        have hr : r.1 + 1 ≤ k := r.2
        have hle : a + r.1 * M ≤ N := by
          calc a + r.1 * M ≤ M + r.1 * M := by linarith [ha_mem.2]
            _ = (r.1 + 1) * M := by ring
            _ ≤ k * M := Nat.mul_le_mul_right M hr
            _ ≤ N := hkM
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    · let g : ℕ → ℕ := fun s =>
        if hs : s ∈ S₁ then match f ⟨s, hs⟩ with
          | none => 0
          | some r => r.1
        else 0
      have hsub_lift : lift f ⊆ S₁.image (fun s => s + M * g s) := by
        intro x hx
        simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx
        rcases hx with ⟨s, hs, hxs⟩
        cases hf : f ⟨s, hs⟩ with
        | none => simp [hf] at hxs
        | some r =>
          simp only [hf, Finset.mem_singleton] at hxs
          refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
          simp only [g, hs, ↓reduceDIte, hf]
          rw [Nat.mul_comm, hxs]
      exact isSidon_mono hsub_lift (isSidon_image_add_mul_of_modSidon hS₁_sidon g)
  have hinj : Function.Injective (fun f : S₁ → Option (Fin k) =>
      (⟨lift f, hmem f⟩ : sidonSubsets)) := by
    have hsome : ∀ (f g : S₁ → Option (Fin k)), lift f = lift g →
        ∀ s (r : Fin k), f s = some r → g s = some r := by
      intro f g hfg ⟨s, hs⟩ r hfs
      have hmem_lift : s + r.1 * M ∈ lift g := by
        rw [← hfg]
        simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨s, hs, by simp [hfs]⟩
      simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hmem_lift
      rcases hmem_lift with ⟨t, ht, hmem_t⟩
      cases hgt : g ⟨t, ht⟩ with
      | none => simp [hgt] at hmem_t
      | some q =>
        simp only [hgt, Finset.mem_singleton] at hmem_t
        have hmod : (s : ZMod M) = (t : ZMod M) := by
          have hcast := congrArg (Nat.cast : ℕ → ZMod M) hmem_t
          simpa [ZMod.natCast_self] using hcast
        have hst : s = t := hS₁_inj hs ht hmod
        subst hst
        have hrq_mul : r.1 * M = q.1 * M := by omega
        have hrq : r = q := Fin.ext (Nat.eq_of_mul_eq_mul_right hM hrq_mul)
        simpa [hrq] using hgt
    intro f g hfg
    have hfg' : lift f = lift g := congrArg Subtype.val hfg
    funext s
    cases hf : f s with
    | none =>
      cases hg : g s with
      | none => rfl
      | some q => exact absurd (hsome g f hfg'.symm s q hg) (by simp [hf])
    | some r => exact (hsome f g hfg' s r hf).symm
  calc (k + 1) ^ S₁.card
      = Fintype.card (S₁ → Option (Fin k)) := by
          simp [Fintype.card_option, Fintype.card_fin]
    _ ≤ Fintype.card sidonSubsets := Fintype.card_le_of_injective _ hinj
    _ = sidonSubsets.card := Fintype.card_coe _

open scoped Classical in
/-- **Counting Sidon subsets of `{1, …, N}` from Bose–Chowla.** For any prime `p` and integers
`k, N` with `k * (p ^ 2 - 1) ≤ N`, there are at least `(k + 1) ^ p` Sidon subsets of `{1, …, N}`
(combining `card_sidon_subsets_ge_of_modSidon` with `exists_modSidon_Icc_card_prime`). Use it
for exponential lower bounds on the total number of Sidon subsets of `{1, …, N}` (e.g., `k = 4`
gives `5 ^ p`). -/
theorem card_sidon_subsets_ge_of_prime {p k N : ℕ} (hp : Nat.Prime p)
    (hN : k * (p ^ 2 - 1) ≤ N) :
    (k + 1) ^ p ≤
      ((Finset.Icc 1 N).powerset.filter (fun (A : Finset ℕ) => IsSidon (A : Set ℕ))).card := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨S₁, hsub, hcard, hinj, hsidon⟩ := exists_modSidon_Icc_card_prime p
  simpa [hcard] using card_sidon_subsets_ge_of_modSidon hN S₁ hsub hinj hsidon

end AquiferMemo
