/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/43.lean, Apache-2.0),
`Erdos43.erdos_43.parts.ii`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos43-parts-ii.md).
-/
import FormalConjectures.ErdosProblems.«43»
import AquiferMemo.Sidon

/-
Proof sketch (a split Bose–Chowla set; Barreto's paper was not reachable, this is our own
construction). For an odd prime p let m = p² - 1, h = m / 2, k = (p - 1) / 2.
- Bose–Chowla: S ⊆ [0, m) with |S| = p, Sidon modulo m. Every rotation x ↦ (x + t) % m keeps it
  Sidon modulo m, hence Sidon in ℕ.
- Rotation count c(t) = #{a ∈ S : (a + t) % m < h} moves by at most 1 when t grows by 1, and
  c(0) + c(h) = p. So some t has c(t) = k (discrete intermediate values).
- R = rotated S. X = R ∩ [0, h) (k elements), Y ⊆ R ∩ [h, m) with k elements.
  A = X + 1, B = Y - (h - 1): both in [1, h], Sidon, and (A - A) ∩ (B - B) = {0} because a positive
  difference shared by X and Y gives x + y' = y + x' in the Sidon set R with x ≠ y.
- N = h ≤ p² / 2, f(N) ≤ (1 + δ)√N for large N (h(N) ~ √N, memo), so
  C(f(N), 2) ≤ (1 + δ)² p² / 4, while C(k, 2) + C(k, 2) = k(k - 1) = (p - 1)(p - 3) / 4.
  With c' = min c 1, |o(N)| ≤ c'/2 and δ = c'/8: k(k - 1) ≤ (1 - c'/4) p² / 4, false for p > 16 / c'.
-/

namespace Erdos43PartsIIDogfood

open Erdos43 AquiferMemo Finset Filter
open scoped Pointwise

theorem parts_ii :
    ¬ ∃ᵉ (c > 0), ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ N in Filter.atTop, ∀ (A B : Finset ℕ),
      A ⊆ Finset.Icc 1 N →
      B ⊆ Finset.Icc 1 N →
      IsSidon (A : Set ℕ) →
      IsSidon (B : Set ℕ) →
      A.card = B.card →
      (A - A) ∩ (B - B) = {0} →
      ((A.card.choose 2 + B.card.choose 2 : ℕ) : ℝ) ≤
        (1 - c + o N) * ((Erdos43.f N).choose 2 : ℝ) := by
  rintro ⟨c, hc, o, ho, hev⟩
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hc'c : c' ≤ c := min_le_left _ _
  have ho0 : Tendsto o atTop (nhds 0) := (Asymptotics.isLittleO_one_iff ℝ).1 ho
  have hN : Tendsto (fun p : ℕ => (p ^ 2 - 1) / 2) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨b + 3, fun p hp => ?_⟩
    have : 3 * p ≤ p ^ 2 := by nlinarith
    omega
  obtain ⟨P, hP⟩ := eventually_atTop.1 ((hN.eventually hev).and ((hN.eventually
    (eventually_maxSidonSubsetCard_Icc_le (show 0 < c' / 8 by positivity))).and ((hN.eventually
    (ho0.eventually (gt_mem_nhds (half_pos hc'0)))).and (eventually_ge_atTop (⌈16 / c'⌉₊ + 3)))))
  obtain ⟨p, hpP, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨hA, hf, hoN, hpbig⟩ := hP p hpP
  haveI := Fact.mk hp
  obtain ⟨A, B, hA1, hB1, hAS, hBS, hAc, hBc, hAB⟩ := exists_sidon_pair_disjoint_differences p (by omega)
  have key := hA A B hA1 hB1 hAS hBS (hAc.trans hBc.symm) hAB
  rw [hAc, hBc] at key
  -- the real inequality
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  set k := (p - 1) / 2 with hk
  set N := (p ^ 2 - 1) / 2 with hNdef
  set F := Erdos43.f N with hF
  have hk2 : 2 * k + 1 = p := by omega
  have hN2 : 2 * N ≤ p ^ 2 := by omega
  have hkR : (2 : ℝ) * k + 1 = p := by exact_mod_cast hk2
  have hNR : (2 : ℝ) * N ≤ (p : ℝ) ^ 2 := by exact_mod_cast hN2
  have hlhs : (((k.choose 2 + k.choose 2 : ℕ) : ℝ)) = k * (k - 1) := by
    push_cast; rw [Nat.cast_choose_two]; ring
  have hFc : ((F.choose 2 : ℕ) : ℝ) ≤ (F : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith [(Nat.cast_nonneg F : (0 : ℝ) ≤ F)]
  have hF0 : (0 : ℝ) ≤ ((F.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfac : 1 - c + o N ≤ 1 - c' / 2 := by linarith
  have hsqN : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hF2 : (F : ℝ) ^ 2 ≤ (1 + c' / 8) ^ 2 * N := by
    have h0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc (F : ℝ) ^ 2 ≤ ((1 + c' / 8) * √(N : ℝ)) ^ 2 := by gcongr
      _ = (1 + c' / 8) ^ 2 * N := by rw [mul_pow, hsqN]
  have hp16 : 16 / c' < p := by
    have := Nat.le_ceil (16 / c')
    have : ((⌈16 / c'⌉₊ + 3 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpbig
    push_cast at this; linarith
  have hcp : 16 < c' * p := by rwa [div_lt_iff₀ hc'0, mul_comm] at hp16
  have hpos : (0 : ℝ) ≤ 1 - c' / 2 := by linarith
  have hchain : (k : ℝ) * (k - 1) ≤ (1 - c' / 2) * ((1 + c' / 8) ^ 2 * ((p : ℝ) ^ 2 / 4)) := by
    calc (k : ℝ) * (k - 1) ≤ (1 - c + o N) * ((F.choose 2 : ℕ) : ℝ) := hlhs ▸ key
      _ ≤ (1 - c' / 2) * ((F.choose 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hfac hF0
      _ ≤ (1 - c' / 2) * ((F : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hFc hpos
      _ ≤ (1 - c' / 2) * ((1 + c' / 8) ^ 2 * N / 2) := by gcongr
      _ ≤ (1 - c' / 2) * ((1 + c' / 8) ^ 2 * ((p : ℝ) ^ 2 / 4)) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          have h8 : (0 : ℝ) ≤ (1 + c' / 8) ^ 2 := by positivity
          nlinarith
  have hcoef : (1 - c' / 2) * (1 + c' / 8) ^ 2 ≤ 1 - c' / 4 := by
    have e : (1 - c' / 2) * (1 + c' / 8) ^ 2 = 1 - c' / 4 - 7 * c' ^ 2 / 64 - c' ^ 3 / 128 := by ring
    rw [e]; linarith [pow_pos hc'0 2, pow_pos hc'0 3]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ 2 / 4 := by positivity
  have : (k : ℝ) * (k - 1) ≤ (1 - c' / 4) * ((p : ℝ) ^ 2 / 4) := by
    calc _ ≤ _ := hchain
      _ = ((1 - c' / 2) * (1 + c' / 8) ^ 2) * ((p : ℝ) ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hp0
  have hkp : (k : ℝ) = ((p : ℝ) - 1) / 2 := by linarith
  rw [hkp] at this
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  nlinarith

example : type_of% @Erdos43.erdos_43.parts.ii := parts_ii

end Erdos43PartsIIDogfood
