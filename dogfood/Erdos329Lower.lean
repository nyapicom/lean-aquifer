import FormalConjectures.ErdosProblems.«329»
import AquiferMemo.Sidon

/-!
Erdős 329 `variants.lower_bound`: there is a Sidon set `A ⊆ ℕ` with
`limsup |A ∩ [1, N]| / √N ≥ 1/2`.

次: Finish（メモ移動・`verify`・記録・開発計画）

Proof sketch (blocks at growing scales, from the memo `AquiferMemo.Sidon`):
1. Step. Given a finite Sidon set `A ⊆ [1, M]`, take a prime `p ≥ 7M + 7` and the Bose–Chowla set
   `S ⊆ [0, m)`, `m = p² - 1`, `|S| = p` (`exists_sidon_card_prime`). Shift it to `B = S + m ⊆ [m, 2m)`
   (`isSidon_image_add`). Drop the elements below `m + M` and every `b` with some `b' ∈ B`,
   `b < b' ≤ b + M`: at most `M` of each (an interval of length `M`; distinct differences in a Sidon
   set). The rest `B'` has `≥ p - 2M` elements and `A ∪ B'` is Sidon:
   two `B'`-elements against two `A`-elements differ by `< M` (dropped) or are too large; one or
   three `B'`-elements are impossible by size (`b ≥ m > 2M`, `b₁ + b₂ ≥ 2m + 2M > b₃ + a`).
   With `M' = 2m`: `√M' / 2 ≤ p - 2M ≤ |A ∪ B'|` since `(p² - 1)/2 ≤ (p - 2M)²` for `p ≥ 7M`.
2. Iterate the step: `A₀ = ∅ ⊆ A₁ ⊆ …`, `Aₖ ⊆ [1, Mₖ]`, `Mₖ` strictly increasing, `√Mₖ / 2 ≤ |Aₖ|`.
3. `A = ⋃ Aₖ` is Sidon (any four elements lie in one `Aₖ`), and `|A ∩ [1, Mₖ]| ≥ |Aₖ|`.
4. The ratios are bounded by `3 ≤ 6` (`sidon_card_le_sqrt_add_rpow_add_one`), so the limsup is a real
   limsup and is `≥ 1/2` since the ratio is `≥ 1/2` at every `Mₖ` (`k ≥ 1`).
-/

open Filter

namespace Erdos329Lower

/-- In a Sidon set of naturals, the elements `b` that have another element `b'` with
`b < b' ≤ b + M` are at most `M` (each gives a different difference `b' - b ∈ [1, M]`). -/
lemma card_close_le (B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) (M : ℕ) :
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

/-- A finite set of naturals inside `[c, c + M)` has at most `M` elements. -/
lemma card_filter_lt_add_le (B : Finset ℕ) (c M : ℕ) (hB : ∀ b ∈ B, c ≤ b) :
    (B.filter fun b => b < c + M).card ≤ M := by
  calc (B.filter fun b => b < c + M).card
      ≤ (Finset.Ico c (c + M)).card := by
        refine Finset.card_le_card fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢
        exact ⟨hB b hb.1, hb.2⟩
    _ = M := by simp

/-- The union of a Sidon set `A ⊆ [1, M]` with a Sidon set `B'` whose elements are at least
`m + M` (`m > 2M`), below `2m`, and pairwise more than `M` apart, is Sidon. -/
lemma isSidon_union_far (A B : Finset ℕ) (M m : ℕ) (hA : IsSidon (A : Set ℕ))
    (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) (hB : IsSidon (B : Set ℕ)) (hm : 2 * M < m)
    (hBlo : ∀ b ∈ B, m + M ≤ b) (hBhi : ∀ b ∈ B, b < 2 * m)
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b < b' → b + M < b') :
    IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) := by
  rw [Set.isSidon_iff_le] at hA hB ⊢
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha₁ hb₁ ha₂ hb₂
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

/-- The arithmetic of the step: for `p ≥ 7M`, `√(2(p² - 1)) / 2 ≤ p - 2M`. -/
lemma sqrt_two_mul_le (p M : ℕ) (hp : 7 * M ≤ p) :
    √((2 * (p ^ 2 - 1) : ℕ) : ℝ) / 2 ≤ ((p - 2 * M : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hle : ((2 * (p ^ 2 - 1) : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
    have : 2 * (p ^ 2 - 1) ≤ 2 * p ^ 2 := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    exact_mod_cast this
  have hsub : ((p - 2 * M : ℕ) : ℝ) = (p : ℝ) - 2 * (M : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hpR : (7 : ℝ) * (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [hsub]
  nlinarith [sq_nonneg ((p : ℝ) - 7 * (M : ℝ))]

/-- **The step.** A finite Sidon set `A ⊆ [1, M]` extends to a Sidon set `A' ⊆ [1, M']`,
`M < M'`, with `√M' / 2 ≤ |A'|`. -/
lemma extend (A : Finset ℕ) (M : ℕ) (hA : IsSidon (A : Set ℕ)) (hAM : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M) :
    ∃ A' : Finset ℕ, ∃ M' : ℕ, A ⊆ A' ∧ M < M' ∧ IsSidon (A' : Set ℕ) ∧
      (∀ a ∈ A', 1 ≤ a ∧ a ≤ M') ∧ √(M' : ℝ) / 2 ≤ A'.card := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (7 * M + 7)
  have hpM : 7 * M ≤ p := by omega
  let m : ℕ := p ^ 2 - 1
  have hm_sq : 7 * p ≤ p ^ 2 := by nlinarith
  have hm : 2 * M < m := by omega
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  obtain ⟨S, hS_sub, hS_card, hS_sidon⟩ := AquiferMemo.exists_sidon_card_prime p
  let B : Finset ℕ := S.image (· + m)
  have hB_sidon : IsSidon (B : Set ℕ) := AquiferMemo.isSidon_image_add S m hS_sidon
  have hB_card : B.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), hS_card]
  have hB_lo : ∀ b ∈ B, m ≤ b := by
    intro b hb
    simp only [B, Finset.mem_image] at hb
    obtain ⟨s, _, rfl⟩ := hb
    omega
  have hB_hi : ∀ b ∈ B, b < 2 * m := by
    intro b hb
    simp only [B, Finset.mem_image] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    have hlt : s < m := Finset.mem_range.mp (hS_sub hs)
    omega
  let B_lo : Finset ℕ := B.filter fun b => b < m + M
  let B_cl : Finset ℕ := B.filter fun b => ∃ b' ∈ B, b < b' ∧ b' ≤ b + M
  let B' : Finset ℕ := B \ (B_lo ∪ B_cl)
  have hB'_sidon : IsSidon (B' : Set ℕ) := by
    rw [Set.isSidon_iff_le] at hB_sidon ⊢
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
    have hsub : (B' : Set ℕ) ⊆ (B : Set ℕ) := Finset.coe_subset.mpr Finset.sdiff_subset
    exact hB_sidon _ (hsub ha₁) _ (hsub hb₁) _ (hsub ha₂) _ (hsub hb₂) hle₁ hle₂ hsum
  have hB'_lo : ∀ b ∈ B', m + M ≤ b := by
    intro b hb
    obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
    have hnotlo : b ∉ B_lo := fun h => hbnot (Finset.mem_union_left _ h)
    simp only [B_lo, Finset.mem_filter, hbB, true_and, not_lt] at hnotlo
    exact hnotlo
  have hB'_hi : ∀ b ∈ B', b < 2 * m := fun b hb => hB_hi b (Finset.sdiff_subset hb)
  have hB'_sep : ∀ b ∈ B', ∀ b' ∈ B', b < b' → b + M < b' := by
    intro b hb b' hb' hlt
    obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
    have hnotcl : b ∉ B_cl := fun h => hbnot (Finset.mem_union_right _ h)
    simp only [B_cl, Finset.mem_filter, hbB, true_and, not_exists, not_and, not_le] at hnotcl
    exact hnotcl b' (Finset.sdiff_subset hb') hlt
  have hB'_card : p - 2 * M ≤ B'.card := by
    have h1 : B_lo.card ≤ M := card_filter_lt_add_le B m M hB_lo
    have h2 : B_cl.card ≤ M := card_close_le B hB_sidon M
    have hsub : B ⊆ B' ∪ (B_lo ∪ B_cl) := by
      intro x hx
      by_cases h : x ∈ B_lo ∪ B_cl
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h3 : B.card ≤ B'.card + (B_lo ∪ B_cl).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 : (B_lo ∪ B_cl).card ≤ B_lo.card + B_cl.card := Finset.card_union_le _ _
    omega
  refine ⟨A ∪ B', 2 * m, Finset.subset_union_left, by omega,
    isSidon_union_far A B' M m hA hAM hB'_sidon hm hB'_lo hB'_hi hB'_sep, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · have := hAM a ha; omega
    · have := hB'_lo a ha; have := hB'_hi a ha; omega
  · have hle : p - 2 * M ≤ (A ∪ B').card :=
      hB'_card.trans (Finset.card_le_card Finset.subset_union_right)
    exact (sqrt_two_mul_le p M hpM).trans (by exact_mod_cast hle)

/-- The ratios `|A ∩ [1, N]| / √N` of a Sidon set are at most `6`. -/
lemma sqrtPartialDensity_le (A : Set ℕ) (hA : IsSidon A) (N : ℕ) :
    Erdos329.sqrtPartialDensity A N ≤ 6 := by
  classical
  unfold Erdos329.sqrtPartialDensity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let S : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
    have hS_coe : (S : Set ℕ) = A ∩ Set.Icc 1 N := by
      ext x
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_Icc, and_comm]
    have hS_sidon : IsSidon (S : Set ℕ) := by
      rw [Set.isSidon_iff_le] at hA ⊢
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
      rw [hS_coe] at ha₁ hb₁ ha₂ hb₂
      exact hA _ ha₁.1 _ hb₁.1 _ ha₂.1 _ hb₂.1 hle₁ hle₂ hsum
    have hcard : (S.card : ℝ) ≤ √(N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 :=
      AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one S N hS_sidon (Finset.filter_subset _ _)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsqrt_ge1 : (1 : ℝ) ≤ √(N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN1
    have hrpow : (N : ℝ) ^ (4⁻¹ : ℝ) ≤ √(N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hsqrt_pos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [← hS_coe, Set.ncard_coe_finset, div_le_iff₀ hsqrt_pos]
    linarith

/-- **Iterating the step**: a Sidon set `A ⊆ ℕ` and arbitrarily large `N` with
`|A ∩ [1, N]| ≥ √N / 2`. -/
lemma exists_sidon_frequently :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / 2 ≤ Erdos329.sqrtPartialDensity A N := by
  let State := { p : Finset ℕ × ℕ // IsSidon (p.1 : Set ℕ) ∧ ∀ a ∈ p.1, 1 ≤ a ∧ a ≤ p.2 }
  let s₀ : State := ⟨(∅, 0), by
    refine ⟨?_, by simp⟩
    rw [Set.isSidon_iff_le]
    intro a₁ ha₁
    simp at ha₁⟩
  let step : State → State := fun s =>
    let h := extend s.1.1 s.1.2 s.2.1 s.2.2
    let A' := Classical.choose h
    let hA' := Classical.choose_spec h
    let M' := Classical.choose hA'
    let hM' := Classical.choose_spec hA'
    ⟨(A', M'), hM'.2.2.1, hM'.2.2.2.1⟩
  have hstep_sub : ∀ s : State, s.1.1 ⊆ (step s).1.1 := fun s =>
    (Classical.choose_spec (Classical.choose_spec (extend s.1.1 s.1.2 s.2.1 s.2.2))).1
  have hstep_lt : ∀ s : State, s.1.2 < (step s).1.2 := fun s =>
    (Classical.choose_spec (Classical.choose_spec (extend s.1.1 s.1.2 s.2.1 s.2.2))).2.1
  have hstep_card : ∀ s : State, √((step s).1.2 : ℝ) / 2 ≤ ((step s).1.1.card : ℝ) := fun s =>
    (Classical.choose_spec (Classical.choose_spec (extend s.1.1 s.1.2 s.2.1 s.2.2))).2.2.2.2
  let seq : ℕ → State := fun k => step^[k] s₀
  let A_k : ℕ → Finset ℕ := fun k => (seq k).1.1
  let M_k : ℕ → ℕ := fun k => (seq k).1.2
  have hA_mono : Monotone A_k := monotone_nat_of_le_succ fun k => by
    simpa [A_k, seq, Function.iterate_succ_apply'] using hstep_sub (seq k)
  have hM_strict : StrictMono M_k := strictMono_nat_of_lt_succ fun k => by
    simpa [M_k, seq, Function.iterate_succ_apply'] using hstep_lt (seq k)
  let A : Set ℕ := ⋃ k : ℕ, (A_k k : Set ℕ)
  refine ⟨A, ?_, ?_⟩
  · rw [Set.isSidon_iff_le]
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hle₁ hle₂ hsum
    simp only [A, Set.mem_iUnion, Finset.mem_coe] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨k₁, hk₁⟩ := ha₁
    obtain ⟨k₂, hk₂⟩ := hb₁
    obtain ⟨k₃, hk₃⟩ := ha₂
    obtain ⟨k₄, hk₄⟩ := hb₂
    let K := max (max k₁ k₂) (max k₃ k₄)
    have hK := (Set.isSidon_iff_le (A_k K : Set ℕ)).mp (seq K).2.1
    exact hK a₁ (hA_mono (le_trans (le_max_left _ _) (le_max_left _ _)) hk₁)
      b₁ (hA_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hk₂)
      a₂ (hA_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hk₃)
      b₂ (hA_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hk₄)
      hle₁ hle₂ hsum
  · intro N₀
    let k := N₀ + 1
    refine ⟨M_k k, ?_, ?_⟩
    · have hk : k ≤ M_k k := hM_strict.id_le k
      omega
    · unfold Erdos329.sqrtPartialDensity
      have hM_pos : 0 < M_k k := lt_of_lt_of_le (Nat.succ_pos N₀) (hM_strict.id_le k)
      have hsqrt_pos : (0 : ℝ) < √(M_k k : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsub : (A_k k : Set ℕ) ⊆ A ∩ Set.Icc 1 (M_k k) := by
        intro a ha
        have ha' : a ∈ A_k k := Finset.mem_coe.mp ha
        exact ⟨Set.mem_iUnion.mpr ⟨k, ha⟩, (seq k).2.2 a ha'⟩
      have hfin : (A ∩ Set.Icc 1 (M_k k)).Finite :=
        (Set.finite_Icc 1 (M_k k)).subset Set.inter_subset_right
      have hcard_le : (A_k k).card ≤ (A ∩ Set.Icc 1 (M_k k)).ncard := by
        rw [← Set.ncard_coe_finset (A_k k)]
        exact Set.ncard_le_ncard hsub hfin
      have hcard_ge : √(M_k k : ℝ) / 2 ≤ ((A_k k).card : ℝ) := by
        simpa [A_k, M_k, k, seq, Function.iterate_succ_apply'] using hstep_card (seq N₀)
      have hreal : √(M_k k : ℝ) / 2 ≤ ((A ∩ Set.Icc 1 (M_k k)).ncard : ℝ) :=
        hcard_ge.trans (by exact_mod_cast hcard_le)
      rw [le_div_iff₀ hsqrt_pos]
      linarith

theorem erdos_329_lower_bound :
    ∃ (A : Set ℕ), IsSidon A ∧ Erdos329.sidonUpperDensity A ≥ 1 / 2 := by
  obtain ⟨A, hA, hfreq⟩ := exists_sidon_frequently
  refine ⟨A, hA, ?_⟩
  unfold Erdos329.sidonUpperDensity
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    exact hfreq
  · exact Filter.isBoundedUnder_of ⟨6, fun N => sqrtPartialDensity_le A hA N⟩

/-- Same statement as upstream. -/
example : type_of% @Erdos329.erdos_329.variants.lower_bound := erdos_329_lower_bound

end Erdos329Lower
