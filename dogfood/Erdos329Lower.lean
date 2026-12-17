/-
Erdős 329 `variants.lower_bound`: there is a Sidon set `A ⊆ ℕ` with
`limsup |A ∩ [1, N]| / √N ≥ 1/2`.

次: 節 2 で `extend`・`sqrtPartialDensity_le`（メモ `sidon_card_le_sqrt_add`）・`exists_sidon_frequently`（`Nat.rec` で列を作る）。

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
4. The ratios are bounded by `1 + 5 = 6` (`sidon_card_le_sqrt_add`), so the limsup is a real
   limsup and is `≥ 1/2` since the ratio is `≥ 1/2` at every `Mₖ` (`k ≥ 1`).
-/
import FormalConjectures.ErdosProblems.«329»
import AquiferMemo.Sidon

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
  sorry

/-- The ratios `|A ∩ [1, N]| / √N` of a Sidon set are at most `6`. -/
lemma sqrtPartialDensity_le (A : Set ℕ) (hA : IsSidon A) (N : ℕ) :
    Erdos329.sqrtPartialDensity A N ≤ 6 := by
  sorry

/-- **Iterating the step**: a Sidon set `A ⊆ ℕ` and arbitrarily large `N` with
`|A ∩ [1, N]| ≥ √N / 2`. -/
lemma exists_sidon_frequently :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, 1 / 2 ≤ Erdos329.sqrtPartialDensity A N := by
  sorry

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
