/-
次: Finish（`dogfood/Erdos840Lower.lean` の汎用補題のメモ移動検討・`verify` L1・ログ更新）。
-/
import FormalConjectures.ErdosProblems.«840»
import AquiferMemo.Sidon

/-!
Erdős 840 `variants.erdos_freud_lower`: Erdős–Freud [ErFr91] lower bound
`IsQuasiSidonConstant (2 / Real.sqrt 3)`.

Proof sketch (using `AquiferMemo.Sidon`):
1. For each `N`, pick a maximum-cardinality Sidon subset `B N ⊆ Finset.Icc 1 (N / 3)` via
   `AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard`, and set
   `A N := B N ∪ (B N).image (fun b => N - b)`.
2. Since `b ≤ N / 3 < N - N / 3 ≤ N - b'` for `b, b' ∈ B N`, `B N` and its reflection `C N`
   are disjoint subsets of `Finset.Icc 1 N` of equal cardinality, so `A N ⊆ Finset.Icc 1 N`
   and `#(A N) = 2 * #(B N)`.
3. Moreover, the three sumsets `B + B ⊆ [2, 2M]`, `B + C ⊆ [N - M + 1, N + M - 1]`, and
   `C + C ⊆ [2N - 2M, 2N - 2]` (with `M = N / 3`, `3M ≤ N`) are pairwise disjoint. Because `B`
   is Sidon, `#(B + B) = #(C + C) = (#B + 1).choose 2` and `#(B + C) = #B * (#B - 1) + 1`
   (when `B.Nonempty`), giving `#(A N + A N) = 2 * (#(B N)) ^ 2 + 1`.
4. By `AquiferMemo.maxSidonSubsetCard_Icc_isEquivalent_sqrt` composed with `N ↦ N / 3`,
   `#(B N) ~ √(N / 3) ~ (1 / √3) * √N`, hence `#(A N) = 2 * #(B N) ~ (2 / √3) * √N` and
   `#(B N) → ∞`.
5. Finally, as `k → ∞`, `(2 * k ^ 2 + 1 : ℝ) ~ ((2 * k).choose 2 : ℝ)` since
   `(2 * k).choose 2 = 2 * k ^ 2 - k`, yielding `#(A N + A N) ~ (#(A N)).choose 2`.
-/

open Filter Asymptotics
open scoped Pointwise

namespace Erdos840Lower

/- ### Section 1: Sumset counts for the reflected Sidon construction and asymptotics -/

/-- For a finite Sidon set `B : Finset ℕ`, the sumset `B + B` has exact cardinality
`(B.card + 1).choose 2`. -/
lemma card_add_self_of_isSidon {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) :
    (B + B).card = (B.card + 1).choose 2 := by
  have h_eq : B.sym2.image Sym2.add = B + B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      induction z using Sym2.ind with | _ a b =>
      rw [Finset.mk_mem_sym2_iff] at hz
      exact ⟨a, hz.1, b, hz.2, Sym2.add_mk a b⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, Sym2.add_mk a b⟩
  have hinj : Set.InjOn Sym2.add (B.sym2 : Set (Sym2 ℕ)) := by
    intro z₁ hz₁ z₂ hz₂ hsum
    induction z₁ using Sym2.ind with | _ a₁ b₁ =>
    induction z₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Finset.mem_coe, Finset.mk_mem_sym2_iff] at hz₁ hz₂
    simp only [Sym2.add_mk] at hsum
    rcases hB a₁ hz₁.1 a₂ hz₂.1 b₁ hz₁.2 b₂ hz₂.2 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  rw [← h_eq, Finset.card_image_of_injOn hinj, Finset.card_sym2]

/-- For a nonempty finite Sidon set `B : Finset ℕ` bounded above by `N`, the sumset of `B`
with its reflection `C = B.image (fun b => N - b)` has exact cardinality
`B.card * (B.card - 1) + 1` (one repeated sum `N` from diagonal pairs `b + (N - b)`, plus
`B.card * (B.card - 1)` distinct off-diagonal sums). -/
lemma card_add_reflect_of_isSidon {B : Finset ℕ} {N : ℕ}
    (hB : IsSidon (B : Set ℕ)) (hB_ne : B.Nonempty) (hB_le : ∀ b ∈ B, b ≤ N) :
    (B + B.image (fun b => N - b)).card = B.card * (B.card - 1) + 1 := by
  let g : ℕ × ℕ → ℕ := fun p => p.1 + (N - p.2)
  have h_eq : B + B.image (fun b => N - b) = insert N (B.offDiag.image g) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_insert, Finset.mem_offDiag, g]
    constructor
    · rintro ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩
      by_cases hab : a = b
      · left; subst hab; exact Nat.add_sub_of_le (hB_le a ha)
      · right; exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
    · rintro (hx | ⟨⟨a, b⟩, ⟨ha, hb, _⟩, rfl⟩)
      · rw [hx]
        obtain ⟨b₀, hb₀⟩ := hB_ne
        exact ⟨b₀, hb₀, N - b₀, ⟨b₀, hb₀, rfl⟩, Nat.add_sub_of_le (hB_le b₀ hb₀)⟩
      · exact ⟨a, ha, N - b, ⟨b, hb, rfl⟩, rfl⟩
  have hN_not : N ∉ B.offDiag.image g := by
    simp only [Finset.mem_image, Finset.mem_offDiag, g]
    rintro ⟨⟨a, b⟩, ⟨_, hb, hab⟩, hsum⟩
    have := hB_le b hb
    omega
  have hinj : Set.InjOn g (B.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hsum
    simp only [Finset.mem_coe, Finset.mem_offDiag] at h₁ h₂
    have hb₁ := hB_le b₁ h₁.2.1
    have hb₂ := hB_le b₂ h₂.2.1
    have hsum' : a₁ + b₂ = a₂ + b₁ := by dsimp [g] at hsum; omega
    rcases hB a₁ h₁.1 a₂ h₂.1 b₂ h₂.2.1 b₁ h₁.2.1 hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h₁.2.2
  rw [h_eq, Finset.card_insert_of_notMem hN_not, Finset.card_image_of_injOn hinj,
    Finset.offDiag_card, Nat.mul_sub_one]

/-- Combinatorial properties of the Erdős–Freud reflected Sidon set `A = B ∪ (N - B)` when
`B ⊆ Finset.Icc 1 (N / 3)` is a Sidon set: `A ⊆ Finset.Icc 1 N`, `A.card = 2 * B.card`, and
(when `B` is nonempty) `(A + A).card = 2 * B.card ^ 2 + 1`. -/
lemma erdosFreud_union_props {N : ℕ} {B : Finset ℕ}
    (hB_sub : B ⊆ Finset.Icc 1 (N / 3)) (hB_sid : IsSidon (B : Set ℕ)) :
    let A := B ∪ B.image (fun b => N - b)
    A ⊆ Finset.Icc 1 N ∧ A.card = 2 * B.card ∧ (B.Nonempty → (A + A).card = 2 * B.card ^ 2 + 1) := by
  intro A
  let C := B.image (fun b => N - b)
  have hB_bounds : ∀ b ∈ B, 1 ≤ b ∧ b ≤ N / 3 := fun b hb => Finset.mem_Icc.mp (hB_sub hb)
  have hB_le : ∀ b ∈ B, b ≤ N := fun b hb => le_trans (hB_bounds b hb).2 (Nat.div_le_self N 3)
  have hC_sub : C ⊆ Finset.Icc 1 N := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    obtain ⟨hb1, hbM⟩ := hB_bounds b hb
    rw [Finset.mem_Icc]
    omega
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    refine Finset.union_subset ?_ hC_sub
    intro b hb
    exact Finset.mem_Icc.mpr ⟨(hB_bounds b hb).1, hB_le b hb⟩
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxC with ⟨b, hb, hbx⟩
    obtain ⟨_, hxM⟩ := hB_bounds x hxB
    obtain ⟨hb1, hbM⟩ := hB_bounds b hb
    omega
  have hC_card : C.card = B.card := by
    refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ h => ?_
    have := hB_le b₁ hb₁
    have := hB_le b₂ hb₂
    omega
  have hA_card : A.card = 2 * B.card := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint hBC_disj, hC_card, two_mul]
  refine ⟨hA_sub, hA_card, fun hB_ne => ?_⟩
  have hAA_eq : A + A = (B + B) ∪ (B + C) ∪ (C + C) := by
    ext x
    simp only [A, C, Finset.mem_union, Finset.mem_add]
    constructor
    · rintro ⟨u, hu | hu, v, hv | hv, rfl⟩
      · exact Or.inl (Or.inl ⟨u, hu, v, hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨u, hu, v, hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨v, hv, u, hu, add_comm v u⟩)
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro ((⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩) | ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, Or.inl hu, v, Or.inl hv, rfl⟩
      · exact ⟨u, Or.inl hu, v, Or.inr hv, rfl⟩
      · exact ⟨u, Or.inr hu, v, Or.inr hv, rfl⟩
  have hBB_BC : Disjoint (B + B) (B + C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_add.mp hx1 with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp hx2 with ⟨b₃, hb₃, y, hy, hsum⟩
    rcases Finset.mem_image.mp hy with ⟨b₄, hb₄, rfl⟩
    obtain ⟨_, h1⟩ := hB_bounds b₁ hb₁
    obtain ⟨_, h2⟩ := hB_bounds b₂ hb₂
    obtain ⟨h3, _⟩ := hB_bounds b₃ hb₃
    obtain ⟨_, h4⟩ := hB_bounds b₄ hb₄
    omega
  have hBB_CC : Disjoint (B + B) (C + C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_add.mp hx1 with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp hx2 with ⟨y₁, hy₁, y₂, hy₂, hsum⟩
    rcases Finset.mem_image.mp hy₁ with ⟨b₃, hb₃, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₄, hb₄, rfl⟩
    obtain ⟨_, h1⟩ := hB_bounds b₁ hb₁
    obtain ⟨_, h2⟩ := hB_bounds b₂ hb₂
    obtain ⟨_, h3⟩ := hB_bounds b₃ hb₃
    obtain ⟨_, h4⟩ := hB_bounds b₄ hb₄
    omega
  have hBC_CC : Disjoint (B + C) (C + C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_add.mp hx1 with ⟨b₁, hb₁, y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b₂, hb₂, rfl⟩
    rcases Finset.mem_add.mp hx2 with ⟨y₁, hy₁, y₂, hy₂, hsum⟩
    rcases Finset.mem_image.mp hy₁ with ⟨b₃, hb₃, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₄, hb₄, rfl⟩
    obtain ⟨_, h1⟩ := hB_bounds b₁ hb₁
    obtain ⟨h2, _⟩ := hB_bounds b₂ hb₂
    obtain ⟨_, h3⟩ := hB_bounds b₃ hb₃
    obtain ⟨_, h4⟩ := hB_bounds b₄ hb₄
    omega
  have hC_sid : IsSidon (C : Set ℕ) := by
    rintro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ hsum
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨b₂, hb₂, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₃) with ⟨b₃, hb₃, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₄) with ⟨b₄, hb₄, rfl⟩
    have := hB_le b₁ hb₁; have := hB_le b₂ hb₂; have := hB_le b₃ hb₃; have := hB_le b₄ hb₄
    have hsum' : b₁ + b₃ = b₂ + b₄ := by omega
    rcases hB_sid b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hBB_card : (B + B).card = (B.card + 1).choose 2 := card_add_self_of_isSidon hB_sid
  have hBC_card : (B + C).card = B.card * (B.card - 1) + 1 :=
    card_add_reflect_of_isSidon hB_sid hB_ne hB_le
  have hCC_card : (C + C).card = (B.card + 1).choose 2 := by
    rw [card_add_self_of_isSidon hC_sid, hC_card]
  rw [hAA_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBB_CC, hBC_CC⟩),
    Finset.card_union_of_disjoint hBB_BC, hBB_card, hBC_card, hCC_card]
  have hk_pos : 1 ≤ B.card := hB_ne.card_pos
  have hq : (((B.card + 1).choose 2 + (B.card * (B.card - 1) + 1) + (B.card + 1).choose 2 : ℕ) : ℚ) =
      ((2 * B.card ^ 2 + 1 : ℕ) : ℚ) := by
    push_cast [hk_pos]
    rw [Nat.cast_choose_two]
    push_cast
    ring
  exact_mod_cast hq

/-- Asymptotic equivalence `2 * h(⌊N/3⌋) ~ (2 / √3) * √N`, deduced from
`AquiferMemo.maxSidonSubsetCard_Icc_isEquivalent_sqrt`. -/
lemma two_mul_maxSidonSubsetCard_div_three_isEquivalent :
    (fun N : ℕ => ((2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) := by
  have hk_div : Tendsto (fun N : ℕ => N / 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨3 * b, fun N hN => by omega⟩
  have h1 : (fun N : ℕ => ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ)) ~[atTop]
      (fun N : ℕ => Real.sqrt ((N / 3 : ℕ) : ℝ)) :=
    AquiferMemo.maxSidonSubsetCard_Icc_isEquivalent_sqrt.comp_tendsto hk_div
  have h2 : (fun N : ℕ => Real.sqrt ((N / 3 : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (1 / Real.sqrt 3) * Real.sqrt N) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h_inner : Tendsto (fun N : ℕ => (3 * ((N / 3 : ℕ) : ℝ)) / (N : ℝ)) atTop (nhds 1) := by
      have h_low : Tendsto (fun N : ℕ => 1 - 2 / (N : ℝ)) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nat : N ≤ 3 * (N / 3) + 2 := by omega
        have h_real : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h_nat
        have h_eq : 1 - 2 / (N : ℝ) = ((N : ℝ) - 2) / (N : ℝ) := by
          field_simp
        rw [h_eq]
        exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nat : 3 * (N / 3) ≤ N := by omega
        have h_real : 3 * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h_nat
        exact (div_le_one hN_pos).mpr h_real
    have h_sqrt : Tendsto (fun N : ℕ => Real.sqrt ((3 * ((N / 3 : ℕ) : ℝ)) / (N : ℝ)))
        atTop (nhds 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp h_inner
      simpa [Function.comp_def, Real.sqrt_one] using h
    refine h_sqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [Pi.div_apply]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    field_simp
  have h12 := h1.trans h2
  have hmul : (fun N : ℕ => (2 : ℝ) * ((Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℝ)) ~[atTop]
      (fun N : ℕ => (2 : ℝ) * ((1 / Real.sqrt 3) * Real.sqrt N)) :=
    (Asymptotics.IsEquivalent.refl : (fun _ : ℕ => (2 : ℝ)) ~[atTop] _).mul h12
  refine hmul.congr_left ?_ |>.congr_right ?_
  · exact Eventually.of_forall fun N => by push_cast; rfl
  · exact Eventually.of_forall fun N => by ring

/-- For any sequence `k : ℕ → ℕ` diverging to `∞`, `2 * k(N)² + 1 ~ (2 * k(N)).choose 2`. -/
lemma two_sq_add_one_isEquivalent_choose_two {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    (fun N : ℕ => ((2 * (k N) ^ 2 + 1 : ℕ) : ℝ)) ~[atTop]
      (fun N : ℕ => (((2 * k N).choose 2 : ℕ) : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hkR : Tendsto (fun N : ℕ => (k N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have h_inv : Tendsto (fun N : ℕ => 1 / (k N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hkR
  have hnum : Tendsto (fun N : ℕ => 2 + (1 / (k N : ℝ)) ^ 2) atTop (nhds (2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (h_inv.pow 2)
  have hden : Tendsto (fun N : ℕ => 2 - 1 / (k N : ℝ)) atTop (nhds (2 - 0)) :=
    tendsto_const_nhds.sub h_inv
  have hdiv := hnum.div hden (by norm_num)
  rw [show (2 + (0 : ℝ) ^ 2) / (2 - 0) = 1 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 1] with N hN
  have hk_ne : (k N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k_ne : 2 * (k N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ k N := by exact_mod_cast hN
    linarith
  dsimp only [Pi.div_apply]
  rw [Nat.cast_choose_two]
  push_cast
  field_simp

/-- **Erdős–Freud lower bound** (Erdős Problem 840 `variants.erdos_freud_lower`):
`2 / √3` is a quasi-Sidon constant. -/
theorem erdos_840_erdos_freud_lower : Erdos840.IsQuasiSidonConstant (2 / Real.sqrt 3) := by
  choose B hB_sub hB_sid hB_card using fun N : ℕ =>
    AquiferMemo.exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N / 3))
  let A : ℕ → Finset ℕ := fun N => B N ∪ (B N).image (fun b => N - b)
  have hprops : ∀ N, A N ⊆ Finset.Icc 1 N ∧ (A N).card = 2 * (B N).card ∧
      ((B N).Nonempty → (A N + A N).card = 2 * (B N).card ^ 2 + 1) :=
    fun N => erdosFreud_union_props (hB_sub N) (hB_sid N)
  refine ⟨A, fun N => (hprops N).1, ?_, ?_⟩
  · have hA_eq : (fun N : ℕ => ((A N).card : ℝ)) =
        fun N : ℕ => ((2 * (Finset.Icc 1 (N / 3)).maxSidonSubsetCard : ℕ) : ℝ) := by
      funext N
      rw [(hprops N).2.1, hB_card N]
    rw [hA_eq]
    exact two_mul_maxSidonSubsetCard_div_three_isEquivalent
  · have hk_tendsto : Tendsto (fun N : ℕ => (B N).card) atTop atTop := by
      have h2B_equiv : (fun N : ℕ => ((2 * (B N).card : ℕ) : ℝ)) ~[atTop]
          (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) := by
        simpa only [hB_card] using two_mul_maxSidonSubsetCard_div_three_isEquivalent
      have h_rhs : Tendsto (fun N : ℕ => (2 / Real.sqrt 3) * Real.sqrt N) atTop atTop := by
        have hpos : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
        exact Filter.Tendsto.const_mul_atTop hpos
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2B_nat : Tendsto (fun N : ℕ => 2 * (B N).card) atTop atTop :=
        tendsto_natCast_atTop_iff.mp (h2B_equiv.tendsto_atTop_iff.mpr h_rhs)
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [h2B_nat.eventually_ge_atTop (2 * b)] with N hN
      omega
    have h_ev : (fun N : ℕ => ((A N + A N).card : ℝ)) =ᶠ[atTop]
        (fun N : ℕ => ((2 * (B N).card ^ 2 + 1 : ℕ) : ℝ)) := by
      filter_upwards [hk_tendsto.eventually_ge_atTop 1] with N hN
      have hne : (B N).Nonempty := Finset.card_pos.mp (by omega)
      rw [(hprops N).2.2 hne]
    have h_choose : (fun N : ℕ => (((A N).card).choose 2 : ℝ)) =
        (fun N : ℕ => (((2 * (B N).card).choose 2 : ℕ) : ℝ)) := by
      funext N
      rw [(hprops N).2.1]
    rw [h_choose]
    exact (two_sq_add_one_isEquivalent_choose_two hk_tendsto).congr_left h_ev.symm

end Erdos840Lower
