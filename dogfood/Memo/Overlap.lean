/-
Memo entries on Erdős's minimum overlap problem (Aquifer dogfooding, 2026-12).
From the proof of Erdős 36 `minimum_overlap.variants.upper.MRS_1956` (dogfood/Erdos36MRS.lean).
Apache-2.0.
`Overlap`, `MaxOverlap`, `M` and `MinOverlapQuotient` are formal-conjectures' definitions
(FormalConjectures/ErdosProblems/36.lean).
-/
import FormalConjectures.ErdosProblems.«36»

namespace AquiferMemo

open Erdos36 Finset Filter

/-- **Each overlap is at most the maximum overlap.** -/
lemma overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B :=
  le_ciSup (f := Overlap A B) ⟨A.card, by
    rintro _ ⟨q, rfl⟩
    exact card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp
      (mem_filter.mp hp).1).1) (fun p hp q hq h => Prod.ext h (by
        have := (mem_filter.mp hp).2; have := (mem_filter.mp hq).2
        simp only at *; omega))⟩ k

/-- **MaxOverlap from a bound on every overlap.** -/
lemma maxOverlap_le_of_forall {A B : Finset ℤ} {m : ℕ} (h : ∀ k, Overlap A B k ≤ m) :
    MaxOverlap A B ≤ m :=
  ciSup_le h

/-- **Overlaps vanish outside the window.** For `A, B ⊆ [1, 2n]`, the overlap at a shift
`k` with `2n ≤ |k|` is zero. -/
lemma overlap_eq_zero_of_le_abs {n : ℕ} {A B : Finset ℤ}
    (hA : A ⊆ Icc (1 : ℤ) (2 * n)) (hB : B ⊆ Icc (1 : ℤ) (2 * n)) {k : ℤ} (hk : 2 * n ≤ |k|) :
    Overlap A B k = 0 := by
  rw [Overlap, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b⟩ hab rfl
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have ha' := mem_Icc.mp (hA ha)
  have hb' := mem_Icc.mp (hB hb)
  have : |a - b| < 2 * n := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **`M n` is bounded by any balanced splitting.** -/
lemma minOverlap_le_maxOverlap {n : ℕ} {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Icc (1 : ℤ) (2 * n)) (hc : A.card = B.card) : M n ≤ MaxOverlap A B :=
  Nat.sInf_le ⟨A, B, hd, hu, hc, rfl⟩

/-- **`M n` is attained.** -/
lemma exists_minOverlap_eq (n : ℕ) : ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Icc (1 : ℤ) (2 * n) ∧
    A.card = B.card ∧ MaxOverlap A B = M n := by
  have hne : ({MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B) (_union : A ∪ B = Icc (1 : ℤ) (2 * n))
      (_same_card : A.card = B.card)}).Nonempty := by
    refine ⟨_, Icc (1 : ℤ) n, Icc (1 : ℤ) (2 * n) \ Icc (1 : ℤ) n, disjoint_sdiff,
      union_sdiff_of_subset (Icc_subset_Icc le_rfl (by omega)), ?_, rfl⟩
    rw [card_sdiff, inter_eq_left.mpr (Icc_subset_Icc le_rfl (by omega)), Int.card_Icc,
      Int.card_Icc]
    omega
  obtain ⟨A, B, hd, hu, hc, hM⟩ := Nat.sInf_mem hne
  exact ⟨A, B, hd, hu, hc, hM⟩

/-- In a balanced splitting of `[1, 2n]` both parts have `n` elements and lie in `[1, 2n]`. -/
lemma card_eq_of_overlapSplit {n : ℕ} {A B : Finset ℤ} (hd : Disjoint A B)
    (hu : A ∪ B = Icc (1 : ℤ) (2 * n)) (hc : A.card = B.card) : A.card = n ∧ B.card = n := by
  have := card_union_of_disjoint hd
  rw [hu, Int.card_Icc] at this
  omega

/-- The overlapBlow-up `{k a - i : a ∈ A, 0 ≤ i < k}`. -/
def overlapBlow (k : ℤ) (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ Ico (0 : ℤ) k).image fun p => k * p.1 - p.2

lemma overlapBlow_key {k a b i j : ℤ} (hi : 0 ≤ i) (hik : i < k) (hj : 0 ≤ j) (hjk : j < k)
    (h : k * a - i = k * b - j) : a = b ∧ i = j := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k * a + k ≤ k * b := by nlinarith
      linarith
    · have : k * b + k ≤ k * a := by nlinarith
      linarith
  subst hab
  exact ⟨rfl, by linarith⟩

lemma mem_overlapBlow {k x : ℤ} {A : Finset ℤ} :
    x ∈ overlapBlow k A ↔ ∃ a ∈ A, ∃ i, 0 ≤ i ∧ i < k ∧ k * a - i = x := by
  simp only [overlapBlow, mem_image, mem_product, mem_Ico, Prod.exists]
  constructor
  · rintro ⟨a, i, ⟨ha, hi, hik⟩, rfl⟩; exact ⟨a, ha, i, hi, hik, rfl⟩
  · rintro ⟨a, ha, i, hi, hik, rfl⟩; exact ⟨a, i, ⟨ha, hi, hik⟩, rfl⟩

lemma card_overlapBlow {k : ℤ} (hk : 0 ≤ k) (A : Finset ℤ) : (overlapBlow k A).card = A.card * k.toNat := by
  rw [overlapBlow, card_image_of_injOn, card_product, Int.card_Ico, sub_zero]
  rintro ⟨a, i⟩ hp ⟨b, j⟩ hq h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico] at hp hq
  obtain ⟨rfl, rfl⟩ := overlapBlow_key hp.2.1 hp.2.2 hq.2.1 hq.2.2 h
  rfl

lemma overlapBlow_subset {n : ℕ} {k : ℤ} {A : Finset ℤ} (hA : A ⊆ Icc (1 : ℤ) (2 * n)) :
    overlapBlow k A ⊆ Icc (1 : ℤ) (2 * n * k) := by
  intro x hx
  obtain ⟨a, ha, i, hi, hik, rfl⟩ := mem_overlapBlow.mp hx
  have ha' := mem_Icc.mp (hA ha)
  rw [mem_Icc]
  constructor <;> nlinarith

lemma disjoint_overlapBlow {k : ℤ} {A B : Finset ℤ} (hd : Disjoint A B) :
    Disjoint (overlapBlow k A) (overlapBlow k B) := by
  rw [disjoint_left]
  intro x hxA hxB
  obtain ⟨a, ha, i, hi, hik, rfl⟩ := mem_overlapBlow.mp hxA
  obtain ⟨b, hb, j, hj, hjk, h⟩ := mem_overlapBlow.mp hxB
  obtain ⟨rfl, -⟩ := overlapBlow_key hj hjk hi hik h
  exact disjoint_left.mp hd ha hb

lemma overlap_overlapBlow_le {k : ℤ} (hk : 0 < k) (A B : Finset ℤ) (d : ℤ) :
    Overlap (overlapBlow k A) (overlapBlow k B) d ≤ k.toNat * MaxOverlap A B := by
  set T := (Ico (0 : ℤ) k).sigma fun i =>
    (A.product B).filter fun (a, b) => a - b = (d + i) / k
  have hsub : ((overlapBlow k A).product (overlapBlow k B)).filter (fun (x, y) => x - y = d) ⊆
      T.image fun s => (k * s.2.1 - s.1, k * s.2.1 - s.1 - d) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_filter, Finset.product_eq_sprod, mem_product] at hxy
    obtain ⟨⟨hx, hy⟩, hd⟩ := hxy
    obtain ⟨a, ha, i, hi, hik, rfl⟩ := mem_overlapBlow.mp hx
    obtain ⟨b, hb, j, hj, hjk, rfl⟩ := mem_overlapBlow.mp hy
    refine mem_image.mpr ⟨⟨i, (a, b)⟩, ?_, ?_⟩
    · simp only [T, mem_sigma, mem_Ico, mem_filter, Finset.product_eq_sprod, mem_product]
      refine ⟨⟨hi, hik⟩, ⟨ha, hb⟩, ?_⟩
      rw [show d + i = j + k * (a - b) by linarith, Int.add_mul_ediv_left _ _ hk.ne',
        Int.ediv_eq_zero_of_lt hj hjk, zero_add]
    · simp only [Prod.mk.injEq, true_and]
      linarith
  calc Overlap (overlapBlow k A) (overlapBlow k B) d ≤ (T.image _).card := card_le_card hsub
    _ ≤ T.card := card_image_le
    _ = ∑ i ∈ Ico (0 : ℤ) k, Overlap A B ((d + i) / k) := card_sigma _ _
    _ ≤ ∑ _i ∈ Ico (0 : ℤ) k, MaxOverlap A B :=
        sum_le_sum fun i _ => overlap_le_maxOverlap A B _
    _ = k.toNat * MaxOverlap A B := by rw [sum_const, Int.card_Ico, sub_zero, smul_eq_mul]

/-- **Inflation of the minimum overlap.** `M (n * k) ≤ k * M n`. -/
lemma minOverlap_mul_le (n k : ℕ) (hk : 0 < k) : M (n * k) ≤ k * M n := by
  obtain ⟨A, B, hd, hu, hc, hM⟩ := exists_minOverlap_eq n
  obtain ⟨hA, hB⟩ := card_eq_of_overlapSplit hd hu hc
  have hAs : A ⊆ Icc (1 : ℤ) (2 * n) := hu ▸ subset_union_left
  have hBs : B ⊆ Icc (1 : ℤ) (2 * n) := hu ▸ subset_union_right
  have hK : (0 : ℤ) < k := by exact_mod_cast hk
  have hcast : (2 * ((n * k : ℕ) : ℤ)) = 2 * n * (k : ℤ) := by push_cast; ring
  have hu' : overlapBlow k A ∪ overlapBlow k B = Icc (1 : ℤ) (2 * ((n * k : ℕ) : ℤ)) := by
    rw [hcast]
    apply eq_of_subset_of_card_le (union_subset (overlapBlow_subset hAs) (overlapBlow_subset hBs))
    rw [card_union_of_disjoint (disjoint_overlapBlow hd), card_overlapBlow hK.le, card_overlapBlow hK.le, hA, hB,
      Int.card_Icc, add_sub_cancel_right,
      show (2 * (n : ℤ) * k) = ((2 * n * k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      Int.toNat_natCast]
    exact le_of_eq (by ring)
  calc M (n * k) ≤ MaxOverlap (overlapBlow k A) (overlapBlow k B) :=
        minOverlap_le_maxOverlap (disjoint_overlapBlow hd) hu' (by rw [card_overlapBlow hK.le, card_overlapBlow hK.le, hc])
    _ ≤ k * M n := maxOverlap_le_of_forall fun d => by
        have := overlap_overlapBlow_le hK A B d
        simpa [hM] using this

/-- **Extension of the minimum overlap.** `M (n + 1) ≤ M n + 2`. -/
lemma minOverlap_succ_le (n : ℕ) : M (n + 1) ≤ M n + 2 := by
  obtain ⟨A, B, hd, hu, hc, hM⟩ := exists_minOverlap_eq n
  have hAs : A ⊆ Icc (1 : ℤ) (2 * n) := hu ▸ subset_union_left
  have hBs : B ⊆ Icc (1 : ℤ) (2 * n) := hu ▸ subset_union_right
  have hxA : (2 * n + 1 : ℤ) ∉ B := fun h => by have := mem_Icc.mp (hBs h); omega
  have hyA : (2 * n + 2 : ℤ) ∉ A := fun h => by have := mem_Icc.mp (hAs h); omega
  have hxA' : (2 * n + 1 : ℤ) ∉ A := fun h => by have := mem_Icc.mp (hAs h); omega
  have hyB' : (2 * n + 2 : ℤ) ∉ B := fun h => by have := mem_Icc.mp (hBs h); omega
  have hd' : Disjoint (insert (2 * n + 1 : ℤ) A) (insert (2 * n + 2 : ℤ) B) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, hyA, hd⟩
    rw [mem_insert, not_or]
    exact ⟨by omega, hxA⟩
  have hu' : insert (2 * n + 1 : ℤ) A ∪ insert (2 * n + 2 : ℤ) B =
      Icc (1 : ℤ) (2 * ((n + 1 : ℕ) : ℤ)) := by
    ext x
    have := congrArg (x ∈ ·) hu
    simp only [mem_union, mem_Icc, eq_iff_iff] at this
    simp only [mem_union, mem_insert, mem_Icc]
    push_cast
    constructor
    · rintro ((h | h) | (h | h))
      · omega
      · have := this.mp (Or.inl h); omega
      · omega
      · have := this.mp (Or.inr h); omega
    · intro h
      by_cases h1 : x = 2 * n + 1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : x = 2 * n + 2
      · exact Or.inr (Or.inl h2)
      rcases this.mpr (by omega) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hc' : (insert (2 * n + 1 : ℤ) A).card = (insert (2 * n + 2 : ℤ) B).card := by
    rw [card_insert_of_notMem hxA', card_insert_of_notMem hyB', hc]
  calc M (n + 1) ≤ MaxOverlap (insert (2 * n + 1 : ℤ) A) (insert (2 * n + 2 : ℤ) B) :=
        minOverlap_le_maxOverlap hd' hu' hc'
    _ ≤ M n + 2 := maxOverlap_le_of_forall fun d => by
        have hsub : ((insert (2 * n + 1 : ℤ) A).product (insert (2 * n + 2 : ℤ) B)).filter
              (fun (a, b) => a - b = d) ⊆
            ((A.product B).filter fun (a, b) => a - b = d) ∪
              ({((2 * n + 1 : ℤ), (2 * n + 1 : ℤ) - d)} ∪ {(d + (2 * n + 2), (2 * n + 2 : ℤ))}) := by
          rintro ⟨x, y⟩ h
          simp only [mem_filter, Finset.product_eq_sprod, mem_product, mem_insert] at h
          simp only [mem_union, mem_filter, Finset.product_eq_sprod, mem_product,
            mem_singleton, Prod.mk.injEq]
          obtain ⟨⟨hx | hx, hy | hy⟩, hxy⟩ := h <;> first
            | (right; left; omega) | (right; right; omega) | (left; exact ⟨⟨hx, hy⟩, hxy⟩)
        set s : Finset (ℤ × ℤ) :=
          {((2 * n + 1 : ℤ), (2 * n + 1 : ℤ) - d)} ∪ {(d + (2 * n + 2), (2 * n + 2 : ℤ))}
        have hle : Overlap (insert (2 * n + 1 : ℤ) A) (insert (2 * n + 2 : ℤ) B) d ≤
            (((A.product B).filter fun (a, b) => a - b = d) ∪ s).card := card_le_card hsub
        have h1 : (((A.product B).filter fun (a, b) => a - b = d) ∪ s).card ≤
            Overlap A B d + s.card := card_union_le _ _
        have h2 : s.card ≤ 2 := (card_union_le _ _).trans (by rw [card_singleton, card_singleton])
        have h3 : Overlap A B d ≤ M n := hM ▸ overlap_le_maxOverlap A B d
        omega

lemma minOverlap_add_le (n r : ℕ) : M (n + r) ≤ M n + 2 * r := by
  induction r with
  | zero => simp
  | succ r ih => have := minOverlap_succ_le (n + r); rw [← add_assoc]; omega

/-- **Upper bound of the minimum overlap constant from one value.** For every `n₀ ≥ 1`,
`limsup M(N)/N ≤ M(n₀)/n₀`. -/
lemma limsup_minOverlapQuotient_le {n₀ : ℕ} (h : 0 < n₀) :
    atTop.limsup MinOverlapQuotient ≤ (M n₀ : ℝ) / n₀ := by
  have hle : ∀ᶠ N in atTop, MinOverlapQuotient N ≤ (M n₀ : ℝ) / n₀ + 2 * n₀ / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop n₀] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (h.trans_le hN)
    have hq : 0 < N / n₀ := Nat.div_pos hN h
    have hdecomp : N = n₀ * (N / n₀) + N % n₀ := (Nat.div_add_mod N n₀).symm
    have hM : M N ≤ (N / n₀) * M n₀ + 2 * (N % n₀) := by
      have h1 := minOverlap_add_le (n₀ * (N / n₀)) (N % n₀)
      have h2 := minOverlap_mul_le n₀ (N / n₀) hq
      rw [← hdecomp] at h1
      omega
    have hr : ((N % n₀ : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast (Nat.mod_lt N h).le
    have hqN : ((N / n₀ : ℕ) : ℝ) * n₀ ≤ N := by exact_mod_cast Nat.div_mul_le_self N n₀
    have hMr : (M N : ℝ) ≤ ((N / n₀ : ℕ) : ℝ) * M n₀ + 2 * (N % n₀ : ℕ) := by exact_mod_cast hM
    have hn₀ : (0 : ℝ) < n₀ := by exact_mod_cast h
    unfold MinOverlapQuotient
    rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    have : ((N / n₀ : ℕ) : ℝ) * M n₀ ≤ (M n₀ : ℝ) / n₀ * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn₀]
      nlinarith [(Nat.cast_nonneg (M n₀) : (0 : ℝ) ≤ M n₀)]
    push_cast at hMr
    linarith
  have hg : Tendsto (fun N : ℕ => (M n₀ : ℝ) / n₀ + 2 * n₀ / (N : ℝ)) atTop
      (nhds ((M n₀ : ℝ) / n₀)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * n₀ : ℝ))
  calc atTop.limsup MinOverlapQuotient
      ≤ atTop.limsup (fun N : ℕ => (M n₀ : ℝ) / n₀ + 2 * n₀ / (N : ℝ)) :=
        limsup_le_limsup hle
          (isCoboundedUnder_le_of_le atTop fun N => by unfold MinOverlapQuotient; positivity)
          hg.isBoundedUnder_le
    _ = (M n₀ : ℝ) / n₀ := hg.limsup_eq

end AquiferMemo
