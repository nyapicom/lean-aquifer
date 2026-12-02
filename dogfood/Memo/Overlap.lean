/-
Memo entries on Erdős's minimum overlap problem (Aquifer dogfooding, 2026-12).
From the proofs of Erdős 36 `minimum_overlap.variants.upper.MRS_1956` (dogfood/Erdos36MRS.lean) and
`haugland_1996` (dogfood/Erdos36Haugland.lean: Swinnerton-Dyer's upper bound for a rational step function).
Apache-2.0.
`Overlap`, `MaxOverlap`, `M` and `MinOverlapQuotient` are formal-conjectures' definitions
(FormalConjectures/ErdosProblems/36.lean).
-/
import FormalConjectures.ErdosProblems.«36»
import AquiferMemo.Bernoulli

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

/-! ### 2. Rounding a fractional splitting -/

section Rounding

variable {m : ℕ}

/-- The `0/1` value of a coordinate. -/
def bitVal (z : Fin m → Bool) (j : Fin m) : ℝ := if z j then 1 else 0

/-- The pairs `(j, j')` of positions with `j - j' = d`. -/
def lagPairs (m : ℕ) (d : ℤ) : Finset (Fin m × Fin m) :=
  univ.filter fun q => (q.1 : ℤ) - q.2 = d

/-- The lag-`d` overlap of a fractional splitting `x` (weight of `A` at each position):
`Σ_{j - j' = d} x_j (1 - x_{j'})`. -/
def fracOverlap (x : Fin m → ℝ) (d : ℤ) : ℝ := ∑ q ∈ lagPairs m d, x q.1 * (1 - x q.2)

/-- The rounding error of `z` at lag `d`. -/
noncomputable def lagErr (p : Fin m → ℝ) (d : ℤ) (z : Fin m → Bool) : ℝ :=
  fracOverlap (bitVal z) d - fracOverlap p d

/-- The error in the number of chosen positions. -/
noncomputable def cardErr (p : Fin m → ℝ) (z : Fin m → Bool) : ℝ := ∑ j, (bitVal z j - p j)

lemma bitVal_mem (z : Fin m → Bool) (j : Fin m) : 0 ≤ bitVal z j ∧ bitVal z j ≤ 1 := by
  unfold bitVal; split_ifs <;> norm_num

lemma bE_bitVal (p : Fin m → ℝ) (j : Fin m) : bE p (fun z => bitVal z j) = p j := by
  have e : (fun z : Fin m → Bool => bitVal z j) =
      fun z => ∏ i, (fun i b => if i = j then (if b then (1 : ℝ) else 0) else 1) i (z i) := by
    funext z; simp [bitVal]
  rw [e, bE_prod p (fun i b => if i = j then (if b then (1 : ℝ) else 0) else 1),
    Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma dependsOn_bitVal (j : Fin m) {C : Finset (Fin m)} (hj : j ∈ C) :
    DependsOn (fun z => bitVal z j) C := fun z z' h => by simp [bitVal, h j hj]

lemma bE_bitVal_mul (p : Fin m → ℝ) {j j' : Fin m} (hjj : j ≠ j') :
    bE p (fun z => bitVal z j * (1 - bitVal z j')) = p j * (1 - p j') := by
  have h2 : DependsOn (fun z => 1 - bitVal z j') ({j}ᶜ) := fun z z' h => by
    simp [bitVal, h j' (by simpa using Ne.symm hjj)]
  rw [bE_mul_of_dependsOn (dependsOn_bitVal j (mem_singleton_self j)) h2, bE_bitVal]
  have : bE p (fun z => 1 - bitVal z j') = 1 - p j' := by
    have := bE_add p (fun _ => 1) (fun z => (-1) * bitVal z j')
    simp only [bE_const_mul, bE_one, bE_bitVal] at this
    simpa [sub_eq_add_neg] using this
  rw [this]

lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have := mul_nonneg (sq_nonneg (a - b))
    (by positivity : (0 : ℝ) ≤ 2 * (a + b) ^ 2 + 5 * (a ^ 2 + b ^ 2))
  nlinarith

lemma div_mod_two_ne (a q : ℕ) (hq : 0 < q) : (a + q) / q % 2 ≠ a / q % 2 := by
  rw [Nat.add_div_right a hq]; omega

lemma card_lagPairs_le (d : ℤ) : (lagPairs m d).card ≤ m := by
  calc (lagPairs m d).card ≤ (univ : Finset (Fin m)).card :=
        card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun q hq q' hq' h => by
          simp only [lagPairs, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hq hq'
          refine Prod.ext h (Fin.ext ?_)
          have : (q.1 : ℤ) = q'.1 := by rw [h]
          omega
    _ = m := by simp

/-- The fourth moment of the rounding error at a nonzero lag is at most `24 m²`. -/
lemma bE_lagErr_pow_four_le {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {d : ℤ} (hd : d ≠ 0) :
    bE p (fun z => lagErr p d z ^ 4) ≤ 24 * (m : ℝ) ^ 2 := by
  set Z : Fin m × Fin m → (Fin m → Bool) → ℝ := fun q z => bitVal z q.1 * (1 - bitVal z q.2) - p q.1 * (1 - p q.2)
  set P : Fin m × Fin m → Prop := fun q => (q.1 : ℕ) / d.natAbs % 2 = 0
  set S0 := (lagPairs m d).filter P
  set S1 := (lagPairs m d).filter fun q => ¬ P q
  have hsplit : ∀ z, lagErr p d z = ∑ q ∈ S0, Z q z + ∑ q ∈ S1, Z q z := by
    intro z
    rw [sum_filter_add_sum_filter_not, lagErr, fracOverlap, fracOverlap, ← sum_sub_distrib]
  have hne : ∀ q ∈ lagPairs m d, q.1 ≠ q.2 := fun q hq h => by
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    rw [h, sub_self] at hq; exact hd hq.symm
  have hq0 : 0 < d.natAbs := Int.natAbs_pos.2 hd
  -- within a parity class the coordinate pairs are disjoint
  have hclass : ∀ T ⊆ lagPairs m d, (∀ q ∈ T, ∀ q' ∈ T, ((q.1 : ℕ) / d.natAbs % 2 = 0 ↔
        (q'.1 : ℕ) / d.natAbs % 2 = 0)) →
      ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint ({q.1, q.2} : Finset (Fin m)) {q'.1, q'.2} := by
    intro T hT hpar q hq q' hq' hqq
    have e := (mem_filter.1 (hT hq)).2
    have e' := (mem_filter.1 (hT hq')).2
    have hp' := hpar q hq q' hq'
    have par : ∀ u v : Fin m, (v : ℤ) = u + d.natAbs →
        ¬ ((u : ℕ) / d.natAbs % 2 = 0 ↔ (v : ℕ) / d.natAbs % 2 = 0) := by
      intro u v huv
      have hv : (v : ℕ) = u + d.natAbs := by omega
      have := div_mod_two_ne (u : ℕ) d.natAbs hq0
      rw [← hv] at this
      omega
    have cast : ∀ u v : Fin m, u = v → ((u : ℕ) : ℤ) = (v : ℕ) := fun u v h => by rw [h]
    have hfst : q.1 ≠ q'.1 := fun h => hqq (Prod.ext h (Fin.ext (by
      have := cast _ _ h
      omega)))
    have hsnd : q.2 ≠ q'.2 := fun h => hqq (Prod.ext (Fin.ext (by
      have := cast _ _ h
      omega)) h)
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hfst h
    · have h' := cast _ _ h
      rcases le_or_gt 0 d with hd0 | hd0
      · exact par q.1 q'.1 (by omega) hp'
      · exact par q'.1 q.1 (by omega) hp'.symm
    · have h' := cast _ _ h
      rcases le_or_gt 0 d with hd0 | hd0
      · exact par q'.1 q.1 (by omega) hp'.symm
      · exact par q.1 q'.1 (by omega) hp'
    · exact hsnd h
  have hdep : ∀ q : Fin m × Fin m, DependsOn (Z q) {q.1, q.2} := fun q z z' h => by
    simp [Z, bitVal, h q.1 (by simp), h q.2 (by simp)]
  have hmean : ∀ q ∈ lagPairs m d, bE p (Z q) = 0 := by
    intro q hq
    have := bE_add p (fun z => bitVal z q.1 * (1 - bitVal z q.2)) (fun _ => (-(p q.1 * (1 - p q.2))) * 1)
    simp only [bE_const_mul, bE_one, bE_bitVal_mul p (hne q hq)] at this
    simpa [Z, sub_eq_add_neg] using this
  have hbound : ∀ q : Fin m × Fin m, ∀ z, |Z q z| ≤ 1 := by
    intro q z
    have := bitVal_mem z q.1; have := bitVal_mem z q.2; have := hp q.1; have := hp q.2
    rw [abs_le]; constructor <;> nlinarith
  have hS : ∀ (T : Finset (Fin m × Fin m)), T ⊆ lagPairs m d →
      (∀ q ∈ T, ∀ q' ∈ T, ((q.1 : ℕ) / d.natAbs % 2 = 0 ↔ (q'.1 : ℕ) / d.natAbs % 2 = 0)) →
      bE p (fun z => (∑ q ∈ T, Z q z) ^ 4) ≤ 3 * (T.card : ℝ) ^ 2 := fun T hT hpar =>
    bE_sum_pow_four_le hp T Z (fun q => {q.1, q.2}) (fun q _ => hdep q)
      (hclass T hT hpar) (fun q hq => hmean q (hT hq)) (fun q _ => hbound q)
  have h0 := hS S0 (filter_subset _ _) fun q hq q' hq' => by
    simp only [S0, P, mem_filter] at hq hq'; simp [hq.2, hq'.2]
  have h1 := hS S1 (filter_subset _ _) fun q hq q' hq' => by
    simp only [S1, P, mem_filter] at hq hq'; simp [hq.2, hq'.2]
  have hcard : (S0.card : ℝ) + S1.card ≤ m := by
    have : S0.card + S1.card = (lagPairs m d).card := card_filter_add_card_filter_not (s := lagPairs m d) P
    have := card_lagPairs_le (m := m) d
    exact_mod_cast (by omega : S0.card + S1.card ≤ m)
  calc bE p (fun z => lagErr p d z ^ 4)
      ≤ bE p (fun z => 8 * ((∑ q ∈ S0, Z q z) ^ 4 + (∑ q ∈ S1, Z q z) ^ 4)) :=
        bE_mono hp fun z => by rw [hsplit]; exact add_pow_four_le _ _
    _ = 8 * (bE p (fun z => (∑ q ∈ S0, Z q z) ^ 4) + bE p (fun z => (∑ q ∈ S1, Z q z) ^ 4)) := by
        rw [bE_const_mul, bE_add]
    _ ≤ 8 * (3 * (S0.card : ℝ) ^ 2 + 3 * (S1.card : ℝ) ^ 2) := by gcongr
    _ ≤ 24 * (m : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ S0.card := by positivity
        have : (0 : ℝ) ≤ S1.card := by positivity
        nlinarith

/-- The fourth moment of the error in the number of chosen positions is at most `3 m²`. -/
lemma bE_cardErr_pow_four_le {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    bE p (fun z => cardErr p z ^ 4) ≤ 3 * (m : ℝ) ^ 2 := by
  have := bE_sum_pow_four_le hp (univ : Finset (Fin m)) (fun j z => bitVal z j - p j)
    (fun j => {j}) (fun j _ z z' h => by simp [bitVal, h j (mem_singleton_self j)])
    (fun j _ k _ hjk => disjoint_singleton.2 hjk)
    (fun j _ => by
      have := bE_add p (fun z => bitVal z j) (fun _ => (-p j) * 1)
      simp only [bE_const_mul, bE_one, bE_bitVal] at this
      simpa [sub_eq_add_neg] using this)
    (fun j _ z => by
      have := bitVal_mem z j; have := hp j
      rw [abs_le]; constructor <;> linarith)
  simpa [cardErr] using this

lemma lagPairs_eq_empty {d : ℤ} (hd : (m : ℤ) ≤ |d|) : lagPairs m d = ∅ := by
  ext q
  simp only [lagPairs, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  have := q.1.2; have := q.2.2
  rcases abs_cases d with ⟨hd', _⟩ | ⟨hd', _⟩ <;> omega

/-- **Rounding a fractional splitting.** For weights `p : Fin m → [0, 1]` there is a `0/1` choice
whose overlap at every nonzero lag, and whose size, are within `(51 m³)^{1/4}` of the fractional
ones (in the form `err⁴ ≤ 51 m³`). -/
theorem exists_round {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ z : Fin m → Bool, (∀ d : ℤ, d ≠ 0 → lagErr p d z ^ 4 ≤ 51 * (m : ℝ) ^ 3) ∧
      cardErr p z ^ 4 ≤ 51 * (m : ℝ) ^ 3 := by
  set L : Finset ℤ := (Icc (-(m : ℤ)) m).erase 0
  set Φ : (Fin m → Bool) → ℝ := fun z => ∑ d ∈ L, lagErr p d z ^ 4 + cardErr p z ^ 4
  have hL : (L.card : ℝ) = 2 * m := by
    have : L.card = 2 * m := by
      rw [card_erase_of_mem (by simp), Int.card_Icc]; omega
    exact_mod_cast this
  have hEΦ : bE p Φ ≤ 51 * (m : ℝ) ^ 3 := by
    rw [bE_add, bE_sum]
    have h1 : ∑ d ∈ L, bE p (fun z => lagErr p d z ^ 4) ≤ ∑ d ∈ L, 24 * (m : ℝ) ^ 2 :=
      sum_le_sum fun d hd => bE_lagErr_pow_four_le hp (ne_of_mem_erase hd)
    have h2 := bE_cardErr_pow_four_le (m := m) hp
    rw [sum_const, nsmul_eq_mul, hL] at h1
    have hm : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith [sq_nonneg (m : ℝ)]
    nlinarith
  obtain ⟨z, hz⟩ := exists_le_bE hp Φ
  have hle : Φ z ≤ 51 * (m : ℝ) ^ 3 := hz.trans hEΦ
  have hsum_nn : 0 ≤ ∑ d ∈ L, lagErr p d z ^ 4 := sum_nonneg fun d _ => by positivity
  refine ⟨z, fun d hd => ?_, by have : 0 ≤ cardErr p z ^ 4 := by positivity
                                linarith⟩
  by_cases hdL : d ∈ L
  · have := single_le_sum (f := fun d => lagErr p d z ^ 4) (fun d _ => by positivity) hdL
    have : 0 ≤ cardErr p z ^ 4 := by positivity
    simp only [Φ] at hle
    linarith
  · have hbig : (m : ℤ) ≤ |d| := by
      simp only [L, mem_erase, mem_Icc, not_and, not_le] at hdL
      by_contra h
      push_neg at h
      have := abs_lt.1 h
      exact absurd (hdL hd (by omega)) (by omega)
    have : lagErr p d z = 0 := by simp [lagErr, fracOverlap, lagPairs_eq_empty hbig]
    rw [this]; norm_num

end Rounding

/-! ### 3. From a rounding to the minimum overlap -/

section Splitting

open Erdos36 AquiferMemo

/-- Moving one point out of `A` raises each overlap by at most one. -/
lemma overlap_erase_le {I A : Finset ℤ} {e : ℤ} (d : ℤ) :
    Overlap (A.erase e) (I \ A.erase e) d ≤ Overlap A (I \ A) d + 1 := by
  unfold Overlap
  calc ((A.erase e).product (I \ A.erase e) |>.filter fun q => q.1 - q.2 = d).card
      ≤ (((A.product (I \ A)).filter fun q => q.1 - q.2 = d) ∪ {(e + d, e)}).card := by
        refine card_le_card fun q hq => ?_
        simp only [mem_filter, mem_product, mem_erase, Finset.mem_sdiff, Finset.product_eq_sprod,
          mem_union, mem_singleton] at hq ⊢
        by_cases h : q.2 = e
        · right; ext <;> simp <;> omega
        · left; exact ⟨⟨hq.1.1.2, hq.1.2.1, fun hA => hq.1.2.2 ⟨h, hA⟩⟩, hq.2⟩
    _ ≤ _ := (card_union_le _ _).trans (by simp)

/-- Moving one point into `A` raises each overlap by at most one. -/
lemma overlap_insert_le {I A : Finset ℤ} {e : ℤ} (d : ℤ) :
    Overlap (insert e A) (I \ insert e A) d ≤ Overlap A (I \ A) d + 1 := by
  unfold Overlap
  calc ((insert e A).product (I \ insert e A) |>.filter fun q => q.1 - q.2 = d).card
      ≤ (((A.product (I \ A)).filter fun q => q.1 - q.2 = d) ∪ {(e, e - d)}).card := by
        refine card_le_card fun q hq => ?_
        simp only [mem_filter, mem_product, mem_insert, Finset.mem_sdiff, Finset.product_eq_sprod,
          mem_union, mem_singleton, not_or] at hq ⊢
        rcases hq.1.1 with h | h
        · right; ext <;> simp <;> omega
        · left; exact ⟨⟨h, hq.1.2.1, hq.1.2.2.2⟩, hq.2⟩
    _ ≤ _ := (card_union_le _ _).trans (by simp)

/-- **Balancing a splitting.** A part `A ⊆ [1, 2n]` with `|A| = n ± k` can be changed into one with
exactly `n` elements, raising each overlap by at most `k`. -/
lemma exists_balanced (n : ℕ) : ∀ (k : ℕ) (A : Finset ℤ), A ⊆ Icc 1 (2 * n) →
    (A.card = n + k ∨ A.card + k = n) → ∃ A' ⊆ Icc (1 : ℤ) (2 * n), A'.card = n ∧
      ∀ d, Overlap A' (Icc 1 (2 * n) \ A') d ≤ Overlap A (Icc 1 (2 * n) \ A) d + k := by
  intro k
  induction k with
  | zero => intro A hA hc; exact ⟨A, hA, by omega, fun d => le_rfl⟩
  | succ k ih =>
    intro A hA hc
    rcases hc with hc | hc
    · obtain ⟨e, he⟩ : A.Nonempty := card_pos.1 (by omega)
      obtain ⟨A', hA', hc', hle⟩ := ih (A.erase e) ((erase_subset _ _).trans hA)
        (Or.inl (by rw [card_erase_of_mem he]; omega))
      exact ⟨A', hA', hc', fun d => (hle d).trans (by have := overlap_erase_le (I := Icc 1 (2 * n)) (A := A) (e := e) d; omega)⟩
    · have hlt : A.card < (Icc (1 : ℤ) (2 * n)).card := by rw [Int.card_Icc]; omega
      obtain ⟨e, heI, heA⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hA (fun h => by
        rw [h] at hlt; exact lt_irrefl _ hlt))
      obtain ⟨A', hA', hc', hle⟩ := ih (insert e A) (insert_subset heI hA)
        (Or.inr (by rw [card_insert_of_notMem heA]; omega))
      exact ⟨A', hA', hc', fun d => (hle d).trans (by have := overlap_insert_le (I := Icc 1 (2 * n)) (A := A) (e := e) d; omega)⟩

/-- The part chosen by `z`: positions `j + 1` with `z j`. -/
def overlapChosen {m : ℕ} (z : Fin m → Bool) : Finset ℤ :=
  (univ.filter fun j => z j).image fun j : Fin m => ((j : ℕ) : ℤ) + 1

lemma overlapChosen_subset {n : ℕ} (z : Fin (2 * n) → Bool) : overlapChosen z ⊆ Icc 1 (2 * n) := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := mem_image.1 ha
  have := j.2
  simp only [mem_Icc]; omega

lemma card_overlapChosen {m : ℕ} (z : Fin m → Bool) : ((overlapChosen z).card : ℝ) = ∑ j, bitVal z j := by
  rw [overlapChosen, card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]
  simp [bitVal, Finset.sum_boole]

/-- The overlap of the splitting chosen by `z` is its `0/1` fractional overlap. -/
lemma overlap_overlapChosen {n : ℕ} (z : Fin (2 * n) → Bool) (d : ℤ) :
    (Overlap (overlapChosen z) (Icc 1 (2 * n) \ overlapChosen z) d : ℝ) = fracOverlap (bitVal z) d := by
  have hterm : ∀ q : Fin (2 * n) × Fin (2 * n),
      bitVal z q.1 * (1 - bitVal z q.2) = if z q.1 = true ∧ ¬ z q.2 = true then 1 else 0 := by
    intro q; unfold bitVal; cases z q.1 <;> cases z q.2 <;> simp
  rw [fracOverlap, sum_congr rfl fun q _ => hterm q, sum_boole]
  congr 1
  unfold Overlap
  symm
  refine Finset.card_bij (fun q _ => (((q.1 : ℕ) : ℤ) + 1, ((q.2 : ℕ) : ℤ) + 1)) ?_ ?_ ?_
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    have h1 := q.1.2; have h2 := q.2.2
    simp only [mem_filter, Finset.product_eq_sprod, mem_product, Finset.mem_sdiff, mem_Icc, overlapChosen,
      mem_image, mem_univ, true_and]
    refine ⟨⟨⟨q.1, hq.2.1, rfl⟩, ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rintro ⟨j, hj, hj'⟩
    have : j = q.2 := Fin.ext (by omega)
    exact hq.2.2 (this ▸ hj)
  · intro q hq q' hq' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro ⟨a, b⟩ hab
    simp only [mem_filter, Finset.product_eq_sprod, mem_product, Finset.mem_sdiff, mem_Icc, overlapChosen,
      mem_image, mem_univ, true_and] at hab
    obtain ⟨⟨⟨j, hj, rfl⟩, ⟨hb1, hb2⟩, hbn⟩, hd⟩ := hab
    set j' : Fin (2 * n) := ⟨(b - 1).toNat, by omega⟩
    have hb : ((j' : ℕ) : ℤ) + 1 = b := by simp only [j']; omega
    have hz : ¬ z j' = true := fun h => hbn ⟨j', h, hb⟩
    refine ⟨(j, j'), ?_, by simp [hb]⟩
    simp only [lagPairs, mem_filter, mem_univ, true_and]
    exact ⟨by omega, hj, hz⟩

/-- **The minimum overlap from a fractional splitting.** If `p : Fin (2n) → [0, 1]` has total
weight `n` and fractional overlap at most `V` at every nonzero lag, then `M n ≤ V + 2e` for every
`e ≥ 0` with `51 (2n)³ ≤ e⁴`. -/
theorem minOverlap_le_of_frac {n : ℕ} (hn : 0 < n) {p : Fin (2 * n) → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsum : ∑ j, p j = n) {V e : ℝ}
    (hV : ∀ d : ℤ, d ≠ 0 → fracOverlap p d ≤ V) (he : 0 ≤ e)
    (he4 : 51 * ((2 * n : ℕ) : ℝ) ^ 3 ≤ e ^ 4) : (M n : ℝ) ≤ V + 2 * e := by
  obtain ⟨z, hlag, hcard⟩ := exists_round hp
  have habs : ∀ x : ℝ, x ^ 4 ≤ 51 * ((2 * n : ℕ) : ℝ) ^ 3 → |x| ≤ e := fun x hx => by
    have h4 : |x| ^ 4 ≤ e ^ 4 := by
      rw [pow_abs, abs_of_nonneg (by positivity)]; exact hx.trans he4
    exact (pow_le_pow_iff_left₀ (abs_nonneg x) he (by norm_num)).1 h4
  set I := Icc (1 : ℤ) (2 * n)
  set A := overlapChosen z
  set k := ((A.card : ℤ) - n).natAbs
  have hk : A.card = n + k ∨ A.card + k = n := by
    rcases le_or_gt n A.card with h | h <;> [left; right] <;> omega
  have hke : (k : ℝ) ≤ e := by
    have : (k : ℝ) = |(A.card : ℝ) - n| := by
      simp only [k, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    rw [this]
    have hc : (A.card : ℝ) - n = cardErr p z := by
      rw [card_overlapChosen, cardErr, sum_sub_distrib, hsum]
    rw [hc]; exact habs _ hcard
  obtain ⟨A', hA', hc', hle⟩ := exists_balanced n k A (overlapChosen_subset z) hk
  have hV0 : 0 ≤ V := by
    have := hV 1 one_ne_zero
    have : 0 ≤ fracOverlap p 1 := sum_nonneg fun q _ =>
      mul_nonneg (hp q.1).1 (by linarith [(hp q.2).2])
    linarith
  have hbound : ∀ d, (Overlap A' (I \ A') d : ℝ) ≤ V + 2 * e := by
    intro d
    by_cases hd : d = 0
    · have : Overlap A' (I \ A') d = 0 := by
        rw [Overlap, card_eq_zero, filter_eq_empty_iff]
        rintro ⟨a, b⟩ hab hab'
        simp only [Finset.product_eq_sprod, mem_product, Finset.mem_sdiff] at hab
        exact hab.2.2 (by rw [show b = a by simp only at hab'; omega]; exact hab.1)
      rw [this]; push_cast; linarith
    · have h1 : (Overlap A' (I \ A') d : ℝ) ≤ Overlap A (I \ A) d + k := by
        exact_mod_cast hle d
      rw [overlap_overlapChosen] at h1
      have h2 : fracOverlap (bitVal z) d = fracOverlap p d + lagErr p d z := by rw [lagErr]; ring
      have h3 := (abs_le.1 (habs _ (hlag d hd))).2
      linarith [hV d hd]
  have hM : M n ≤ ⌊V + 2 * e⌋₊ := by
    have hcI : (I \ A').card = n := by
      rw [card_sdiff_of_subset hA', Int.card_Icc]; omega
    refine (minOverlap_le_maxOverlap disjoint_sdiff (union_sdiff_of_subset hA')
      (by rw [hc', hcI])).trans (maxOverlap_le_of_forall fun d => Nat.le_floor (hbound d))
  calc (M n : ℝ) ≤ ⌊V + 2 * e⌋₊ := by exact_mod_cast hM
    _ ≤ V + 2 * e := Nat.floor_le (by linarith)

end Splitting

/-! ### 4. A rational step function as a fractional splitting -/

section StepFunction

variable {N : ℕ} (D : ℕ) (a : Fin N → ℕ)

/-- `T s = Σ_{i - i' = s} a_i (D - a_{i'})`: the step function's overlap at the cell shift `s`,
in units of `(cell width) / D²`. -/
def stepT (s : ℤ) : ℝ := ∑ q ∈ lagPairs N s, (a q.1 : ℝ) * ((D : ℝ) - a q.2)

/-- The fractional splitting of `N k` positions in cells of `k`: position `u + k i` has weight
`a_i / D`. -/
noncomputable def stepWeights (k : ℕ) (j : Fin (N * k)) : ℝ :=
  (a (finProdFinEquiv.symm j).1 : ℝ) / D

lemma stepWeights_apply (k : ℕ) (x : Fin N × Fin k) :
    stepWeights D a k (finProdFinEquiv x) = (a x.1 : ℝ) / D := by
  simp [stepWeights]

/-- For fixed `u` and `d`, exactly one `u' ∈ [0, k)` has `k ∣ d - u + u'`. -/
lemma sum_fin_dvd_indicator (k : ℕ) (hk : 0 < k) (c : ℤ) :
    ∑ u' : Fin k, (if (k : ℤ) ∣ c + u' then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_boole]
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have h0 := Int.emod_nonneg (-c) hk'
  have h1 := Int.emod_lt_of_pos (-c) (by exact_mod_cast hk : (0 : ℤ) < k)
  set w := (-c) % k
  have key : ∀ u' : Fin k, (k : ℤ) ∣ c + u' ↔ (u' : ℤ) = w := by
    intro u'
    have hu : ((u' : ℕ) : ℤ) % k = u' := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u'.2)
    constructor
    · intro h
      have : (-c) ≡ u' [ZMOD k] := (Int.modEq_iff_dvd).2 (by simpa [sub_neg_eq_add, add_comm] using h)
      rw [Int.ModEq] at this
      rw [← hu, ← this]
    · intro h
      have : (-c) ≡ u' [ZMOD k] := by rw [Int.ModEq, hu, h]
      simpa [sub_neg_eq_add, add_comm] using (Int.modEq_iff_dvd).1 this
  have : (univ.filter fun u' : Fin k => (k : ℤ) ∣ c + u') = {⟨w.toNat, by omega⟩} := by
    ext u'
    simp only [mem_filter, mem_univ, true_and, mem_singleton, key, Fin.ext_iff]
    omega
  rw [this, card_singleton, Nat.cast_one]

lemma sum_stepCells_le (k : ℕ) (hk : 0 < k) (hD : 0 < D) {V : ℝ} (hT : ∀ s, stepT D a s ≤ V)
    (hV : 0 ≤ V) (c : ℤ) :
    ∑ i : Fin N, ∑ i' : Fin N, (if (k : ℤ) * ((i : ℤ) - i') = c then
      (a i : ℝ) / D * (1 - (a i' : ℝ) / D) else 0) ≤
      (if (k : ℤ) ∣ c then 1 else 0) * (V / (D : ℝ) ^ 2) := by
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  by_cases hdiv : (k : ℤ) ∣ c
  · obtain ⟨t, rfl⟩ := hdiv
    rw [if_pos (dvd_mul_right _ _), one_mul]
    have hcond : ∀ i i' : Fin N, ((k : ℤ) * ((i : ℤ) - i') = k * t ↔ (i : ℤ) - i' = t) :=
      fun i i' => ⟨fun h => mul_left_cancel₀ hk' h, fun h => by rw [h]⟩
    simp only [hcond]
    have : ∑ i : Fin N, ∑ i' : Fin N, (if (i : ℤ) - i' = t then
        (a i : ℝ) / D * (1 - (a i' : ℝ) / D) else 0) = stepT D a t / (D : ℝ) ^ 2 := by
      rw [← Fintype.sum_prod_type' (fun (i i' : Fin N) => if ((i : ℕ) : ℤ) - (i' : ℕ) = t then
        (a i : ℝ) / D * (1 - (a i' : ℝ) / D) else 0), ← sum_filter, stepT, sum_div]
      refine sum_congr rfl fun q _ => ?_
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (hT t) (by positivity)
  · rw [if_neg hdiv, zero_mul]
    refine le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun i' _ => if_neg fun h => hdiv ?_)
    exact ⟨_, h.symm⟩

/-- **The fractional overlap of a step function** at any lag is at most `k V / D²`, where `V`
bounds all the cell-shift overlaps `T s`. -/
theorem fracOverlap_stepWeights_le (k : ℕ) (hk : 0 < k) (hD : 0 < D) {V : ℝ}
    (hT : ∀ s, stepT D a s ≤ V) (hV : 0 ≤ V) (d : ℤ) :
    fracOverlap (stepWeights D a k) d ≤ k * V / (D : ℝ) ^ 2 := by
  set e : Fin N × Fin k ≃ Fin (N * k) := finProdFinEquiv
  set F : Fin N → Fin k → Fin N → Fin k → ℝ := fun i u i' u' =>
    if (k : ℤ) * ((i : ℤ) - i') = d - u + u' then (a i : ℝ) / D * (1 - (a i' : ℝ) / D) else 0
  have hval : ∀ x : Fin N × Fin k, ((e x : ℕ) : ℤ) = x.2 + k * x.1 := fun x => by
    simp [e, finProdFinEquiv_apply_val]
  have h1 : fracOverlap (stepWeights D a k) d = ∑ i, ∑ u, ∑ i', ∑ u', F i u i' u' := by
    rw [fracOverlap, lagPairs, sum_filter, Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv e (fun x => ∑ j' : Fin (N * k), if ((e x : ℕ) : ℤ) - (j' : ℕ) = d then
      stepWeights D a k (e x) * (1 - stepWeights D a k j') else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
    rw [← Fintype.sum_equiv e (fun y => if ((e (i, u) : ℕ) : ℤ) - ((e y : ℕ) : ℤ) = d then
      stepWeights D a k (e (i, u)) * (1 - stepWeights D a k (e y)) else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i' _ => sum_congr rfl fun u' _ => ?_
    simp only [F, hval]
    rw [show e (i, u) = finProdFinEquiv (i, u) from rfl, show e (i', u') = finProdFinEquiv (i', u')
      from rfl, stepWeights_apply, stepWeights_apply]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  have h2 : ∑ i, ∑ u, ∑ i', ∑ u', F i u i' u' = ∑ u, ∑ u', ∑ i, ∑ i', F i u i' u' := by
    calc ∑ i, ∑ u, ∑ i', ∑ u', F i u i' u' = ∑ u, ∑ i, ∑ i', ∑ u', F i u i' u' := sum_comm
      _ = ∑ u, ∑ i, ∑ u', ∑ i', F i u i' u' :=
          sum_congr rfl fun u _ => sum_congr rfl fun i _ => sum_comm
      _ = ∑ u, ∑ u', ∑ i, ∑ i', F i u i' u' := sum_congr rfl fun u _ => sum_comm
  rw [h1, h2]
  calc ∑ u : Fin k, ∑ u' : Fin k, ∑ i, ∑ i', F i u i' u'
      ≤ ∑ u : Fin k, ∑ u' : Fin k, (if (k : ℤ) ∣ (d - u) + u' then 1 else 0) * (V / (D : ℝ) ^ 2) :=
        sum_le_sum fun u _ => sum_le_sum fun u' _ => sum_stepCells_le D a k hk hD hT hV _
    _ = ∑ u : Fin k, (V / (D : ℝ) ^ 2) := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_mul, sum_fin_dvd_indicator k hk, one_mul]
    _ = k * V / (D : ℝ) ^ 2 := by simp [mul_div_assoc]

lemma sum_stepWeights (k : ℕ) (hD : 0 < D) :
    ∑ j, stepWeights D a k j = k * (∑ i, (a i : ℝ)) / D := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun x => stepWeights D a k (finProdFinEquiv x)) _
    (fun _ => rfl), Fintype.sum_prod_type]
  simp only [stepWeights_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun i _ => by ring

end StepFunction

/-! ### 5. The upper bound for `limsup M(n)/n` -/

section Limsup

open Erdos36 AquiferMemo Filter

lemma minOverlap_le_of_frac' {m n : ℕ} (hm : m = 2 * n) (hn : 0 < n) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsum : ∑ j, p j = n) {V e : ℝ}
    (hV : ∀ d : ℤ, d ≠ 0 → fracOverlap p d ≤ V) (he : 0 ≤ e)
    (he4 : 51 * ((2 * n : ℕ) : ℝ) ^ 3 ≤ e ^ 4) : (M n : ℝ) ≤ V + 2 * e := by
  subst hm
  exact minOverlap_le_of_frac hn hp hsum hV he he4

/-- **Swinnerton-Dyer's upper bound for a rational step function.** If `0 ≤ a_i ≤ D` on `N` cells,
`2 Σ a_i = N D`, and `V` bounds every cell-shift overlap `T s = Σ_{i - i' = s} a_i (D - a_{i'})`,
then `limsup M(n)/n ≤ 2V / (N D²)`. -/
theorem limsup_minOverlapQuotient_le_step {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (a : Fin N → ℕ)
    (ha : ∀ i, a i ≤ D) (hsum : 2 * ∑ i, a i = N * D) {V : ℝ} (hT : ∀ s, stepT D a s ≤ V)
    (hV : 0 ≤ V) : atTop.limsup MinOverlapQuotient ≤ 2 * V / (N * (D : ℝ) ^ 2) := by
  set c := 2 * V / (N * (D : ℝ) ^ 2)
  have key : ∀ r : ℕ, 0 < r → atTop.limsup MinOverlapQuotient ≤ c + 6 / r := by
    intro r hr
    set q := 2 * N * r
    set k := 16 * N ^ 3 * r ^ 4
    set n := 8 * N ^ 4 * r ^ 4
    have hk : 0 < k := by positivity
    have hn : 0 < n := by positivity
    have hm : N * k = 2 * n := by simp only [k, n]; ring
    have hq : ((2 * n : ℕ) : ℝ) = (q : ℝ) ^ 4 := by simp only [q, n]; push_cast; ring
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hp : ∀ j, 0 ≤ stepWeights D a k j ∧ stepWeights D a k j ≤ 1 := fun j => by
      have := ha (finProdFinEquiv.symm j).1
      refine ⟨by unfold stepWeights; positivity, ?_⟩
      unfold stepWeights
      rw [div_le_one hD']; exact_mod_cast this
    have hs : ∑ j, stepWeights D a k j = n := by
      rw [sum_stepWeights D a k hD]
      have : (2 : ℝ) * ∑ i, (a i : ℝ) = N * D := by exact_mod_cast hsum
      have hn' : (n : ℝ) = N * k / 2 := by
        have : (N : ℝ) * k = 2 * n := by exact_mod_cast hm
        rw [eq_div_iff two_ne_zero]; linarith
      rw [hn']
      field_simp
      nlinarith
    have hM := minOverlap_le_of_frac' hm hn hp hs (V := k * V / (D : ℝ) ^ 2) (e := 3 * (q : ℝ) ^ 3)
      (fun d _ => fracOverlap_stepWeights_le D a k hk hD hT hV d) (by positivity)
      (by rw [hq]; nlinarith [pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) 12])
    have hlim := limsup_minOverlapQuotient_le hn
    refine hlim.trans ?_
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hnpos]
    have hkn : (k : ℝ) = 2 * n / N := by
      have : (N : ℝ) * k = 2 * n := by exact_mod_cast hm
      field_simp; linarith
    have hqn : (q : ℝ) ^ 4 = 2 * n := by rw [← hq]; push_cast; ring
    have hq0 : (0 : ℝ) < q := by positivity
    have hr' : (q : ℝ) = 2 * N * r := by simp only [q]; push_cast; ring
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    -- M n ≤ k V / D² + 6 q³ = c n + 6 q³ and 6 q³ ≤ (6 / r) n
    have h1 : (k : ℝ) * V / (D : ℝ) ^ 2 = c * n := by
      simp only [c]; rw [hkn]; field_simp
    have h2 : 2 * (3 * (q : ℝ) ^ 3) ≤ 6 / r * n := by
      rw [show (n : ℝ) = (q : ℝ) ^ 4 / 2 by linarith, hr']
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      have h3 : (0 : ℝ) ≤ (2 * N * r) ^ 3 := by positivity
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h4 : ((2 : ℝ) * N * r) ^ 4 = (2 * N * r) ^ 3 * (2 * N * r) := by ring
      rw [h4]
      nlinarith [mul_nonneg h3 (by nlinarith : (0 : ℝ) ≤ 6 * N * r - 6 * r)]
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (6 / ε)
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
  refine (key r (by exact_mod_cast hr0)).trans ?_
  have : 6 / (r : ℝ) ≤ ε := by rw [div_le_iff₀ hr0]; rw [div_lt_iff₀ hε] at hr; linarith
  linarith

end Limsup

/-! ### 6. Computing `T s` from a list -/

section ListCompute

/-- The sum of a `zipWith` as a sum over indices. -/
lemma list_sum_zipWith_eq (f : ℕ → ℕ → ℕ) : ∀ X Y : List ℕ,
    (List.zipWith f X Y).sum = ∑ j ∈ range (min X.length Y.length), f (X.getD j 0) (Y.getD j 0)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: X, y :: Y => by
    rw [List.zipWith_cons_cons, List.sum_cons, list_sum_zipWith_eq f X Y, List.length_cons,
      List.length_cons, Nat.succ_min_succ, sum_range_succ']
    simp [add_comm]

lemma list_getD_drop (L : List ℕ) (s j : ℕ) : (L.drop s).getD j 0 = L.getD (j + s) 0 := by
  simp [List.getD_eq_getElem?_getD, add_comm]

lemma list_getD_le (L : List ℕ) (D : ℕ) (hL : ∀ x ∈ L, x ≤ D) (j : ℕ) : L.getD j 0 ≤ D := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[j]? with
  | none => simp
  | some x => exact hL x (List.mem_of_getElem? h)

/-- `T s` for `s ≥ 0`, from the list of heights. -/
lemma stepT_natCast (L : List ℕ) (D : ℕ) (hL : ∀ x ∈ L, x ≤ D) (s : ℕ) :
    stepT D (fun i : Fin L.length => L.getD i 0) (s : ℤ) =
      ((List.zipWith (fun x y => x * (D - y)) (L.drop s) L).sum : ℝ) := by
  rw [stepT, list_sum_zipWith_eq, List.length_drop, min_eq_left (Nat.sub_le _ _), Nat.cast_sum]
  refine Finset.sum_bij' (fun q _ => (q.2 : ℕ))
    (fun j hj => (⟨j + s, by have := mem_range.1 hj; omega⟩,
      ⟨j, by have := mem_range.1 hj; omega⟩)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    have := q.1.2
    rw [mem_range]; omega
  · intro j hj
    simp only [lagPairs, mem_filter, mem_univ, true_and]
    push_cast; ring
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    exact Prod.ext (Fin.ext (by simp; omega)) rfl
  · intro j hj; rfl
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    have h1 : (q.1 : ℕ) = q.2 + s := by omega
    rw [list_getD_drop, ← h1, Nat.cast_mul, Nat.cast_sub (list_getD_le L D hL _)]

/-- `T (-s)` for `s ≥ 0`, from the list of heights. -/
lemma stepT_neg_natCast (L : List ℕ) (D : ℕ) (hL : ∀ x ∈ L, x ≤ D) (s : ℕ) :
    stepT D (fun i : Fin L.length => L.getD i 0) (-(s : ℤ)) =
      ((List.zipWith (fun x y => x * (D - y)) L (L.drop s)).sum : ℝ) := by
  rw [stepT, list_sum_zipWith_eq, List.length_drop, min_eq_right (Nat.sub_le _ _), Nat.cast_sum]
  refine Finset.sum_bij' (fun q _ => (q.1 : ℕ))
    (fun j hj => (⟨j, by have := mem_range.1 hj; omega⟩,
      ⟨j + s, by have := mem_range.1 hj; omega⟩)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    have := q.2.2
    rw [mem_range]; omega
  · intro j hj
    simp only [lagPairs, mem_filter, mem_univ, true_and]
    push_cast; ring
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    exact Prod.ext rfl (Fin.ext (by simp; omega))
  · intro j hj; rfl
  · intro q hq
    simp only [lagPairs, mem_filter, mem_univ, true_and] at hq
    have h1 : (q.2 : ℕ) = q.1 + s := by omega
    rw [list_getD_drop, ← h1, Nat.cast_mul, Nat.cast_sub (list_getD_le L D hL _)]

end ListCompute

end AquiferMemo
