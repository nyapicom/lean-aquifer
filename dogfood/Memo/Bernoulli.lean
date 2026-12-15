/-
Memo entries: independent Bernoulli coordinates as finite sums (Aquifer dogfooding, 2026-12).
From the proof of Erdős 36 `minimum_overlap.variants.upper.haugland_1996` (dogfood/Erdos36Haugland.lean):
the probabilistic method without measure theory. Expectations over `ι → Bool` with independent
coordinates, independence of functions of disjoint coordinate sets, "some outcome is at most the
expectation", and the fourth moment of a sum of independent centred bounded terms.
Apache-2.0.
-/
import Mathlib

namespace AquiferMemo

open Finset

/-! ### 1. Independent Bernoulli coordinates, as finite sums -/

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability of the outcome `z` when the coordinates are independent with
`P(z i = true) = p i` (the random subset `{i | z i}` keeps each `i` with probability `p i`;
for subsets of a finset with one `p`, weighted sums over the powerset, see `wt`). -/
noncomputable def bw (p : ι → ℝ) (z : ι → Bool) : ℝ := ∏ i, if z i then p i else 1 - p i

/-- Expectation of `f` under independent Bernoulli coordinates. -/
noncomputable def bE (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ z, bw p z * f z

lemma bw_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (z : ι → Bool) : 0 ≤ bw p z :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [hp i]

/-- **Expectation of a product of functions of single coordinates** is the product of the
expectations. -/
lemma bE_prod (p : ι → ℝ) (g : ι → Bool → ℝ) :
    bE p (fun z => ∏ i, g i (z i)) = ∏ i, (p i * g i true + (1 - p i) * g i false) := by
  unfold bE bw
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if b then p i else 1 - p i) * g i b)]
  simp [Fintype.sum_bool]

/-- Over any finite index type, the Bernoulli weights sum to `1`. -/
lemma sum_prod_ite_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ → ℝ) :
    ∑ v : κ → Bool, ∏ i, (if v i then q i else 1 - q i) = 1 := by
  have h := bE_prod (ι := κ) q (fun _ _ => (1 : ℝ))
  simpa [bE, bw] using h

lemma bE_one (p : ι → ℝ) : bE p (fun _ => 1) = 1 := by
  unfold bE bw
  simpa using sum_prod_ite_eq_one p

lemma bE_add (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bE p (fun z => f z + g z) = bE p f + bE p g := by
  simp [bE, mul_add, sum_add_distrib]

lemma bE_sum (p : ι → ℝ) {κ : Type*} (S : Finset κ) (f : κ → (ι → Bool) → ℝ) :
    bE p (fun z => ∑ a ∈ S, f a z) = ∑ a ∈ S, bE p (f a) := by
  simp only [bE, mul_sum]
  exact sum_comm

lemma bE_const_mul (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    bE p (fun z => c * f z) = c * bE p f := by
  simp [bE, mul_sum, mul_left_comm]

lemma bE_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f g : (ι → Bool) → ℝ}
    (h : ∀ z, f z ≤ g z) : bE p f ≤ bE p g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (bw_nonneg hp z)

lemma bE_le_of_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ z, f z ≤ c) : bE p f ≤ c := by
  have := bE_mono hp (g := fun _ => c * 1) (by simpa using h)
  rwa [bE_const_mul, bE_one, mul_one] at this

lemma abs_bE_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ z, |f z| ≤ c) : |bE p f| ≤ c := by
  rw [abs_le]
  constructor
  · have := bE_le_of_le hp (f := fun z => -f z) (c := c) fun z => by linarith [(abs_le.1 (h z)).1]
    have e : bE p (fun z => -f z) = -bE p f := by
      simpa using bE_const_mul p (-1) f
    linarith
  · exact bE_le_of_le hp fun z => (abs_le.1 (h z)).2

/-- **Some outcome is at most the expectation.** -/
lemma exists_le_bE {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (f : (ι → Bool) → ℝ) :
    ∃ z, f z ≤ bE p f := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∑ z, bw p z = 1 := by simpa [bE] using bE_one p
  obtain ⟨z₀, -, hz₀⟩ : ∃ z ∈ (univ : Finset (ι → Bool)), 0 < bw p z := by
    by_contra h
    push_neg at h
    have : ∑ z, bw p z ≤ 0 := sum_nonpos fun z hz => h z hz
    linarith
  have hpos : 0 < ∑ z, bw p z * (f z - bE p f) :=
    sum_pos' (fun z _ => mul_nonneg (bw_nonneg hp z) (by linarith [hcon z]))
      ⟨z₀, mem_univ _, mul_pos hz₀ (by linarith [hcon z₀])⟩
  have hzero : ∑ z, bw p z * (f z - bE p f) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    simp [bE]
  linarith

/-- `f` depends only on the coordinates in `C`. -/
def DependsOn (f : (ι → Bool) → ℝ) (C : Finset ι) : Prop :=
  ∀ z z', (∀ i ∈ C, z i = z' i) → f z = f z'

lemma DependsOn.mono {f : (ι → Bool) → ℝ} {C C' : Finset ι} (h : DependsOn f C) (hC : C ⊆ C') :
    DependsOn f C' := fun z z' hz => h z z' fun i hi => hz i (hC hi)

lemma DependsOn.mul {f g : (ι → Bool) → ℝ} {C : Finset ι} (hf : DependsOn f C)
    (hg : DependsOn g C) : DependsOn (fun z => f z * g z) C := fun z z' hz => by
  simp only [hf z z' hz, hg z z' hz]

/-- **Independence of disjoint coordinate sets.** -/
lemma bE_mul_of_dependsOn {p : ι → ℝ} {f g : (ι → Bool) → ℝ} {C : Finset ι}
    (hf : DependsOn f C) (hg : DependsOn g Cᶜ) :
    bE p (fun z => f z * g z) = bE p f * bE p g := by
  set φ := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ C) (fun _ => Bool)).symm
  set wa : ({i // i ∈ C} → Bool) → ℝ := fun u => ∏ i, if u i then p i else 1 - p i
  set wb : ({i // i ∉ C} → Bool) → ℝ := fun v => ∏ i, if v i then p i else 1 - p i
  have hw : ∀ u v, bw p (φ (u, v)) = wa u * wb v := by
    intro u v
    rw [bw, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ C)
      (fun i => if φ (u, v) i then p i else 1 - p i)]
    congr 1
    · simp only [φ, Equiv.piEquivPiSubtypeProd, wa]
      refine Finset.prod_congr ?_ fun x _ => ?_
      · ext x; simp
      · simp [x.2]
    · simp only [φ, Equiv.piEquivPiSubtypeProd, wb]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [x.2]
  obtain ⟨v₀⟩ : Nonempty ({i // i ∉ C} → Bool) := ⟨fun _ => false⟩
  obtain ⟨u₀⟩ : Nonempty ({i // i ∈ C} → Bool) := ⟨fun _ => false⟩
  have hF : ∀ u v, f (φ (u, v)) = f (φ (u, v₀)) := fun u v =>
    hf _ _ fun i hi => by simp [φ, Equiv.piEquivPiSubtypeProd, hi]
  have hG : ∀ u v, g (φ (u, v)) = g (φ (u₀, v)) := fun u v =>
    hg _ _ fun i hi => by
      rw [mem_compl] at hi
      simp [φ, Equiv.piEquivPiSubtypeProd, hi]
  have split : ∀ h : (ι → Bool) → ℝ, bE p h = ∑ u, ∑ v, wa u * wb v * h (φ (u, v)) := by
    intro h
    rw [bE, ← Fintype.sum_equiv φ (fun x => bw p (φ x) * h (φ x)) _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [hw]
  have hsa : ∑ u, wa u = 1 := sum_prod_ite_eq_one _
  have hsb : ∑ v, wb v = 1 := sum_prod_ite_eq_one _
  rw [split, split f, split g]
  simp only [hF, hG]
  have e1 : ∑ u, ∑ v, wa u * wb v * (f (φ (u, v₀)) * g (φ (u₀, v))) =
      (∑ u, wa u * f (φ (u, v₀))) * ∑ v, wb v * g (φ (u₀, v)) := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have e2 : ∑ u, ∑ v, wa u * wb v * f (φ (u, v₀)) = ∑ u, wa u * f (φ (u, v₀)) := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← mul_sum, hsb]
    ring
  have e3 : ∑ u, ∑ v, wa u * wb v * g (φ (u₀, v)) = ∑ v, wb v * g (φ (u₀, v)) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul, ← sum_mul, hsa]
    ring
  rw [e1, e2, e3]

/-- Four indices each equal to another one pair up in one of three ways. -/
lemma four_index_pattern {κ : Type*} {a b c e : κ} (h1 : a = b ∨ a = c ∨ a = e) (h2 : b = a ∨ b = c ∨ b = e)
    (h3 : c = a ∨ c = b ∨ c = e) (h4 : e = a ∨ e = b ∨ e = c) :
    (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    rcases h4 with h4 | h4 | h4 <;> subst_vars <;> aesop

/-- **Fourth moment of a sum of independent centred bounded terms.** If the `Z a` (`a ∈ S`) depend
on pairwise disjoint coordinate sets, have mean `0` and `|Z a| ≤ 1`, then `E (Σ Z)⁴ ≤ 3 |S|²`. -/
lemma bE_sum_pow_four_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {κ : Type*} [DecidableEq κ]
    (S : Finset κ) (Z : κ → (ι → Bool) → ℝ) (C : κ → Finset ι)
    (hdep : ∀ a ∈ S, DependsOn (Z a) (C a))
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (C a) (C b))
    (hmean : ∀ a ∈ S, bE p (Z a) = 0) (hbound : ∀ a ∈ S, ∀ z, |Z a z| ≤ 1) :
    bE p (fun z => (∑ a ∈ S, Z a z) ^ 4) ≤ 3 * (S.card : ℝ) ^ 2 := by
  set T : κ → κ → κ → κ → ℝ := fun a b c e => bE p (fun z => Z a z * (Z b z * Z c z * Z e z))
  -- a term vanishes when its first index is not repeated
  have hzero : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a ≠ b → a ≠ c → a ≠ e → T a b c e = 0 := by
    intro a ha b hb c hc e he hab hac hae
    have hd : ∀ x ∈ S, x ≠ a → DependsOn (Z x) (C a)ᶜ := fun x hx hxa =>
      (hdep x hx).mono fun i hi => mem_compl.2 fun hia =>
        Finset.disjoint_left.1 (hdisj x hx a ha hxa) hi hia
    have := bE_mul_of_dependsOn (p := p) (hdep a ha)
      (((hd b hb (Ne.symm hab)).mul (hd c hc (Ne.symm hac))).mul (hd e he (Ne.symm hae)))
    simp only [T, this, hmean a ha, zero_mul]
  have hT1 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, |T a b c e| ≤ 1 := by
    intro a ha b hb c hc e he
    refine abs_bE_le hp fun z => ?_
    rw [abs_mul, abs_mul, abs_mul]
    have := hbound a ha z; have := hbound b hb z; have := hbound c hc z; have := hbound e he z
    have h0 := abs_nonneg (Z a z); have := abs_nonneg (Z b z); have := abs_nonneg (Z c z)
    have := abs_nonneg (Z e z)
    calc |Z a z| * (|Z b z| * |Z c z| * |Z e z|) ≤ 1 * (1 * 1 * 1) := by gcongr
      _ = 1 := by norm_num
  have hT : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S,
      T a b c e ≤ (if a = b ∧ c = e then 1 else 0) + (if a = c ∧ b = e then 1 else 0) +
        (if a = e ∧ b = c then 1 else 0) := by
    intro a ha b hb c hc e he
    have h1 := (abs_le.1 (hT1 a ha b hb c hc e he)).2
    have hR : 0 ≤ (if a = b ∧ c = e then (1 : ℝ) else 0) + (if a = c ∧ b = e then 1 else 0) +
        (if a = e ∧ b = c then 1 else 0) := by split_ifs <;> norm_num
    by_cases hP : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
    · have : (1 : ℝ) ≤ (if a = b ∧ c = e then 1 else 0) + (if a = c ∧ b = e then 1 else 0) +
          (if a = e ∧ b = c then 1 else 0) := by
        rcases hP with h | h | h <;> simp only [h, if_true, and_self] <;> split_ifs <;> norm_num
      linarith
    · have Tb : T a b c e = T b a c e := by simp only [T]; congr 1; funext z; ring
      have Tc : T a b c e = T c a b e := by simp only [T]; congr 1; funext z; ring
      have Te : T a b c e = T e a b c := by simp only [T]; congr 1; funext z; ring
      have key : T a b c e = 0 := by
        by_cases h1' : a = b ∨ a = c ∨ a = e
        · by_cases h2' : b = a ∨ b = c ∨ b = e
          · by_cases h3' : c = a ∨ c = b ∨ c = e
            · by_cases h4' : e = a ∨ e = b ∨ e = c
              · exact absurd (four_index_pattern h1' h2' h3' h4') hP
              · push_neg at h4'
                rw [Te]; exact hzero e he a ha b hb c hc h4'.1 h4'.2.1 h4'.2.2
            · push_neg at h3'
              rw [Tc]; exact hzero c hc a ha b hb e he h3'.1 h3'.2.1 h3'.2.2
          · push_neg at h2'
            rw [Tb]; exact hzero b hb a ha c hc e he h2'.1 h2'.2.1 h2'.2.2
        · push_neg at h1'
          exact hzero a ha b hb c hc e he h1'.1 h1'.2.1 h1'.2.2
      linarith
  have expand : ∀ z, (∑ a ∈ S, Z a z) ^ 4 =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S, Z a z * (Z b z * Z c z * Z e z) := by
    intro z
    rw [pow_succ, pow_succ, pow_succ, pow_one, sum_mul_sum, sum_mul_sum, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun e _ => by ring
  have hE : bE p (fun z => (∑ a ∈ S, Z a z) ^ 4) = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S, T a b c e := by
    simp only [expand, bE_sum, T]
  rw [hE]
  calc ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S, T a b c e
      ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ e ∈ S, ((if a = b ∧ c = e then (1 : ℝ) else 0) +
          (if a = c ∧ b = e then 1 else 0) + (if a = e ∧ b = c then 1 else 0)) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc =>
          sum_le_sum fun e he => hT a ha b hb c hc e he
    _ = 3 * (S.card : ℝ) ^ 2 := by
        simp only [sum_add_distrib, ite_and]
        simp [sum_ite_eq, sum_ite_eq', sum_comm (s := S), sq]
        ring

end Bernoulli

/-! ### 2. Random subsets of a finset (from Erdős 79, dogfood/Erdos79Minimal.lean)

`wt U p S` is the probability of the outcome `S` when each element of `U` is taken
independently with probability `p`: total 1, `P(T ⊆ S) = p ^ #T`, `P(T ∩ S = ∅) = (1 - p) ^ #T`,
first moments of counts, and "some outcome is at most (at least) the mean". -/

section RandomSubset

/-- The probability of the outcome `S` when each element of `U` is taken with probability
`p`. -/
noncomputable def wt {α : Type*} (U : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

/-- The weights `wt U p S = p ^ #S * (1 - p) ^ (#U - #S)` are nonnegative for `0 ≤ p ≤ 1`. -/
theorem wt_nonneg {α : Type*} (U S : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ wt U p S := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The weighted sum over all subsets of `U` (the powerset) of `p ^ #S * (1 - p) ^ (#U - #S)`
is `1`: the probabilities of a random subset sum to one (binomial theorem). -/
theorem sum_wt {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, wt U p S = 1 := by
  simp only [wt]
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

/-- Probability that a random subset of `U` (each element with probability `p`) contains a
fixed `T ⊆ U`: the weighted sum over the subsets `S ⊇ T` is `p ^ #T`. -/
theorem sum_wt_superset {α : Type*} [DecidableEq α] {U T : Finset α} (hT : T ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset with T ⊆ S, wt U p S = p ^ T.card := by
  rw [← mul_one (p ^ T.card), ← sum_wt (U \ T) p, Finset.mul_sum]
  apply Finset.sum_nbij' (fun S => S \ T) (fun R => R ∪ T)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact Finset.sdiff_subset_sdiff hS.1 le_rfl
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
    exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hT, Finset.subset_union_right⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_powerset] at hR
    exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR sdiff_disjoint)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSU, hTS⟩ := hS
    have h1 : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
    have h2 : (U \ T).card = U.card - T.card := Finset.card_sdiff_of_subset hT
    have h3 := Finset.card_le_card hTS
    have h4 := Finset.card_le_card hSU
    simp only [wt, h1, h2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h4
    rw [hm, hk]
    simp only [Nat.add_sub_cancel_left]
    rw [show T.card + k + m - T.card = k + m by omega, Nat.add_sub_cancel_left, pow_add]
    ring

/-- For `S ⊆ U`, the weight of `S` with parameter `p` is the weight of its complement `U \ S`
with parameter `1 - p` (swap the roles of taken and not taken). -/
theorem wt_compl {α : Type*} [DecidableEq α] {U S : Finset α} (hS : S ⊆ U) (p : ℝ) :
    wt U p S = wt U (1 - p) (U \ S) := by
  have h1 : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hS
  have h2 := Finset.card_le_card hS
  simp only [wt, h1, sub_sub_cancel]
  rw [Nat.sub_sub_self h2, mul_comm]

/-- Probability that a random subset of `U` (each element with probability `p`) misses a fixed
`T ⊆ U`: the weighted sum over the subsets `S` disjoint from `T` is `(1 - p) ^ #T`. -/
theorem sum_wt_disjoint {α : Type*} [DecidableEq α] {U T : Finset α} (hT : T ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset with Disjoint T S, wt U p S = (1 - p) ^ T.card := by
  rw [← sum_wt_superset hT (1 - p)]
  apply Finset.sum_nbij' (fun S => U \ S) (fun S => U \ S)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.2 ⟨hT, hS.2⟩⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.sdiff_subset, Finset.disjoint_sdiff.mono_left hS.2⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact wt_compl hS.1 p

/-- **First moment method over random subsets**: some subset `S ⊆ U` has `f S` at most the
weighted average (expectation) `∑ T ⊆ U, wt U p T * f T`. -/
theorem exists_le_sum_wt {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    ∃ S ∈ U.powerset, f S ≤ ∑ T ∈ U.powerset, wt U p T * f T := by
  obtain ⟨S, hS, hmin⟩ := U.powerset.exists_min_image f ⟨∅, Finset.empty_mem_powerset U⟩
  refine ⟨S, hS, ?_⟩
  calc f S = ∑ T ∈ U.powerset, wt U p T * f S := by rw [← Finset.sum_mul, sum_wt, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun T hT =>
      mul_le_mul_of_nonneg_left (hmin T hT) (wt_nonneg U T hp0 hp1)

/-- **First moment method over random subsets**: some subset `S ⊆ U` has `f S` at least the
weighted average (expectation) `∑ T ⊆ U, wt U p T * f T`. -/
theorem exists_sum_wt_le {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Finset α → ℝ) :
    ∃ S ∈ U.powerset, ∑ T ∈ U.powerset, wt U p T * f T ≤ f S := by
  obtain ⟨S, hS, hmax⟩ := U.powerset.exists_max_image f ⟨∅, Finset.empty_mem_powerset U⟩
  refine ⟨S, hS, ?_⟩
  calc _ ≤ ∑ T ∈ U.powerset, wt U p T * f S := Finset.sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_left (hmax T hT) (wt_nonneg U T hp0 hp1)
    _ = f S := by rw [← Finset.sum_mul, sum_wt, one_mul]

/-- Expected number of the sets `τ i` (`i ∈ I`) contained in a random subset `S` of `U` (each
element with probability `p`): `E #{i ∈ I | τ i ⊆ S} = ∑ i ∈ I, p ^ #(τ i)`. First moment for
counting forbidden configurations. -/
theorem sum_wt_mul_card_filter_subset {α ι : Type*} [DecidableEq α] {U : Finset α} (p : ℝ)
    (I : Finset ι) (τ : ι → Finset α) (hτ : ∀ i ∈ I, τ i ⊆ U) :
    ∑ S ∈ U.powerset, wt U p S * (#{i ∈ I | τ i ⊆ S} : ℝ) = ∑ i ∈ I, p ^ (τ i).card := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, sum_wt_superset (hτ i hi)]

/-- Expected number of the sets `τ i` (`i ∈ I`) disjoint from a random subset `S` of `U` (each
element with probability `p`): `E #{i ∈ I | Disjoint (τ i) S} = ∑ i ∈ I, (1 - p) ^ #(τ i)`.
First moment for counting configurations that avoid the random set (independent sets). -/
theorem sum_wt_mul_card_filter_disjoint {α ι : Type*} [DecidableEq α] {U : Finset α} (p : ℝ)
    (I : Finset ι) (τ : ι → Finset α) (hτ : ∀ i ∈ I, τ i ⊆ U) :
    ∑ S ∈ U.powerset, wt U p S * (#{i ∈ I | Disjoint (τ i) S} : ℝ) =
      ∑ i ∈ I, (1 - p) ^ (τ i).card := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, sum_wt_disjoint (hτ i hi)]

/-- `(1 - 1/q) ^ q ≤ 1/2` for every integer `q ≥ 1` (it is at most `exp (-1)`). -/
theorem one_sub_inv_pow_le_half {q : ℕ} (hq : 1 ≤ q) : (1 - 1 / (q : ℝ)) ^ q ≤ 1 / 2 := by
  have h1 := Real.one_sub_div_pow_le_exp_neg (n := q) (t := 1) (by exact_mod_cast hq)
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  linarith

end RandomSubset

/-! ### Exponential moments (from Erdős 82 `variants.F_upper_bound`, dogfood/Erdos82Upper.lean) -/

open Real in
/-- **Moment generating function of a centred coin.** For a `{0,1}` variable `Y` with mean `q`
and `|t| ≤ 1`: `E e^{t(Y - q)} = q e^{t(1-q)} + (1-q) e^{-tq} ≤ e^{t²}`. Multiply over
independent coins for a Hoeffding/Chernoff-type tail `P(∑ (Y_i - q_i) ≤ -a) ≤ e^{-a²/(4N)}`
(take `t = a/(2N)`) without measure theory. -/
theorem coin_mgf_le (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    q * exp (t * (1 - q)) + (1 - q) * exp (t * (0 - q)) ≤ exp (t ^ 2) := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → exp (t * y) ≤ 1 + t * y + t ^ 2 * y ^ 2 ∧
      exp (t * -y) ≤ 1 - t * y + t ^ 2 * y ^ 2 := by
    intro y hy0 hy1
    have hb : ∀ x : ℝ, |x| ≤ |t| * y → exp x ≤ 1 + x + x ^ 2 := by
      intro x hx
      have hx1 : |x| ≤ 1 := hx.trans (by nlinarith [abs_nonneg t])
      have := Real.abs_exp_sub_one_sub_id_le hx1
      linarith [le_abs_self (exp x - 1 - x)]
    refine ⟨?_, ?_⟩
    · have := hb (t * y) (by rw [abs_mul, abs_of_nonneg hy0])
      nlinarith
    · have := hb (t * -y) (by rw [abs_mul, abs_neg, abs_of_nonneg hy0])
      nlinarith
  obtain ⟨h1, -⟩ := key (1 - q) (by linarith) (by linarith)
  obtain ⟨-, h2⟩ := key q hq0 hq1
  rw [zero_sub]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hsum : q * exp (t * (1 - q)) + (1 - q) * exp (t * -q) ≤ 1 + t ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hq0
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - q)
    nlinarith [sq_nonneg t, mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 1 - q)]
  linarith [Real.add_one_le_exp (t ^ 2)]

end AquiferMemo
