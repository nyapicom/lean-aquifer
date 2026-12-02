/-
Statements from formal-conjectures (FormalConjectures/ErdosProblems/36.lean, Apache-2.0):
`minimum_overlap.variants.upper.haugland_1996`, `haugland_2022` and `erdos_36.variants.exists`.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12 (log: dogfood/log/2026-12-02-erdos36-haugland.md).
-/
import FormalConjectures.ErdosProblems.«36»
import AquiferMemo.Overlap

/-
Proof sketch. A rational step function: heights a_i / D (0 ≤ a_i ≤ D, 2 Σ a = N D) on N cells.
T_s = Σ_i a_i (D - a_{i-s}); V = max_{|s| < N} T_s. Claim: limsup M(n)/n ≤ 2V/(N D²).
1. Bernoulli layer (finite sums): independent coordinates z_i ∈ {0,1} with P(z_i = 1) = p_i.
   E[Π g_i(z_i)] = Π E g_i; functions of disjoint coordinate sets are independent; some z has
   f z ≤ E f; a sum of k independent centred terms bounded by 1 has E (Σ)^4 ≤ 3k².
2. Rounding: for p : Fin m → [0,1] and a lag d ≠ 0, err_d(z) = Σ_j (z_j (1 - z_{j-d}) - p_j (1 - p_{j-d})).
   Splitting j by the parity of ⌊j/|d|⌋ gives two independent sums: E err_d^4 ≤ 8·2·3m² ≤ 48 m².
   Also E (Σ z - Σ p)^4 ≤ 3m². Summing over the < 2m lags: some z has every error ≤ (100 m³)^{1/4}.
3. Balance |A| = n by moving ≤ (100 m³)^{1/4} points (each move changes each overlap by ≤ 1).
4. Cells of size k (n = N k / 2): the fractional overlap at d = k s + r is ((k - r) T_s + r T_{s+1}) / D² ≤ k V / D².
5. So M(n)/n ≤ 2V/(ND²) + O(n^{-1/4}) along n = N k / 2, and limsup ≤ inf (memo) gives the claim.
6. Certificate: 95 cells, D = 10⁶ (AlphaEvolve's step function rounded): 2V/(ND²) = 0.3809230872…
-/

namespace Erdos36HauglandDogfood

open Finset

/-! ### 1. Independent Bernoulli coordinates, as finite sums -/

section Bernoulli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability of the outcome `z` when the coordinates are independent with
`P(z i = true) = p i`. -/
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
lemma four_pattern {κ : Type*} {a b c e : κ} (h1 : a = b ∨ a = c ∨ a = e) (h2 : b = a ∨ b = c ∨ b = e)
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
              · exact absurd (four_pattern h1' h2' h3' h4') hP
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

/-! ### 2. Rounding a fractional splitting -/

section Rounding

variable {m : ℕ}

/-- The `0/1` value of a coordinate. -/
def bv (z : Fin m → Bool) (j : Fin m) : ℝ := if z j then 1 else 0

/-- The pairs `(j, j')` of positions with `j - j' = d`. -/
def lagPairs (m : ℕ) (d : ℤ) : Finset (Fin m × Fin m) :=
  univ.filter fun q => (q.1 : ℤ) - q.2 = d

/-- The lag-`d` overlap of a fractional splitting `x` (weight of `A` at each position):
`Σ_{j - j' = d} x_j (1 - x_{j'})`. -/
def fracOverlap (x : Fin m → ℝ) (d : ℤ) : ℝ := ∑ q ∈ lagPairs m d, x q.1 * (1 - x q.2)

/-- The rounding error of `z` at lag `d`. -/
noncomputable def lagErr (p : Fin m → ℝ) (d : ℤ) (z : Fin m → Bool) : ℝ :=
  fracOverlap (bv z) d - fracOverlap p d

/-- The error in the number of chosen positions. -/
noncomputable def cardErr (p : Fin m → ℝ) (z : Fin m → Bool) : ℝ := ∑ j, (bv z j - p j)

lemma bv_mem (z : Fin m → Bool) (j : Fin m) : 0 ≤ bv z j ∧ bv z j ≤ 1 := by
  unfold bv; split_ifs <;> norm_num

lemma bE_bv (p : Fin m → ℝ) (j : Fin m) : bE p (fun z => bv z j) = p j := by
  have e : (fun z : Fin m → Bool => bv z j) =
      fun z => ∏ i, (fun i b => if i = j then (if b then (1 : ℝ) else 0) else 1) i (z i) := by
    funext z; simp [bv]
  rw [e, bE_prod p (fun i b => if i = j then (if b then (1 : ℝ) else 0) else 1),
    Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma dependsOn_bv (j : Fin m) {C : Finset (Fin m)} (hj : j ∈ C) :
    DependsOn (fun z => bv z j) C := fun z z' h => by simp [bv, h j hj]

lemma bE_bv_mul (p : Fin m → ℝ) {j j' : Fin m} (hjj : j ≠ j') :
    bE p (fun z => bv z j * (1 - bv z j')) = p j * (1 - p j') := by
  have h2 : DependsOn (fun z => 1 - bv z j') ({j}ᶜ) := fun z z' h => by
    simp [bv, h j' (by simpa using Ne.symm hjj)]
  rw [bE_mul_of_dependsOn (dependsOn_bv j (mem_singleton_self j)) h2, bE_bv]
  have : bE p (fun z => 1 - bv z j') = 1 - p j' := by
    have := bE_add p (fun _ => 1) (fun z => (-1) * bv z j')
    simp only [bE_const_mul, bE_one, bE_bv] at this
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
  set Z : Fin m × Fin m → (Fin m → Bool) → ℝ := fun q z => bv z q.1 * (1 - bv z q.2) - p q.1 * (1 - p q.2)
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
    simp [Z, bv, h q.1 (by simp), h q.2 (by simp)]
  have hmean : ∀ q ∈ lagPairs m d, bE p (Z q) = 0 := by
    intro q hq
    have := bE_add p (fun z => bv z q.1 * (1 - bv z q.2)) (fun _ => (-(p q.1 * (1 - p q.2))) * 1)
    simp only [bE_const_mul, bE_one, bE_bv_mul p (hne q hq)] at this
    simpa [Z, sub_eq_add_neg] using this
  have hbound : ∀ q : Fin m × Fin m, ∀ z, |Z q z| ≤ 1 := by
    intro q z
    have := bv_mem z q.1; have := bv_mem z q.2; have := hp q.1; have := hp q.2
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
  have := bE_sum_pow_four_le hp (univ : Finset (Fin m)) (fun j z => bv z j - p j)
    (fun j => {j}) (fun j _ z z' h => by simp [bv, h j (mem_singleton_self j)])
    (fun j _ k _ hjk => disjoint_singleton.2 hjk)
    (fun j _ => by
      have := bE_add p (fun z => bv z j) (fun _ => (-p j) * 1)
      simp only [bE_const_mul, bE_one, bE_bv] at this
      simpa [sub_eq_add_neg] using this)
    (fun j _ z => by
      have := bv_mem z j; have := hp j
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

end Erdos36HauglandDogfood
