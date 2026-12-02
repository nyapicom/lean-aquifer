/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/168.lean, Apache-2.0),
`Erdos168.erdos_168.variants.limit_exists`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12.
-/
import FormalConjectures.ErdosProblems.«168»
import AquiferMemo.Counting

/-
Proof sketch (the limit of F(N)/N exists; Graham–Spencer–Witsenhausen).
Write n = 2^a 3^b m with m coprime to 6 (`core n = m`). Since core (2n) = core (3n) = core n,
the condition "no n, 2n, 3n" only involves numbers with the same core.
1. Fibers: the largest non-ternary subset of {1,…,N} is the sum over the cores m ≤ N of the
   largest non-ternary subsets of the fibers {n ≤ N : core n = m}
   (`sup_card_eq_sum_fiber`, `nonTernary_iff_fiber`).
2. Scaling: the fiber of m is m · {s ≤ N/m : core s = 1}, and scaling keeps "non-ternary",
   so F N = Σ_{m ≤ N, coprime 6 m} h (N / m), h x = largest non-ternary set of 3-smooth s ≤ x.
3. Telescoping: h x = Σ_{t ≤ x} d t with d t = h t - h (t-1) ∈ {0,1}, and d t = 0 unless t is
   3-smooth. Swapping the sums: F N = Σ_{t ≤ N} d t · c (N / t), c y = #{m ≤ y : coprime 6 m}.
4. c y / y → 1/3, c y ≤ y and Σ d t / t ≤ Σ_{a,b} 2^{-a} 3^{-b} < ∞; by dominated convergence
   (Tannery) F N / N → (1/3) Σ d t / t.
-/

open Filter Topology Finset

namespace Erdos168LimitDogfood

open Erdos168 AquiferMemo

/- ### The problem -/

/-- The part of `n` coprime to 6: `n = 2^a 3^b core n`. -/
def core (n : ℕ) : ℕ := ordCompl[3] (ordCompl[2] n)

lemma core_mul (a b : ℕ) : core (a * b) = core a * core b := by
  simp only [core, Nat.ordCompl_mul]

lemma core_two : core 2 = 1 := by
  simp [core, Nat.prime_two.factorization_self]

lemma core_three : core 3 = 1 := by
  have h : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [core, h, Nat.prime_three.factorization_self]

lemma core_two_mul (n : ℕ) : core (2 * n) = core n := by
  rw [core_mul, core_two, one_mul]

lemma core_three_mul (n : ℕ) : core (3 * n) = core n := by
  rw [core_mul, core_three, one_mul]

lemma core_two_pow (a : ℕ) : core (2 ^ a) = 1 := by
  induction a with
  | zero => simp [core]
  | succ a ih => rw [pow_succ, core_mul, ih, core_two]

lemma core_three_pow (b : ℕ) : core (3 ^ b) = 1 := by
  induction b with
  | zero => simp [core]
  | succ b ih => rw [pow_succ, core_mul, ih, core_three]

lemma coprime_core {n : ℕ} (hn : n ≠ 0) : Nat.Coprime 6 (core n) := by
  have h2 : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have h3 : Nat.Coprime 3 (core n) := Nat.coprime_ordCompl Nat.prime_three h2
  have h2' : Nat.Coprime 2 (core n) :=
    Nat.Coprime.coprime_dvd_right (Nat.ordCompl_dvd _ 3) (Nat.coprime_ordCompl Nat.prime_two hn)
  exact show Nat.Coprime (2 * 3) _ from Nat.coprime_mul_iff_left.2 ⟨h2', h3⟩

/-- For `m ≥ 1`: `core m = m` iff `m` is coprime to 6. -/
lemma core_eq_self_iff {m : ℕ} (hm : m ≠ 0) : core m = m ↔ Nat.Coprime 6 m := by
  constructor
  · intro h
    rw [← h]
    exact coprime_core hm
  · intro h
    have h2 : ¬ 2 ∣ m := fun hd => by
      have := Nat.Coprime.coprime_dvd_left (show 2 ∣ 6 by norm_num) h
      exact absurd (Nat.dvd_one.1 (this ▸ Nat.dvd_gcd (dvd_refl 2) hd)) (by norm_num)
    have h3 : ¬ 3 ∣ m := fun hd => by
      have := Nat.Coprime.coprime_dvd_left (show 3 ∣ 6 by norm_num) h
      exact absurd (Nat.dvd_one.1 (this ▸ Nat.dvd_gcd (dvd_refl 3) hd)) (by norm_num)
    have e2 : ordCompl[2] m = m :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_two).2 (Or.inr h2)
    have e3 : ordCompl[3] m = m :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd m Nat.prime_three).2 (Or.inr h3)
    simp only [core, e2, e3]

/-- `core` is idempotent and lands in the numbers coprime to 6. -/
lemma core_pos {n : ℕ} (hn : n ≠ 0) : 0 < core n :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 hn).ne'

lemma core_core (n : ℕ) : core (core n) = core n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [core]
  · exact (core_eq_self_iff (core_pos hn).ne').2 (coprime_core hn)

lemma core_le (n : ℕ) : core n ≤ n :=
  (Nat.ordCompl_le _ 3).trans (Nat.ordCompl_le n 2)

/-- A number with `core s = 1`, scaled by `m` coprime to 6, has core `m`; and every `n` with
core `m` is `m * s` with `core s = 1`. -/
lemma core_eq_iff {n m : ℕ} (hm : core m = m) (hm0 : m ≠ 0) :
    core n = m ↔ ∃ s, core s = 1 ∧ n = s * m := by
  constructor
  · intro h
    have hn : n ≠ 0 := by rintro rfl; simp [core] at h; exact hm0 h.symm
    refine ⟨ordProj[2] n * ordProj[3] (ordCompl[2] n), ?_, ?_⟩
    · rw [core_mul, core_two_pow, core_three_pow]
    · rw [← h, mul_assoc]
      unfold core
      rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
  · rintro ⟨s, hs, rfl⟩
    rw [core_mul, hs, hm, one_mul]

open Classical in
/-- The largest non-ternary subset of `U`. -/
noncomputable def maxNT (U : Finset ℕ) : ℕ := (U.powerset.filter NonTernary).sup card

lemma F_eq_maxNT (N : ℕ) : F N = maxNT (Icc 1 N) := by
  classical
  unfold F maxNT
  congr 1
  ext S
  rw [mem_IntervalNonTernarySets_iff, mem_filter, mem_powerset, and_comm]

/-- "No `n, 2n, 3n`" only involves one fiber of any `f` with `f (2n) = f (3n) = f n`. -/
lemma nonTernary_iff_fiber (f : ℕ → ℕ) (h2 : ∀ n, f (2 * n) = f n) (h3 : ∀ n, f (3 * n) = f n)
    (S : Finset ℕ) : NonTernary S ↔ ∀ i, NonTernary (S.filter (f · = i)) := by
  constructor
  · intro hS i n
    rcases hS n with h | h | h <;> simp [mem_filter, h]
  · intro h n
    by_contra hc
    simp only [not_or, not_not] at hc
    have := h (f n) n
    simp [mem_filter, hc.1, hc.2.1, hc.2.2, h2, h3] at this

lemma nonTernary_image_mul {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ) :
    NonTernary (S.image (· * m)) ↔ NonTernary S := by
  have hinj : Function.Injective (· * m) := mul_left_injective₀ hm
  have hmem : ∀ k, k * m ∈ S.image (· * m) ↔ k ∈ S := fun k => hinj.mem_finset_image
  constructor
  · intro hS n
    have := hS (n * m)
    rwa [show 2 * (n * m) = 2 * n * m by ring, show 3 * (n * m) = 3 * n * m by ring, hmem, hmem,
      hmem] at this
  · intro hS k
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hc.1
    have h2 := hc.2.1
    have h3 := hc.2.2
    rw [show 2 * (n * m) = 2 * n * m by ring, hmem] at h2
    rw [show 3 * (n * m) = 3 * n * m by ring, hmem] at h3
    rcases hS n with h | h | h <;> contradiction

/-- The largest non-ternary set of 3-smooth numbers in `{1, …, x}`. -/
noncomputable def h (x : ℕ) : ℕ := maxNT ((Icc 1 x).filter (core · = 1))

/-- Step 1–2: `F N = Σ_{m ≤ N, coprime 6 m} h (N / m)`. -/
lemma F_eq_sum_h (N : ℕ) :
    F N = ∑ m ∈ (Icc 1 N).filter (Nat.Coprime 6), h (N / m) := by
  classical
  rw [F_eq_maxNT]
  unfold maxNT
  rw [sup_card_eq_sum_fiber NonTernary core (Icc 1 N)
    (nonTernary_iff_fiber core core_two_mul core_three_mul) (fun n => by simp)]
  have himg : (Icc 1 N).image core = (Icc 1 N).filter (Nat.Coprime 6) := by
    ext m
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := by omega
      exact ⟨⟨core_pos hn0, (core_le n).trans hn.2⟩, coprime_core hn0⟩
    · rintro ⟨hm, hc⟩
      exact ⟨m, hm, (core_eq_self_iff (by omega)).2 hc⟩
  rw [himg]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_filter, mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  have hcm : core m = m := (core_eq_self_iff hm0).2 hm.2
  have hfib : (Icc 1 N).filter (core · = m) =
      ((Icc 1 (N / m)).filter (core · = 1)).image (· * m) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image, core_eq_iff hcm hm0]
    constructor
    · rintro ⟨hn, s, hs, rfl⟩
      refine ⟨s, ⟨⟨?_, ?_⟩, hs⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos s with rfl | h
        · simp at hn
        · exact h
      · exact (Nat.le_div_iff_mul_le (by omega)).2 hn.2
    · rintro ⟨s, ⟨hs, hs1⟩, rfl⟩
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le (by omega)).1 hs.2⟩, s, hs1, rfl⟩
      exact Nat.mul_pos (by omega) (by omega)
  rw [hfib, sup_card_image NonTernary (· * m) (mul_left_injective₀ hm0)
    (nonTernary_image_mul hm0)]
  rfl

/-- The increments of `h`. -/
noncomputable def d (t : ℕ) : ℕ := h t - h (t - 1)

lemma h_mono : Monotone h := by
  classical
  intro x y hxy
  unfold h maxNT
  exact sup_mono (filter_subset_filter _ (powerset_mono.2
    (filter_subset_filter _ (Icc_subset_Icc_right hxy))))

lemma h_zero : h 0 = 0 := by
  simp [h, maxNT]

lemma h_eq_sum_d (x : ℕ) : h x = ∑ t ∈ Icc 1 x, d t := by
  induction x with
  | zero => simp [h_zero]
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    have := h_mono (Nat.le_add_right x 1)
    unfold d
    rw [Nat.add_sub_cancel]
    omega

lemma nonTernary_mono {S T : Finset ℕ} (hST : S ⊆ T) (hT : NonTernary T) : NonTernary S := by
  intro n
  rcases hT n with h | h | h
  · exact Or.inl fun hn => h (hST hn)
  · exact Or.inr (Or.inl fun hn => h (hST hn))
  · exact Or.inr (Or.inr fun hn => h (hST hn))

lemma d_le_one (t : ℕ) : d t ≤ 1 := by
  classical
  unfold d
  suffices h t ≤ h (t - 1) + 1 by omega
  unfold h maxNT
  refine Finset.sup_le fun S hS => ?_
  rw [mem_filter, mem_powerset] at hS
  have hsub : S.erase t ⊆ (Icc 1 (t - 1)).filter (core · = 1) := by
    intro n hn
    obtain ⟨hnt, hn⟩ := mem_erase.1 hn
    have := hS.1 hn
    simp only [mem_filter, mem_Icc] at this ⊢
    exact ⟨⟨this.1.1, by omega⟩, this.2⟩
  have hle : (S.erase t).card ≤ _ := le_sup (f := card)
    (mem_filter.2 ⟨mem_powerset.2 hsub, nonTernary_mono (erase_subset t S) hS.2⟩)
  have := pred_card_le_card_erase (s := S) (a := t)
  omega

lemma d_eq_zero {t : ℕ} (ht : core t ≠ 1) : d t = 0 := by
  unfold d
  have : (Icc 1 t).filter (core · = 1) = (Icc 1 (t - 1)).filter (core · = 1) := by
    ext n
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rcases Nat.lt_or_ge n t with h | h
      · omega
      · exact absurd (show n = t by omega ▸ h3) ht
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  simp [h, this]

/-- Number of `m ≤ y` coprime to 6. -/
noncomputable def c (y : ℕ) : ℕ := ((Icc 1 y).filter (Nat.Coprime 6)).card

/-- Step 3: `F N = Σ_{t ≤ N} d t · c (N / t)`. -/
lemma F_eq_sum_d_mul_c (N : ℕ) : (F N : ℝ) = ∑ t ∈ Icc 1 N, (d t : ℝ) * c (N / t) := by
  have hnat : F N = ∑ t ∈ Icc 1 N, d t * c (N / t) := by
    rw [F_eq_sum_h]
    simp_rw [h_eq_sum_d]
    rw [sum_comm' (t' := Icc 1 N) (s' := fun t => (Icc 1 (N / t)).filter (Nat.Coprime 6))]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      rfl
    · intro m t
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hm1, hmN⟩, hc⟩, ht1, htN⟩
        have := (Nat.le_div_iff_mul_le (by omega)).1 htN
        refine ⟨⟨⟨hm1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩, hc⟩, ht1, ?_⟩
        nlinarith
      · rintro ⟨⟨⟨hm1, hmN⟩, hc⟩, ht1, htN⟩
        have := (Nat.le_div_iff_mul_le (by omega)).1 hmN
        refine ⟨⟨⟨hm1, by nlinarith⟩, hc⟩, ht1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩
  rw [hnat]
  push_cast
  rfl

lemma factorization_two_pow_mul_three_pow (a b : ℕ) :
    (2 ^ a * 3 ^ b).factorization 2 = a ∧ (2 ^ a * 3 ^ b).factorization 3 = b := by
  have h32 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow, Nat.prime_two.factorization_self,
    Nat.prime_three.factorization_self, h32, h23]

lemma summable_d_div : Summable fun t : ℕ => |(d t : ℝ)| / t := by
  set g : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ p.2
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have h1 := factorization_two_pow_mul_three_pow a b
    have h2 := factorization_two_pow_mul_three_pow a' b'
    simp only [g] at e
    rw [e] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hout : ∀ x ∉ Set.range g, |(d x : ℝ)| / x = 0 := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    by_cases hc : core x = 1
    · exfalso
      refine hx ⟨(x.factorization 2, (ordCompl[2] x).factorization 3), ?_⟩
      simp only [g]
      have e := Nat.ordProj_mul_ordCompl_eq_self x 2
      have e' := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] x) 3
      have : ordCompl[3] (ordCompl[2] x) = 1 := hc
      rw [this, mul_one] at e'
      rw [e', e]
    · simp [d_eq_zero hc]
  rw [← hg.summable_iff hout]
  have hgeo : Summable fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ p.1 * (1 / 3 : ℝ) ^ p.2 :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (fun p => ?_) hgeo
  simp only [Function.comp, g]
  have hd : |(d (2 ^ p.1 * 3 ^ p.2) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast d_le_one _
  rw [div_eq_mul_inv]
  calc |(d (2 ^ p.1 * 3 ^ p.2) : ℝ)| * ((2 ^ p.1 * 3 ^ p.2 : ℕ) : ℝ)⁻¹
      ≤ 1 * ((2 ^ p.1 * 3 ^ p.2 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = (1 / 2 : ℝ) ^ p.1 * (1 / 3 : ℝ) ^ p.2 := by
      push_cast
      rw [one_mul, mul_inv, one_div_pow, one_div_pow, one_div, one_div]

lemma c_bounds (y : ℕ) : 2 * (y / 6) ≤ c y ∧ c y ≤ 2 * (y / 6 + 1) := by
  have h6 : Nat.totient 6 = 2 := by decide
  have := card_coprime_Icc_bounds 6 y (by norm_num)
  rw [h6] at this
  exact this

lemma tendsto_c_div : Tendsto (fun y : ℕ => (c y : ℝ) / y) atTop (𝓝 (1 / 3)) := by
  have hlo : ∀ y : ℕ, 0 < y → (1 / 3 : ℝ) - 2 / y ≤ (c y : ℝ) / y := by
    intro y hy
    have h1 := (c_bounds y).1
    have h2 : (y : ℝ) ≤ 6 * ((y / 6 : ℕ) : ℝ) + 6 := by
      have := Nat.lt_div_mul_add (a := y) (show 0 < 6 by norm_num)
      exact_mod_cast (by omega : y ≤ 6 * (y / 6) + 6)
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    have h1' : (2 : ℝ) * ((y / 6 : ℕ) : ℝ) ≤ c y := by exact_mod_cast h1
    rw [le_div_iff₀ hy', sub_mul, div_mul_cancel₀ _ hy'.ne']
    linarith
  have hhi : ∀ y : ℕ, 0 < y → (c y : ℝ) / y ≤ 1 / 3 + 2 / y := by
    intro y hy
    have h1 := (c_bounds y).2
    have h2 : 6 * ((y / 6 : ℕ) : ℝ) ≤ y := by exact_mod_cast Nat.mul_div_le y 6
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    have h1' : (c y : ℝ) ≤ 2 * (((y / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    rw [div_le_iff₀ hy', add_mul, div_mul_cancel₀ _ hy'.ne']
    linarith
  have hz : Tendsto (fun y : ℕ => (2 : ℝ) / y) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y : ℕ => 1 / 3 - 2 / (y : ℝ))
    (h := fun y : ℕ => 1 / 3 + 2 / (y : ℝ)) (by simpa using tendsto_const_nhds.sub hz)
    (by simpa using tendsto_const_nhds.add hz) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy using hlo y hy
  · filter_upwards [eventually_gt_atTop 0] with y hy using hhi y hy

lemma c_le (y : ℕ) : (c y : ℝ) ≤ 1 * y := by
  rw [one_mul]
  have : c y ≤ y := (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

theorem limit_exists :
    ∃ x, Filter.Tendsto (fun N => (F N / N : ℝ)) Filter.atTop (𝓝 x) := by
  refine ⟨1 / 3 * ∑' t : ℕ, (d t : ℝ) / t, ?_⟩
  have := tendsto_sum_mul_count_div (fun t => (d t : ℝ)) c (1 / 3) 1 summable_d_div tendsto_c_div
    c_le
  simpa only [← F_eq_sum_d_mul_c] using this

example : type_of% Erdos168.erdos_168.variants.limit_exists := limit_exists

end Erdos168LimitDogfood
