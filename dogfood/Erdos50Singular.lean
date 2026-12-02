/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/50.lean, Apache-2.0),
`Erdos50.erdos_50_singular`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos50-singular.md).
-/
import FormalConjectures.ErdosProblems.«50»
import AquiferMemo.Totient

/-
Proof sketch (Erdős 1939; the cover argument as in ChironTheCentaur/rh-lab-erdos50, rung R4b,
with Mertens' theorems replaced by the elementary upper bound Σ_{p<x} log p / p ≤ log x + 2).
Φ(c) = density of {n : φ(n) < c n} (Schoenberg, memo); f = Φ on [0, 1].
(1) Self-similarity. Fix a finite set P of primes and for T ⊆ P let Z_T(c) = {n : the primes of P
    dividing n are T, φ(n) < c n}; it has a density D_T(c) (Schoenberg inside a periodic set).
    For p ∈ T, Z_T(c) = p · (Z_T(c) ∪ Z_{T∖p}(c/(1 - 1/p))), so D_T(c) (p - 1) = D_{T∖p}(c/(1-1/p))
    and D_T(c) = G(c/h_T)/w_T with G = D_∅, h_T = ∏_T (1 - 1/p), w_T = ∏_T (p - 1).
    Summing over T: Φ(c) = Σ_{T ⊆ P} G(c/h_T)/w_T. As measures (Stieltjes, right limits):
    μ = Σ_T (1/w_T) · (scaling by h_T)_* λ, where λ is G's measure, λ(ℝ) = h_P, λ(1, ∞) = 0.
(2) Continuity. For c > 0 the points c/h_T are distinct (memo: S ↦ h_S injective), so
    μ{c} = Σ_T λ{c/h_T}/w_T ≤ λ(ℝ) = h_P → 0 (memo: Σ 1/p diverges). At 0: Φ(c) ≤ 2/log(1/c).
(3) Singularity. If μ = Σ_i a_i (s_i ·)_* λ with λ(1, ∞) = 0, indices G with Σ_G a ≥ κ Σ a,
    windows J_i = (s_i(1 - η_i), s_i] of total length ≤ ε and Σ_G a_i λ(-∞, 1 - η_i] ≤ ε, then the
    absolutely continuous part ν of μ is Σ a_i (s_i ·)_* λ_ac, so ν(∪ J_i) ≥ κ ν(ℝ) - ε; since
    ν ≪ Lebesgue, ν(ℝ) = 0 (κ fixed, ε → 0).
(4) Numbers. P = primes < N = y^8, G = {T ⊆ primes < y : ∏ T ≤ y^4}, η_T = 1/(y² ∏ T).
    Tail: G(1 - η) ≤ 2/(N η) (Markov on Σ_{p ∣ n, p ≥ N} 1/p, memo). Lengths: Σ_{T} 1/∏T ≤ y.
    Weight: Σ_{T ⊆ P_y} (1/w_T) Σ_{p∈T} log p = (1/h_{P_y}) Σ_{p<y} log p / p ≤ (1/h_{P_y})(log y + 2),
    so by Markov the good T carry half of 1/h_{P_y} ≥ e^{-18}/h_P (Σ_{y ≤ p < y^8} 1/p ≤ 9).
(5) Monotone Φ has derivative = Radon–Nikodym derivative a.e. (Mathlib), which is 0 a.e. by (3).
-/

open Filter Topology Finset MeasureTheory

namespace Erdos50SingularDogfood

/-! ### Densities -/

/-- A natural density is unique. -/
theorem hasDensity_unique {S : Set ℕ} {α β : ℝ} (hα : S.HasDensity α) (hβ : S.HasDensity β) :
    α = β := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hα hβ
  exact tendsto_nhds_unique hα hβ

/-- **Dilation of a density.** If `S` has density `α` then `{p n : n ∈ S}` has density `α / p`. -/
theorem hasDensity_image_mul {S : Set ℕ} {α : ℝ} (hS : S.HasDensity α) {p : ℕ} (hp : 0 < p) :
    ((p * ·) '' S).HasDensity (α / p) := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS ⊢
  set M : ℕ → ℕ := fun N => (N + p - 1) / p with hM
  have hiff : ∀ N n, p * n < N ↔ n < M N := by
    intro N n
    show p * n < N ↔ n + 1 ≤ (N + p - 1) / p
    rw [Nat.le_div_iff_mul_le hp, add_mul, one_mul, mul_comm]
    omega
  have hcard : ∀ N, ((p * ·) '' S ∩ Set.Iio N).ncard = (S ∩ Set.Iio (M N)).ncard := by
    intro N
    have : (p * ·) '' S ∩ Set.Iio N = (p * ·) '' (S ∩ Set.Iio (M N)) := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, h⟩
        exact ⟨n, ⟨hn, (hiff N n).1 h⟩, rfl⟩
      · rintro ⟨n, ⟨hn, h⟩, rfl⟩
        exact ⟨⟨n, hn, rfl⟩, (hiff N n).2 h⟩
    rw [this, Set.ncard_image_of_injective _ (mul_right_injective₀ hp.ne')]
  have hMt : Tendsto M atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (Nat.tendsto_div_const_atTop hp.ne')
    exact Nat.div_le_div_right (by omega)
  have hratio : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 (1 / p)) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hA : ∀ N, p * M N ≤ N + p - 1 := fun N => Nat.mul_div_le _ _
    have hB : ∀ N, N + p - 1 < p * (M N + 1) := fun N => by
      have := Nat.lt_mul_div_succ (N + p - 1) hp
      simpa [hM] using this
    have hlo : ∀ N : ℕ, 0 < N → 1 / (p : ℝ) - 1 / N ≤ (M N : ℝ) / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : N ≤ p * M N := by have := hB N; rw [mul_add, mul_one] at this; omega
      have h1' : (N : ℝ) ≤ p * M N := by exact_mod_cast h1
      rw [div_sub_div _ _ hp'.ne' hN'.ne', div_le_div_iff₀ (by positivity) hN']
      nlinarith
    have hhi : ∀ N : ℕ, 0 < N → (M N : ℝ) / N ≤ 1 / (p : ℝ) + 1 / N := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : p * M N ≤ N + p := by have := hA N; omega
      have h1' : (p : ℝ) * M N ≤ N + p := by exact_mod_cast h1
      rw [div_add_div _ _ hp'.ne' hN'.ne', div_le_div_iff₀ hN' (by positivity)]
      nlinarith
    have h0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.const_sub (1 / (p : ℝ)))
      (by simpa using h0.const_add (1 / (p : ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN using by simpa [one_div] using hlo N hN
    · filter_upwards [eventually_gt_atTop 0] with N hN using by simpa [one_div] using hhi N hN
  have := (hS.comp hMt).mul hratio
  rw [mul_one_div] at this
  refine this.congr' ?_
  filter_upwards [hMt.eventually_gt_atTop 0, eventually_gt_atTop 0] with N hN hN'
  simp only [Function.comp, hcard]
  have : (M N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- Natural densities add over disjoint unions. -/
theorem hasDensity_union {S T : Set ℕ} {α β : ℝ} (hS : S.HasDensity α) (hT : T.HasDensity β)
    (hST : Disjoint S T) : (S ∪ T).HasDensity (α + β) := by
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS hT ⊢
  refine (hS.add hT).congr fun N => ?_
  rw [Set.union_inter_distrib_right, Set.ncard_union_eq
    (hST.mono Set.inter_subset_left Set.inter_subset_left)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
    ((Set.finite_Iio N).subset Set.inter_subset_right)]
  push_cast
  ring

/-- Natural densities add over finite disjoint unions. -/
theorem hasDensity_biUnion {ι : Type*} (I : Finset ι) {S : ι → Set ℕ} {α : ι → ℝ}
    (h : ∀ i ∈ I, (S i).HasDensity (α i)) (hd : (I : Set ι).PairwiseDisjoint S) :
    (⋃ i ∈ I, S i).HasDensity (∑ i ∈ I, α i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Set.HasDensity.empty
  | insert j I hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    refine hasDensity_union (h j (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)) (hd.subset (by simp))) ?_
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun e => hj (e ▸ hi))

/-- Natural density is monotone. -/
theorem hasDensity_mono {S T : Set ℕ} {α β : ℝ} (hST : S ⊆ T) (hS : S.HasDensity α)
    (hT : T.HasDensity β) : α ≤ β :=
  Set.HasDensity.mono hST hS hT

/-- **Schoenberg's theorem inside a periodic set**: for a periodic set `C` of naturals,
`{n ∈ C : φ(n) < c n}` has a natural density. -/
theorem hasDensity_totient_lt_inter {C : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hC : ∀ n, n ∈ C ↔ n + M ∈ C) (c : ℝ) :
    ∃ α, {n | n ∈ C ∧ (n.totient : ℝ) < c * n}.HasDensity α :=
  AquiferMemo.hasDensity_totient_lt_inter hM hC c

/-! ### The self-similar decomposition -/

/-- `h_T = ∏_{p ∈ T} (1 - 1/p)`. -/
noncomputable def hT (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ))

/-- `w_T = ∏_{p ∈ T} (p - 1)`. -/
noncomputable def wT (T : Finset ℕ) : ℝ := ∏ p ∈ T, ((p : ℝ) - 1)

/-- `n` with pattern `T` of divisibility by the primes of `P`, and `φ(n) < c n`. -/
def Z (P T : Finset ℕ) (c : ℝ) : Set ℕ :=
  {n | P.filter (· ∣ n) = T ∧ (n.totient : ℝ) < c * n}

theorem exists_hasDensity_Z {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) (c : ℝ) :
    ∃ α, (Z P T c).HasDensity α := by
  refine hasDensity_totient_lt_inter (C := {n | P.filter (· ∣ n) = T}) (M := ∏ p ∈ P, p)
    (prod_pos fun p hp => (hP p hp).pos) (fun n => ?_) c
  simp only [Set.mem_setOf_eq]
  rw [filter_congr fun q hq => (Nat.dvd_add_left (dvd_prod_of_mem (fun p : ℕ => p) hq)).symm]

/-- Divisibility of `p m` by a prime `q`, for a prime `p`. -/
theorem prime_dvd_mul_iff {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q ∣ p * m ↔ q = p ∨ q ∣ m := by
  rw [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq hp]

theorem not_mem_Z_zero (P T : Finset ℕ) (c : ℝ) : 0 ∉ Z P T c := by
  simp [Z]

open Classical in
/-- The density of `Z P T c`. -/
noncomputable def D (P T : Finset ℕ) (c : ℝ) : ℝ :=
  if h : ∃ α, (Z P T c).HasDensity α then h.choose else 0

theorem hasDensity_D {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) (c : ℝ) :
    (Z P T c).HasDensity (D P T c) := by
  have h := exists_hasDensity_Z hP T c
  rw [D, dif_pos h]
  exact h.choose_spec

/-- Multiplying by `p ∈ T` maps `Z_T(c) ∪ Z_{T∖p}(c/(1-1/p))` onto `Z_T(c)`. -/
theorem Z_eq_image {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) {p : ℕ} (hp : p ∈ T)
    (c : ℝ) : Z P T c = (p * ·) '' (Z P T c ∪ Z P (T.erase p) (c / (1 - 1 / p))) := by
  have hpP := hTP hp
  have hpr := hP p hpP
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hk : (0 : ℝ) < 1 - 1 / p := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hp1
  have hpat : ∀ m, P.filter (· ∣ p * m) = insert p (P.filter (· ∣ m)) := by
    intro m
    ext q
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hd⟩
      rcases (prime_dvd_mul_iff hpr (hP q hq)).1 hd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, hd⟩)
      · exact ⟨hpP, dvd_mul_right _ _⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hd _⟩
  -- the inequality for `p m` with `p ∤ m`
  have hineq : ∀ m : ℕ, ((p : ℝ) - 1) * m.totient < c * (p * m) ↔
      (m.totient : ℝ) < c / (1 - 1 / p) * m := by
    intro m
    have : c / (1 - 1 / p) = c * p / (p - 1) := by field_simp
    rw [this, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  ext n
  simp only [Set.mem_image, Set.mem_union, Z, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hpatn, hlt⟩
    have hpn : p ∣ n := (mem_filter.1 (hpatn ▸ hp : p ∈ P.filter (· ∣ n))).2
    obtain ⟨m, rfl⟩ := hpn
    refine ⟨m, ?_, rfl⟩
    by_cases hpm : p ∣ m
    · left
      have hpat' : P.filter (· ∣ m) = T := by
        rw [← hpatn, hpat, insert_eq_of_mem (mem_filter.2 ⟨hpP, hpm⟩)]
      refine ⟨hpat', ?_⟩
      rw [Nat.totient_mul_of_dvd hpm] at hlt
      push_cast at hlt
      have hp0 : (0 : ℝ) < p := by linarith
      nlinarith
    · right
      have hpat' : P.filter (· ∣ m) = T.erase p := by
        rw [← hpatn, hpat]
        exact (erase_insert (s := P.filter (· ∣ m)) (a := p) (fun h => hpm (mem_filter.1 h).2)).symm
      refine ⟨hpat', ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd hpr hpm] at hlt
      rw [← hineq]
      push_cast [hpr.one_le] at hlt
      exact hlt
  · rintro ⟨m, hm | hm, rfl⟩
    · obtain ⟨hpatm, hlt⟩ := hm
      have hpm : p ∣ m := (mem_filter.1 (hpatm ▸ hp : p ∈ P.filter (· ∣ m))).2
      refine ⟨by rw [hpat, insert_eq_of_mem (mem_filter.2 ⟨hpP, hpm⟩), hpatm], ?_⟩
      rw [Nat.totient_mul_of_dvd hpm]
      push_cast
      have hp0 : (0 : ℝ) < p := by linarith
      nlinarith
    · obtain ⟨hpatm, hlt⟩ := hm
      have hpm : ¬ p ∣ m := fun h =>
        (Finset.notMem_erase p T) (hpatm ▸ mem_filter.2 ⟨hpP, h⟩)
      refine ⟨by rw [hpat, hpatm, insert_erase hp], ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd hpr hpm]
      push_cast [hpr.one_le]
      exact (hineq m).2 hlt

theorem D_mul_sub_one {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) {p : ℕ} (hp : p ∈ T)
    (c : ℝ) : D P T c * ((p : ℝ) - 1) = D P (T.erase p) (c / (1 - 1 / p)) := by
  have hpr := hP p (hTP hp)
  have hdisj : Disjoint (Z P T c) (Z P (T.erase p) (c / (1 - 1 / p))) := by
    rw [Set.disjoint_left]
    rintro n ⟨h1, -⟩ ⟨h2, -⟩
    exact Finset.notMem_erase p T (h2 ▸ h1 ▸ hp)
  have h := hasDensity_image_mul (hasDensity_union (hasDensity_D hP T c)
    (hasDensity_D hP (T.erase p) (c / (1 - 1 / p))) hdisj) hpr.pos
  rw [← Z_eq_image hP hTP hp] at h
  have := hasDensity_unique (hasDensity_D hP T c) h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  rw [eq_div_iff hp0] at this
  linarith

/-- `D_T(c) = G(c / h_T) / w_T` with `G = D_∅`. -/
theorem D_eq {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) (c : ℝ) :
    D P T c = D P ∅ (c / hT T) / wT T := by
  classical
  induction T using Finset.induction_on generalizing c with
  | empty => simp [hT, wT]
  | insert p T hpT ih =>
    have hpP : p ∈ P := hTP (mem_insert_self _ _)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hpP).one_lt
    have h := D_mul_sub_one hP hTP (mem_insert_self p T) c
    rw [erase_insert hpT, ih (fun q hq => hTP (mem_insert_of_mem hq))] at h
    have hk : (1 - 1 / (p : ℝ)) ≠ 0 := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp1
      linarith
    rw [div_div] at h
    rw [hT, wT, prod_insert hpT, prod_insert hpT, ← hT, ← wT]
    have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [mul_comm ((p : ℝ) - 1) (wT T), ← div_div, ← h]
    field_simp

/-- The distribution function of `φ(n)/n` on all of `ℝ`. -/
noncomputable def Phi (c : ℝ) : ℝ := (AquiferMemo.hasDensity_totient_lt c).choose

theorem hasDensity_Phi (c : ℝ) : {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity (Phi c) :=
  (AquiferMemo.hasDensity_totient_lt c).choose_spec

theorem Phi_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (c : ℝ) :
    Phi c = ∑ T ∈ P.powerset, D P ∅ (c / hT T) / wT T := by
  have hU : {n : ℕ | (n.totient : ℝ) < c * n} = ⋃ T ∈ P.powerset, Z P T c := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_powerset, Z, exists_prop]
    exact ⟨fun h => ⟨_, filter_subset _ _, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  have h := hasDensity_biUnion P.powerset (fun T _ => hasDensity_D hP T c) (by
    intro T _ T' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro n ⟨h1, -⟩ ⟨h2, -⟩
    exact hne (h1.symm.trans h2))
  rw [← hU] at h
  rw [hasDensity_unique (hasDensity_Phi c) h]
  exact sum_congr rfl fun T hT => D_eq hP (mem_powerset.1 hT) c

theorem Phi_mono : Monotone Phi := by
  intro c c' hcc'
  refine hasDensity_mono (fun n hn => ?_) (hasDensity_Phi c) (hasDensity_Phi c')
  simp only [Set.mem_setOf_eq] at hn ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem D_empty_mono {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Monotone (D P ∅) := by
  intro c c' hcc'
  refine hasDensity_mono (fun n hn => ?_) (hasDensity_D hP ∅ c) (hasDensity_D hP ∅ c')
  simp only [Z, Set.mem_setOf_eq] at hn ⊢
  exact ⟨hn.1, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- **Markov for densities.** If every `n ∈ S` has `Σ_{p ∣ n, p ≥ y} 1/p > t`, the density of `S`
is at most `2/(y t)`. -/
theorem density_le_of_sum_inv {S : Set ℕ} {α : ℝ} (hS : S.HasDensity α) {y : ℕ} (hy : 2 ≤ y)
    {t : ℝ} (ht : 0 < t)
    (hsub : ∀ n ∈ S, t < ∑ p ∈ n.primeFactors with y ≤ p, (1 / (p : ℝ))) :
    α ≤ 2 / (y * t) := by
  classical
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS
  refine le_of_tendsto hS ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hy' : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  rw [AquiferMemo.ncard_inter_Iio, div_le_iff₀ hM']
  have hsum := AquiferMemo.sum_sum_primeFactors_inv_le M y hy
  have h1 : (#{n ∈ range M | n ∈ S} : ℝ) * t ≤
      ∑ n ∈ range M, ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) := by
    calc (#{n ∈ range M | n ∈ S} : ℝ) * t = ∑ n ∈ (range M).filter (· ∈ S), t := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (range M).filter (· ∈ S), ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) :=
          sum_le_sum fun n hn => le_of_lt (hsub n (mem_filter.1 hn).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  have h2 : (#{n ∈ range M | n ∈ S} : ℝ) * t * y ≤ 2 * M := by
    have := le_trans h1 hsum
    rwa [le_div_iff₀ hy'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- `Φ(c) ≤ 2 / log(1/c)` for `0 < c < 1` (Markov on `Σ_{p ∣ n} 1/p`): no atom at `0`. -/
theorem Phi_le_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : Phi c ≤ 2 / Real.log (1 / c) := by
  have hL : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hc0, hc1⟩)
  have h := density_le_of_sum_inv (hasDensity_Phi c) le_rfl (half_pos hL) ?_
  · convert h using 1
    push_cast
    ring
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [AquiferMemo.totient_eq_mul_prod, mul_comm c] at hn
  have hprod : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) < c := lt_of_mul_lt_mul_left hn hnR.le
  have hfac : ∀ p ∈ n.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℝ) < 1 - 1 / p := fun p hp => by
    have := hfac p hp
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hlog : Real.log (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ n.primeFactors, Real.log (1 - 1 / (p : ℝ)) :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  have hterm : ∀ p ∈ n.primeFactors, -(2 * (1 / (p : ℝ))) ≤ Real.log (1 - 1 / (p : ℝ)) := by
    intro p hp
    have h2 := hfac p hp
    have h1 := Real.one_sub_inv_le_log_of_pos (hpos p hp)
    have hq0 : 0 < 1 / (p : ℝ) := by positivity
    have hq : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 2 * (1 / p) := by
      rw [inv_le_iff_one_le_mul₀ (hpos p hp)]
      nlinarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_neg_distrib, ← mul_sum, ← hlog] at hsum
  have hlt := Real.log_lt_log (prod_pos hpos) hprod
  have : Real.log (1 / c) = - Real.log c := by rw [one_div, Real.log_inv]
  have hfil : n.primeFactors.filter (2 ≤ ·) = n.primeFactors :=
    filter_true_of_mem fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  rw [hfil]
  push_cast
  linarith

/-- Tail of `G = D_∅` when `P` holds the primes below `N`: `G(1 - η) ≤ 2/(N η)`. -/
theorem D_empty_tail {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    D ((Finset.range N).filter Nat.Prime) ∅ (1 - η) ≤ 2 / (N * η) := by
  have hP : ∀ p ∈ (Finset.range N).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  refine density_le_of_sum_inv (hasDensity_D hP ∅ (1 - η)) hN hη fun n hn => ?_
  obtain ⟨hpat, hlt⟩ := hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hbig : ∀ p ∈ n.primeFactors, N ≤ p := by
    intro p hp
    by_contra h
    push_neg at h
    have : p ∈ ((Finset.range N).filter Nat.Prime).filter (· ∣ n) :=
      mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 h, Nat.prime_of_mem_primeFactors hp⟩,
        Nat.dvd_of_mem_primeFactors hp⟩
    rw [hpat] at this
    simp at this
  rw [filter_true_of_mem hbig]
  rw [AquiferMemo.totient_eq_mul_prod, mul_comm (1 - η)] at hlt
  have hprod := lt_of_mul_lt_mul_left hlt hnR.le
  have h := AquiferMemo.one_sub_prod_one_sub_le n.primeFactors (fun p => 1 / (p : ℝ))
    (fun p _ => by positivity) (fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      rw [div_le_one (by linarith)]; exact this)
  linarith

/-! ### Measures -/

/-- The Stieltjes measure of `Φ` (right limits). -/
noncomputable def muPhi : Measure ℝ := Phi_mono.stieltjesFunction.measure

/-- The Stieltjes measure of `G = D_∅`. -/
noncomputable def lam {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Measure ℝ :=
  (D_empty_mono hP).stieltjesFunction.measure

instance : IsFiniteMeasure muPhi := by
  sorry

theorem muPhi_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    muPhi = ∑ T ∈ P.powerset, ENNReal.ofReal (1 / wT T) • (lam hP).map (fun x => hT T * x) := by
  sorry

theorem Phi_continuous : Continuous Phi := by
  sorry

/-- **Singularity from scaled copies.** If, for every `ε`, `μ` is a finite combination of scaled
copies `(s_i ·)_* λ` of one finite measure living on `(-∞, 1]`, and copies carrying a fixed share `κ`
of the weight have most of their mass in windows `(s_i(1 - η_i), s_i]` of total length `≤ ε`, then
`μ` is singular with respect to Lebesgue measure. -/
theorem mutuallySingular_of_scaled_copies {ι : Type*} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ ε > 0, ∃ (I G : Finset ι) (a s η : ι → ℝ) (ν : Measure ℝ), IsFiniteMeasure ν ∧ G ⊆ I ∧
      (∀ i ∈ I, 0 ≤ a i ∧ 0 < s i ∧ 0 ≤ η i) ∧ ν (Set.Ioi 1) = 0 ∧
      μ = ∑ i ∈ I, ENNReal.ofReal (a i) • ν.map (fun x => s i * x) ∧
      κ * ∑ i ∈ I, a i ≤ ∑ i ∈ G, a i ∧
      ∑ i ∈ G, s i * η i ≤ ε ∧
      ∑ i ∈ G, a i * (ν (Set.Iic (1 - η i))).toReal ≤ ε) :
    μ.MutuallySingular volume := by
  sorry

theorem muPhi_mutuallySingular : muPhi.MutuallySingular volume := by
  sorry

/-! ### The target -/

theorem eqOn_Phi (f : ℝ → ℝ) (hf : Erdos50.IsDistributionOfPhiRatio f) :
    Set.EqOn f Phi (Set.Icc 0 1) :=
  fun c hc => hasDensity_unique (hf c hc) (hasDensity_Phi c)

theorem erdos_50_singular (f : ℝ → ℝ) (hf : Erdos50.IsDistributionOfPhiRatio f) :
    Erdos50.IsPurelySingularOn f (Set.Icc 0 1) := by
  have hEq := eqOn_Phi f hf
  refine ⟨Phi_continuous.continuousOn.congr hEq, ?_⟩
  have hz := (Measure.rnDeriv_eq_zero _ _).2 muPhi_mutuallySingular
  have h1 : ∀ᵐ x ∂volume, HasDerivAt Phi 0 x := by
    filter_upwards [Phi_mono.ae_hasDerivAt, hz] with x hx hx0
    rw [muPhi] at hx0
    simpa [hx0] using hx
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h1] with x hx hxI
  exact (hx.hasDerivWithinAt.congr_of_mem hEq hxI).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hxI)

end Erdos50SingularDogfood
