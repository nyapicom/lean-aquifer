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

/-! ### Values outside `(0, 1]` and the total weights -/

theorem Z_of_nonpos (P T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) : Z P T c = ∅ := by
  ext n
  simp only [Z, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  nlinarith [Nat.cast_nonneg (α := ℝ) n.totient, Nat.cast_nonneg (α := ℝ) n]

theorem Z_of_one_lt (P T : Finset ℕ) {c c' : ℝ} (hc : 1 < c) (hc' : 1 < c') :
    Z P T c = Z P T c' := by
  have key : ∀ d : ℝ, 1 < d → ∀ n : ℕ, (n.totient : ℝ) < d * n ↔ n ≠ 0 := by
    intro d hd n
    constructor
    · rintro h rfl
      simp at h
    · intro hn
      have h1 : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
  ext n
  simp only [Z, Set.mem_setOf_eq, key c hc, key c' hc']

theorem D_of_nonpos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) :
    D P T c = 0 := by
  have h := hasDensity_D hP T c
  rw [Z_of_nonpos P T hc] at h
  exact hasDensity_unique h (Set.HasDensity.empty _)

theorem D_of_one_lt {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) {c : ℝ} (hc : 1 < c) :
    D P T c = D P T 2 := by
  have h := hasDensity_D hP T c
  rw [Z_of_one_lt P T hc (by norm_num : (1 : ℝ) < 2)] at h
  exact hasDensity_unique h (hasDensity_D hP T 2)

theorem Phi_of_nonpos {c : ℝ} (hc : c ≤ 0) : Phi c = 0 := by
  have h := hasDensity_Phi c
  have : {n : ℕ | (n.totient : ℝ) < c * n} = ∅ := by
    simpa [Z] using Z_of_nonpos ∅ ∅ hc
  rw [this] at h
  exact hasDensity_unique h (Set.HasDensity.empty _)

theorem Phi_two : Phi 2 = 1 := by
  have hset : {n : ℕ | (n.totient : ℝ) < 2 * n} = {n | n ≠ 0} := by
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro h rfl
      simp at h
    · intro hn
      have h1 : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
  have h := hasDensity_union (hasDensity_Phi 2) (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0))
    (by rw [hset]; simp)
  rw [hset, show {n : ℕ | n ≠ 0} ∪ {0} = Set.univ by ext n; by_cases n = 0 <;> simp_all, add_zero] at h
  exact hasDensity_unique h Set.HasDensity.univ_nat_hasDensity_one

theorem hT_pos {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : 0 < hT T := by
  refine prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
  have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith

theorem hT_le_one {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : hT T ≤ 1 := by
  refine prod_le_one₀ (fun p hp => ?_) (fun p _ => ?_)
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

theorem one_le_wT {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : 1 ≤ wT T := by
  refine one_le_prod₀ fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
  linarith

/-- `Σ_{T ⊆ P} 1/w_T = ∏_{p ∈ P} p/(p-1) = 1/h_P`. -/
theorem sum_inv_wT {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, 1 / wT T = 1 / hT P := by
  have h1 : ∀ T ∈ P.powerset, 1 / wT T = ∏ p ∈ T, 1 / ((p : ℝ) - 1) := by
    intro T _
    rw [wT, one_div, ← prod_inv_distrib]
    simp only [one_div]
  rw [sum_congr rfl h1, ← prod_one_add, hT, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `G(2) = d{n : no prime of P divides n} = h_P`. -/
theorem D_empty_two {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : D P ∅ 2 = hT P := by
  have h := Phi_eq_sum hP 2
  rw [Phi_two] at h
  have h2 : ∀ T ∈ P.powerset, D P ∅ (2 / hT T) / wT T = D P ∅ 2 * (1 / wT T) := by
    intro T hT'
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
    rw [D_of_one_lt hP ∅ (by
      rw [lt_div_iff₀ (hT_pos hTp)]; linarith [hT_le_one hTp])]
    ring
  rw [sum_congr rfl h2, ← mul_sum, sum_inv_wT hP] at h
  have := hT_pos hP
  field_simp at h
  linarith

/-! ### Right limits -/

theorem rightLim_Phi_of_neg {x : ℝ} (hx : x < 0) : Function.rightLim Phi x = 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with c hc using (Phi_of_nonpos hc.2.le).symm

theorem rightLim_D_of_neg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {x : ℝ} (hx : x < 0) :
    Function.rightLim (D P ∅) x = 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with c hc using (D_of_nonpos hP ∅ hc.2.le).symm

theorem rightLim_D_of_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    Function.rightLim (D P ∅) x = hT P := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c (hc : x < c)
  rw [D_of_one_lt hP ∅ (by linarith), D_empty_two hP]

theorem rightLim_D_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    0 ≤ Function.rightLim (D P ∅) x :=
  le_trans (by rw [D_of_nonpos hP ∅ (min_le_right x 0)])
    ((D_empty_mono hP).le_rightLim (min_le_left x 0))

theorem rightLim_D_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    Function.rightLim (D P ∅) x ≤ hT P := by
  have := (D_empty_mono hP).rightLim_le_leftLim (lt_add_one (max x 1))
  refine le_trans ((D_empty_mono hP).rightLim (le_max_left x 1) |>.trans this) ?_
  exact ((D_empty_mono hP).leftLim_le le_rfl).trans (by
    rw [D_of_one_lt hP ∅ (by linarith [le_max_right x 1]), D_empty_two hP])

theorem tendsto_div_nhdsGT {x h : ℝ} (hh : 0 < h) :
    Tendsto (fun c : ℝ => c / h) (𝓝[>] x) (𝓝[>] (x / h)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.div_const h).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : x < c)
  exact div_lt_div_of_pos_right hc hh

theorem rightLim_Phi_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    Function.rightLim Phi x =
      ∑ T ∈ P.powerset, Function.rightLim (D P ∅) (x / hT T) / wT T := by
  have hfun : Phi = fun c => ∑ T ∈ P.powerset, D P ∅ (c / hT T) / wT T :=
    funext (Phi_eq_sum hP)
  rw [hfun]
  refine rightLim_eq_of_tendsto (tendsto_finsetSum _ fun T hT' => ?_)
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
  exact (((D_empty_mono hP).tendsto_rightLim _).comp (tendsto_div_nhdsGT (hT_pos hTp))).div_const _

/-! ### Measures -/

/-- The Stieltjes measure of `Φ` (right limits). -/
noncomputable def muPhi : Measure ℝ := Phi_mono.stieltjesFunction.measure

/-- The Stieltjes measure of `G = D_∅`. -/
noncomputable def lam {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Measure ℝ :=
  (D_empty_mono hP).stieltjesFunction.measure

instance : IsFiniteMeasure muPhi := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := 1) _ fun x => ?_
  rw [Monotone.stieltjesFunction_eq]
  have h0 : 0 ≤ Function.rightLim Phi x :=
    le_trans (by rw [Phi_of_nonpos (min_le_right x 0)]) (Phi_mono.le_rightLim (min_le_left x 0))
  have h1 : Function.rightLim Phi x ≤ 1 := by
    have := Phi_mono.rightLim_le_leftLim (lt_add_one (max x 2))
    refine le_trans (Phi_mono.rightLim (le_max_left x 2) |>.trans this) ?_
    refine (Phi_mono.leftLim_le le_rfl).trans ?_
    have h2 := Phi_eq_sum (P := ∅) (by simp) (max x 2 + 1)
    simp only [powerset_empty, sum_singleton, hT, wT, prod_empty, div_one] at h2
    rw [h2, D_of_one_lt (by simp) ∅ (by linarith [le_max_right x 2]), D_empty_two (by simp)]
    simp [hT]
  rw [abs_le]
  constructor <;> linarith

instance {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : IsFiniteMeasure (lam hP) := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := 1) _ fun x => ?_
  rw [Monotone.stieltjesFunction_eq, abs_le]
  have := rightLim_D_nonneg hP x
  have := rightLim_D_le hP x
  have := hT_le_one hP
  constructor <;> linarith

theorem tendsto_stieltjes_Phi_atBot : Tendsto Phi_mono.stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [Monotone.stieltjesFunction_eq, rightLim_Phi_of_neg hx]

theorem tendsto_stieltjes_D_atBot {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (D_empty_mono hP).stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [Monotone.stieltjesFunction_eq, rightLim_D_of_neg hP hx]

theorem lam_Iic {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    lam hP (Set.Iic x) = ENNReal.ofReal (Function.rightLim (D P ∅) x) := by
  rw [lam, StieltjesFunction.measure_Iic _ (tendsto_stieltjes_D_atBot hP), sub_zero,
    Monotone.stieltjesFunction_eq]

theorem lam_Ioc {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a b : ℝ) :
    lam hP (Set.Ioc a b) =
      ENNReal.ofReal (Function.rightLim (D P ∅) b - Function.rightLim (D P ∅) a) := by
  rw [lam, StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq,
    Monotone.stieltjesFunction_eq]

theorem lam_univ {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : lam hP Set.univ = ENNReal.ofReal (hT P) := by
  have htop : Tendsto (D_empty_mono hP).stieltjesFunction atTop (𝓝 (hT P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Monotone.stieltjesFunction_eq, rightLim_D_of_one_le hP hx]
  rw [lam, StieltjesFunction.measure_univ _ (tendsto_stieltjes_D_atBot hP) htop, sub_zero]

theorem lam_Ioi_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : lam hP (Set.Ioi 1) = 0 := by
  have : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc (1 : ℝ) (1 + n) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨n, hx, -⟩
      exact hx
  rw [this]
  refine measure_iUnion_null fun n => ?_
  rw [lam_Ioc, rightLim_D_of_one_le hP le_rfl, rightLim_D_of_one_le hP (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith), sub_self, ENNReal.ofReal_zero]

theorem muPhi_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    muPhi = ∑ T ∈ P.powerset, ENNReal.ofReal (1 / wT T) • (lam hP).map (fun x => hT T * x) := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [muPhi, StieltjesFunction.measure_Iic _ tendsto_stieltjes_Phi_atBot, sub_zero,
    Monotone.stieltjesFunction_eq, rightLim_Phi_eq_sum hP, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.ofReal_sum_of_nonneg (fun T hT' => div_nonneg (rightLim_D_nonneg hP _)
      (zero_le_one.trans (one_le_wT fun p hp => hP p (mem_powerset.1 hT' hp))))]
  refine sum_congr rfl fun T hT' => ?_
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
  have hh := hT_pos hTp
  rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) measurableSet_Iic,
    show (fun x => hT T * x) ⁻¹' Set.Iic x = Set.Iic (x / hT T) by
      ext c; simp [le_div_iff₀ hh, mul_comm], lam_Iic, smul_eq_mul, ← ENNReal.ofReal_mul (by
        have := one_le_wT hTp; positivity), div_eq_mul_one_div _ (wT T), mul_comm]

theorem Phi_nonneg (c : ℝ) : 0 ≤ Phi c := (hasDensity_Phi c).nonneg

/-- **No atoms**: the jump of `Φ` at `c > 0` is at most `h_P`, for every finite set `P` of primes
(the copies of `λ` meet `c` at the distinct points `c / h_T`). -/
theorem jump_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {c : ℝ} (hc : 0 < c) :
    Function.rightLim Phi c - Function.leftLim Phi c ≤ hT P := by
  classical
  have hTp : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT' p hp => hP p (mem_powerset.1 hT' hp)
  obtain ⟨ρ, hρ1, hρ⟩ := AquiferMemo.exists_ratio_gap (P.powerset.image hT) (by
    intro x hx
    obtain ⟨T, hT', rfl⟩ := mem_image.1 hx
    exact hT_pos (hTp T hT'))
  set a := c / ρ with ha
  have hac : a < c := div_lt_self hc hρ1
  have h1 : Function.rightLim Phi c - Function.leftLim Phi c ≤ (muPhi (Set.Ioc a c)).toReal := by
    rw [muPhi, StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq,
      Monotone.stieltjesFunction_eq, ENNReal.toReal_ofReal (sub_nonneg.2 (Phi_mono.rightLim hac.le))]
    linarith [Phi_mono.rightLim_le_leftLim hac]
  refine h1.trans ?_
  have hpre : ∀ T ∈ P.powerset, (fun x => hT T * x) ⁻¹' Set.Ioc a c =
      Set.Ioc (a / hT T) (c / hT T) := by
    intro T hT'
    have hh := hT_pos (hTp T hT')
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, div_lt_iff₀ hh, le_div_iff₀ hh, mul_comm x]
  have hdisj : (P.powerset : Set (Finset ℕ)).PairwiseDisjoint
      fun T => Set.Ioc (a / hT T) (c / hT T) := by
    have key : ∀ T ∈ P.powerset, ∀ T' ∈ P.powerset, hT T < hT T' →
        Disjoint (Set.Ioc (a / hT T) (c / hT T)) (Set.Ioc (a / hT T') (c / hT T')) := by
      intro T hT' T' hT'' hlt
      have hh := hT_pos (hTp T hT')
      have hh' := hT_pos (hTp T' hT'')
      have hgap := hρ _ (mem_image_of_mem _ hT') _ (mem_image_of_mem _ hT'') hlt
      rw [Set.disjoint_left]
      rintro x ⟨hx1, -⟩ ⟨-, hx2⟩
      have : c / hT T' ≤ a / hT T := by
        rw [ha, div_div, div_le_div_iff₀ hh' (by positivity)]
        nlinarith
      linarith
    intro T hT' T' hT'' hne
    rcases lt_trichotomy (hT T) (hT T') with h | h | h
    · exact key T hT' T' hT'' h
    · exact absurd (AquiferMemo.prod_one_sub_inv_injOn (hTp T hT') (hTp T' hT'') h) hne
    · exact (key T' hT'' T hT' h).symm
  have h2 : muPhi (Set.Ioc a c) ≤ lam hP Set.univ := by
    rw [muPhi_eq_sum hP, FunLike.coe_sum, Finset.sum_apply]
    calc ∑ T ∈ P.powerset,
          (ENNReal.ofReal (1 / wT T) • (lam hP).map (fun x => hT T * x)) (Set.Ioc a c)
        ≤ ∑ T ∈ P.powerset, lam hP (Set.Ioc (a / hT T) (c / hT T)) := by
          refine sum_le_sum fun T hT' => ?_
          rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) measurableSet_Ioc,
            hpre T hT', smul_eq_mul]
          refine mul_le_of_le_one_left zero_le ?_
          rw [ENNReal.ofReal_le_one, div_le_one (by linarith [one_le_wT (hTp T hT')])]
          exact one_le_wT (hTp T hT')
      _ = lam hP (⋃ T ∈ P.powerset, Set.Ioc (a / hT T) (c / hT T)) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)).symm
      _ ≤ lam hP Set.univ := measure_mono (Set.subset_univ _)
  rw [lam_univ] at h2
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (hT_pos hP).le] at this

theorem leftLim_Phi_of_nonpos {x : ℝ} (hx : x ≤ 0) : Function.leftLim Phi x = 0 := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c (hc : c < x)
  exact (Phi_of_nonpos (by linarith)).symm

theorem rightLim_Phi_zero : Function.rightLim Phi 0 = 0 := by
  refine rightLim_eq_of_tendsto ?_
  have hlog : Tendsto (fun c : ℝ => 2 / Real.log (1 / c)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => Real.log (1 / c)) (𝓝[>] 0) atTop := by
      simp only [one_div, Real.log_inv]
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_const_nhds.div_atTop this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Eventually.of_forall Phi_nonneg
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with c hc using Phi_le_log hc.1 hc.2

theorem Phi_continuous : Continuous Phi := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [Phi_mono.continuousAt_iff_leftLim_eq_rightLim]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [leftLim_Phi_of_nonpos hx.le, rightLim_Phi_of_neg hx]
  · rw [leftLim_Phi_of_nonpos le_rfl, rightLim_Phi_zero]
  · refine le_antisymm (Phi_mono.leftLim_le_rightLim le_rfl) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨z, hz⟩ := AquiferMemo.exists_prod_primes_le hε
    have := jump_le (P := (range z).filter Nat.Prime) (fun p hp => (mem_filter.1 hp).2) hx
    rw [hT] at this
    linarith

/-- Scaling `x ↦ s x` keeps a measure singular to Lebesgue measure. -/
theorem map_mul_mutuallySingular {ν : Measure ℝ} (h : ν ⟂ₘ volume) {s : ℝ} (hs : s ≠ 0) :
    ν.map (fun x => s * x) ⟂ₘ volume := by
  have := (Homeomorph.mulLeft₀ s hs).measurableEmbedding.mutuallySingular_map h
  rw [show ⇑(Homeomorph.mulLeft₀ s hs) = fun x => s * x from rfl,
    Real.map_volume_mul_left hs] at this
  exact this.mono_ac Measure.AbsolutelyContinuous.rfl
    (Measure.absolutelyContinuous_smul (by simp [hs]))

/-- Scaling `x ↦ s x` keeps a measure absolutely continuous. -/
theorem map_mul_absolutelyContinuous {ν : Measure ℝ} (h : ν ≪ volume) {s : ℝ} (hs : s ≠ 0) :
    ν.map (fun x => s * x) ≪ volume := by
  have := h.map (measurable_const_mul s)
  rw [Real.map_volume_mul_left hs] at this
  exact this.trans Measure.smul_absolutelyContinuous

/-- The absolutely continuous part of a combination of scaled copies of `ν` is the same
combination of scaled copies of the absolutely continuous part of `ν`. -/
theorem withDensity_rnDeriv_sum_map {ι : Type*} (I : Finset ι) (a s : ι → ℝ)
    (hs : ∀ i ∈ I, s i ≠ 0) (ν : Measure ℝ) [IsFiniteMeasure ν] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ = ∑ i ∈ I, ENNReal.ofReal (a i) • ν.map (fun x => s i * x)) :
    volume.withDensity (μ.rnDeriv volume) =
      ∑ i ∈ I, ENNReal.ofReal (a i) • (volume.withDensity (ν.rnDeriv volume)).map
        (fun x => s i * x) := by
  set νa := volume.withDensity (ν.rnDeriv volume)
  set S := ∑ i ∈ I, ENNReal.ofReal (a i) • (ν.singularPart volume).map (fun x => s i * x)
  set A := ∑ i ∈ I, ENNReal.ofReal (a i) • νa.map (fun x => s i * x)
  have hsum : μ = S + A := by
    rw [hμ, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_add, ← Measure.map_add _ _ (measurable_const_mul _),
      ← Measure.haveLebesgueDecomposition_add]
  have hS : S ⟂ₘ volume := Finset.sum_induction _ (· ⟂ₘ volume)
    (fun _ _ h1 h2 => h1.add_left h2) Measure.MutuallySingular.zero_left
    fun i hi => (map_mul_mutuallySingular (Measure.mutuallySingular_singularPart _ _)
      (hs i hi)).smul _
  have hA : A ≪ volume := Finset.sum_induction _ (fun m => Measure.AbsolutelyContinuous m volume)
    (fun _ _ h1 h2 => h1.add_left h2) (Measure.AbsolutelyContinuous.zero _)
    fun i hi => (map_mul_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
      (hs i hi)).smul_left _
  have : IsFiniteMeasure A := isFiniteMeasure_of_le μ (by rw [hsum]; exact Measure.le_add_left le_rfl)
  calc volume.withDensity (μ.rnDeriv volume) = volume.withDensity (A.rnDeriv volume) :=
        (Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _) hS
          (by rw [Measure.withDensity_rnDeriv_eq A volume hA]; exact hsum)).symm
    _ = A := Measure.withDensity_rnDeriv_eq A volume hA

/-- Real values of a combination of finite measures. -/
theorem toReal_sum_smul_apply {ι : Type*} (I : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (m : ι → Measure ℝ) (hm : ∀ i ∈ I, IsFiniteMeasure (m i)) (E : Set ℝ) :
    ((∑ i ∈ I, ENNReal.ofReal (a i) • m i) E).toReal = ∑ i ∈ I, a i * (m i E).toReal := by
  rw [FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_sum (fun i hi => by
    have := hm i hi
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine sum_congr rfl fun i hi => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha i hi)]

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
  classical
  set νac := volume.withDensity (μ.rnDeriv volume) with hνac
  rw [← Measure.withDensity_rnDeriv_eq_zero]
  have hfin : IsFiniteMeasure νac := isFiniteMeasure_of_le μ (Measure.withDensity_rnDeriv_le μ volume)
  suffices h0 : νac Set.univ = 0 from Measure.measure_univ_eq_zero.1 h0
  set V := (νac Set.univ).toReal with hV
  have key : ∀ ε > 0, ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧
      κ * V - ε ≤ (νac U).toReal := by
    intro ε hε
    obtain ⟨I, G, a, s, η, ν, hν, hGI, hpos, hν1, hμ, hκG, hlen, htail⟩ := h ε hε
    set νa := volume.withDensity (ν.rnDeriv volume) with hνa
    have hνa_le : νa ≤ ν := Measure.withDensity_rnDeriv_le ν volume
    have : IsFiniteMeasure νa := isFiniteMeasure_of_le ν hνa_le
    have hmapfin : ∀ i ∈ I, IsFiniteMeasure (νa.map fun x => s i * x) := fun i _ => inferInstance
    have hdec := withDensity_rnDeriv_sum_map I a s (fun i hi => (hpos i hi).2.1.ne') ν μ hμ
    rw [← hνac] at hdec
    set B := (νa Set.univ).toReal with hB
    set U := ⋃ i ∈ G, Set.Ioc (s i * (1 - η i)) (s i)
    refine ⟨U, Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc, ?_, ?_⟩
    · calc volume U ≤ ∑ i ∈ G, volume (Set.Ioc (s i * (1 - η i)) (s i)) := measure_biUnion_finset_le _ _
        _ = ∑ i ∈ G, ENNReal.ofReal (s i * η i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Real.volume_Ioc]
          ring_nf
        _ = ENNReal.ofReal (∑ i ∈ G, s i * η i) := (ENNReal.ofReal_sum_of_nonneg fun i hi =>
          mul_nonneg (hpos i (hGI hi)).2.1.le (hpos i (hGI hi)).2.2).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hlen
    · have hVeq : V = B * ∑ i ∈ I, a i := by
        rw [hV, hdec, toReal_sum_smul_apply I a (fun i hi => (hpos i hi).1) _ hmapfin, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, Set.preimage_univ, mul_comm]
      have hwin : ∀ i ∈ G, B - (ν (Set.Iic (1 - η i))).toReal ≤
          ((νa.map fun x => s i * x) U).toReal := by
        intro i hi
        obtain ⟨-, hs0, hη0⟩ := hpos i (hGI hi)
        rw [Measure.map_apply (measurable_const_mul _) (Finset.measurableSet_biUnion _
          fun _ _ => measurableSet_Ioc)]
        have hsub : Set.Ioc (1 - η i) 1 ⊆ (fun x => s i * x) ⁻¹' U := by
          intro x hx
          simp only [Set.mem_preimage, U, Set.mem_iUnion, Set.mem_Ioc]
          exact ⟨i, hi, mul_lt_mul_of_pos_left hx.1 hs0, by nlinarith [hx.2]⟩
        have hcover : Set.univ ⊆ Set.Iic (1 - η i) ∪ Set.Ioc (1 - η i) 1 ∪ Set.Ioi 1 := by
          intro x _
          by_cases h1 : x ≤ 1 - η i
          · exact Or.inl (Or.inl h1)
          by_cases h2 : x ≤ 1
          · exact Or.inl (Or.inr ⟨not_le.1 h1, h2⟩)
          · exact Or.inr (not_le.1 h2)
        have h3 : νa Set.univ ≤ ν (Set.Iic (1 - η i)) + νa ((fun x => s i * x) ⁻¹' U) := by
          calc νa Set.univ ≤ νa (Set.Iic (1 - η i) ∪ Set.Ioc (1 - η i) 1 ∪ Set.Ioi 1) :=
                measure_mono hcover
            _ ≤ νa (Set.Iic (1 - η i)) + νa (Set.Ioc (1 - η i) 1) + νa (Set.Ioi 1) :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
            _ ≤ ν (Set.Iic (1 - η i)) + νa ((fun x => s i * x) ⁻¹' U) + ν (Set.Ioi 1) :=
                add_le_add (add_le_add (hνa_le _) (measure_mono hsub)) (hνa_le _)
            _ = _ := by rw [hν1, add_zero]
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h3
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
        linarith
      rw [hdec, toReal_sum_smul_apply I a (fun i hi => (hpos i hi).1) _ hmapfin]
      have hdrop : ∑ i ∈ G, a i * ((νa.map fun x => s i * x) U).toReal ≤
          ∑ i ∈ I, a i * ((νa.map fun x => s i * x) U).toReal :=
        sum_le_sum_of_subset_of_nonneg hGI fun i hi _ =>
          mul_nonneg (hpos i hi).1 ENNReal.toReal_nonneg
      have hG : ∑ i ∈ G, a i * (B - (ν (Set.Iic (1 - η i))).toReal) ≤
          ∑ i ∈ G, a i * ((νa.map fun x => s i * x) U).toReal :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hwin i hi) (hpos i (hGI hi)).1
      have hexp : ∑ i ∈ G, a i * (B - (ν (Set.Iic (1 - η i))).toReal) =
          B * ∑ i ∈ G, a i - ∑ i ∈ G, a i * (ν (Set.Iic (1 - η i))).toReal := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
      rw [hVeq]
      nlinarith [mul_le_mul_of_nonneg_left hκG hB0]
  have hac : ∀ δ > 0, ∃ ε > 0, ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal ε →
      (νac U).toReal ≤ δ := by
    intro δ hδ
    have hint : ∫⁻ x, μ.rnDeriv volume x ∂volume ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hνac]
      exact measure_ne_top _ _
    obtain ⟨ε', hε', hε'U⟩ := exists_pos_setLIntegral_lt_of_measure_lt hint
      (ENNReal.ofReal_pos.2 hδ).ne'
    obtain ⟨ε, hε, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < ε' := by
      rcases lt_or_ge ε' ⊤ with hlt | hge
      · refine ⟨ε'.toReal / 2, half_pos (ENNReal.toReal_pos hε'.ne' hlt.ne), ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hlt.ne]
        linarith [ENNReal.toReal_pos hε'.ne' hlt.ne]
      · exact ⟨1, one_pos, (ENNReal.ofReal_lt_top).trans_le hge⟩
    refine ⟨ε, hε, fun U hUm hU => ?_⟩
    have h1 := hε'U U (hU.trans_lt hεε')
    have h2 : νac U ≤ ∫⁻ x in U, μ.rnDeriv volume x ∂volume := by
      rw [hνac]
      exact (withDensity_apply _ hUm).le
    have h3 := (h2.trans h1.le)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal hδ.le] at this
  have hV0 : κ * V ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε, hε'⟩ := hac (δ / 2) (half_pos hδ)
    obtain ⟨U, hUm, hUv, hUν⟩ := key (min ε (δ / 2)) (lt_min hε (half_pos hδ))
    have := hε' U hUm (hUv.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    linarith [min_le_right ε (δ / 2)]
  have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
  have : V = 0 := by nlinarith
  rw [hV, ENNReal.toReal_eq_zero_iff] at this
  exact this.resolve_right (measure_ne_top _ _)

/-! ### Estimates over primes -/

/-- **Mertens' first theorem, upper bound** (elementary): `Σ_{p ≤ n} log p / p ≤ log n + 2`, from
`Σ_{p ≤ n} log p ⌊n/p⌋ ≤ log n!` and `∏_{p ≤ n} p ≤ 4^n`. -/
theorem sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p ≤ Real.log n + 2 := by
  classical
  set Q := (range (n + 1)).filter Nat.Prime with hQ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : ∀ m < n, (m + 1).primeFactors = Q.filter (· ∣ m + 1) := by
    intro m hm
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, hQ, mem_range]
    constructor
    · rintro ⟨hp, hd, -⟩
      exact ⟨⟨by have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega, hp⟩, hd⟩
    · rintro ⟨⟨-, hp⟩, hd⟩
      exact ⟨hp, hd, Nat.succ_ne_zero m⟩
  have hlogm : ∀ m < n, ∑ p ∈ Q.filter (· ∣ m + 1), Real.log p ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    rw [← hfac m hm, ← Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Real.log_le_log (prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
    have := Nat.le_of_dvd (Nat.succ_pos m) (Nat.prod_primeFactors_dvd (m + 1))
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have h1 : ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) ≤ Real.log ((n.factorial : ℕ) : ℝ) := by
    have hcount : ∀ p ∈ Q, ((n / p : ℕ) : ℝ) = ∑ m ∈ range n, if p ∣ m + 1 then (1 : ℝ) else 0 := by
      intro p _
      rw [← Nat.card_multiples n p, sum_boole]
    calc ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ)
        = ∑ m ∈ range n, ∑ p ∈ Q.filter (· ∣ m + 1), Real.log p := by
          have e1 : ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) =
              ∑ p ∈ Q, ∑ m ∈ range n, if p ∣ m + 1 then Real.log p else 0 :=
            sum_congr rfl fun p hp => by
              rw [hcount p hp, mul_sum]
              exact sum_congr rfl fun m _ => by split_ifs <;> simp
          rw [e1, sum_comm]
          exact sum_congr rfl fun m _ => (sum_filter _ _).symm
      _ ≤ ∑ m ∈ range n, Real.log ((m + 1 : ℕ) : ℝ) :=
          sum_le_sum fun m hm => hlogm m (mem_range.1 hm)
      _ = Real.log ((n.factorial : ℕ) : ℝ) := by
          rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
            Real.log_prod (fun m _ => by positivity)]
  have h2 : ∑ p ∈ Q, Real.log p ≤ n * Real.log 4 := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.1 hp).2.ne_zero), ← Real.log_pow]
    refine Real.log_le_log (prod_pos fun p hp => by exact_mod_cast (mem_filter.1 hp).2.pos) ?_
    have := primorial_le_four_pow n
    rw [primorial] at this
    rw [← Nat.cast_prod, ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Nat.cast_le.2 this
  have h3 : Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have h4 : ∀ p ∈ Q, (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.pos
    rw [div_le_iff₀ hp0]
    have h := Nat.lt_div_mul_add (a := n) (mem_filter.1 hp).2.pos
    have : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
    nlinarith
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have h5 : (n : ℝ) * ∑ p ∈ Q, Real.log p / p ≤
      ∑ p ∈ Q, Real.log p * (((n / p : ℕ) : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    calc (n : ℝ) * (Real.log p / p) = Real.log p * (n / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4 p hp) hlp
  have h6 : ∑ p ∈ Q, Real.log p * (((n / p : ℕ) : ℝ) + 1) =
      ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) + ∑ p ∈ Q, Real.log p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have : (n : ℝ) * ∑ p ∈ Q, Real.log p / p ≤ n * (Real.log n + 2) := by nlinarith
  exact le_of_mul_le_mul_left this hnR

/-- `Σ_{T ⊆ Q} (1/w_T) Σ_{p ∈ T} g(p) = (1/h_Q) Σ_{p ∈ Q} g(p)/p`: under the weights `1/w_T`
(the density of `n` whose primes in `Q` are `T`), each `p` lies in `T` with probability `1/p`. -/
theorem sum_inv_wT_mul_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (g : ℕ → ℝ) :
    ∑ T ∈ Q.powerset, 1 / wT T * ∑ p ∈ T, g p = 1 / hT Q * ∑ p ∈ Q, g p / p := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q hq ih =>
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q (mem_insert_self _ _)).two_le
    have hins : ∀ T ∈ Q.powerset, 1 / wT (insert q T) * ∑ p ∈ insert q T, g p =
        1 / (q - 1) * (g q * (1 / wT T) + 1 / wT T * ∑ p ∈ T, g p) := by
      intro T hT'
      have hqT : q ∉ T := fun h => hq (mem_powerset.1 hT' h)
      rw [wT, prod_insert hqT, ← wT, sum_insert hqT]
      have := one_le_wT (fun p hp => hQ' p (mem_powerset.1 hT' hp))
      have : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hTi : hT (insert q Q) = (1 - 1 / (q : ℝ)) * hT Q := by rw [hT, hT, prod_insert hq]
    rw [sum_powerset_insert hq, sum_congr rfl hins, ← mul_sum, sum_add_distrib, ← mul_sum,
      sum_inv_wT hQ', ih hQ', hTi, sum_insert hq]
    have := hT_pos hQ'
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    have : (1 - 1 / (q : ℝ)) ≠ 0 := by
      have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    field_simp
    ring

/-- **Markov over divisibility patterns**: the weight of the `T ⊆ Q` with `Σ_{p ∈ T} g(p) > A` is at
most `(1/h_Q) Σ_{p ∈ Q} g(p)/p / A`. -/
theorem sum_inv_wT_bad_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    {A : ℝ} (hA : 0 < A) :
    ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / wT T ≤ 1 / hT Q * (∑ p ∈ Q, g p / p) / A := by
  have hw : ∀ T ∈ Q.powerset, 0 ≤ 1 / wT T := fun T hT' =>
    div_nonneg zero_le_one (zero_le_one.trans (one_le_wT fun p hp => hQ p (mem_powerset.1 hT' hp)))
  calc ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / wT T
      ≤ ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / wT T * ((∑ p ∈ T, g p) / A) :=
        sum_le_sum fun T hT' => le_mul_of_one_le_right (hw T (mem_filter.1 hT').1)
          ((one_le_div hA).2 (mem_filter.1 hT').2.le)
    _ ≤ ∑ T ∈ Q.powerset, 1 / wT T * ((∑ p ∈ T, g p) / A) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT' _ =>
          mul_nonneg (hw T hT') (div_nonneg (sum_nonneg fun p _ => hg p) hA.le)
    _ = 1 / hT Q * (∑ p ∈ Q, g p / p) / A := by
        simp_rw [← mul_div_assoc]
        rw [← sum_div, sum_inv_wT_mul_sum hQ]

/-- `1/h_{P_y} = ∏_{p < y} p/(p-1) ≤ y - 1`. -/
theorem inv_hT_primesBelow_le (y : ℕ) (hy : 2 ≤ y) :
    1 / hT ((range y).filter Nat.Prime) ≤ y - 1 := by
  induction y, hy using Nat.le_induction with
  | base => norm_num [hT, show (range 2).filter Nat.Prime = ∅ by decide]
  | succ y hy ih =>
    have hP : ∀ p ∈ (range y).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
    have hpos := hT_pos hP
    have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
    rw [range_add_one, filter_insert]
    split_ifs with hp
    · have hy' : y ∉ (range y).filter Nat.Prime := by simp
      rw [hT, prod_insert hy', ← hT]
      have hk : 0 < 1 - 1 / (y : ℝ) := by
        have : 1 / (y : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        linarith
      have h1 : 1 / ((1 - 1 / (y : ℝ)) * hT ((range y).filter Nat.Prime)) =
          y / (y - 1) * (1 / hT ((range y).filter Nat.Prime)) := by
        have : (y : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [h1]
      calc (y : ℝ) / (y - 1) * (1 / hT ((range y).filter Nat.Prime)) ≤ y / (y - 1) * (y - 1) :=
            mul_le_mul_of_nonneg_left ih (div_nonneg (by linarith) (by linarith))
        _ = ((y + 1 : ℕ) : ℝ) - 1 := by
            have : (y : ℝ) - 1 ≠ 0 := by linarith
            field_simp
            push_cast
            ring
    · push_cast
      linarith

/-- `Σ_{T ⊆ P_y} 1/∏_{p ∈ T} p = ∏_{p < y} (1 + 1/p) ≤ y - 1`. -/
theorem sum_inv_prod_le (y : ℕ) (hy : 2 ≤ y) :
    ∑ T ∈ ((range y).filter Nat.Prime).powerset, 1 / ∏ p ∈ T, (p : ℝ) ≤ y - 1 := by
  have hP : ∀ p ∈ (range y).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h1 : ∀ T ∈ ((range y).filter Nat.Prime).powerset,
      1 / ∏ p ∈ T, (p : ℝ) = ∏ p ∈ T, 1 / (p : ℝ) := by
    intro T _
    rw [one_div, ← prod_inv_distrib]
    simp only [one_div]
  rw [sum_congr rfl h1, ← prod_one_add]
  refine le_trans ?_ (inv_hT_primesBelow_le y hy)
  rw [hT, one_div, ← prod_inv_distrib]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hk : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [le_inv_comm₀ (by positivity) hk, inv_eq_one_div, le_div_iff₀ (by positivity)]
  have : 0 < 1 / (p : ℝ) := by positivity
  nlinarith

/-- `1 - 1/p ≥ exp(-2/p)` for `p ≥ 2`. -/
theorem exp_le_one_sub_inv {p : ℝ} (hp : 2 ≤ p) : Real.exp (-(2 * (1 / p))) ≤ 1 - 1 / p := by
  have hk : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [← Real.exp_log hk, Real.exp_le_exp]
  have h1 := Real.one_sub_inv_le_log_of_pos hk
  have hq0 : 0 < 1 / p := by positivity
  have hq : 1 / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have : (1 - 1 / p)⁻¹ ≤ 1 + 2 * (1 / p) := by
    rw [inv_le_iff_one_le_mul₀ hk]
    nlinarith
  linarith

/-- `∏_{y ≤ p < y^8} (1 - 1/p) ≥ e^{-18}` once `log y ≥ 2`: `Σ_{y ≤ p < y^8} 1/p ≤ 9`. -/
theorem hT_large_primes_ge {y : ℕ} (hy : 2 ≤ Real.log y) :
    Real.exp (-18) ≤ hT (((range (y ^ 8)).filter Nat.Prime).filter (y ≤ ·)) := by
  set R := ((range (y ^ 8)).filter Nat.Prime).filter (y ≤ ·) with hR
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => (mem_filter.1 (mem_filter.1 hp).1).2
  have hy1 : (1 : ℝ) < y := by
    by_contra h
    push_neg at h
    have : Real.log y ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h
    linarith
  have hy0 : 1 ≤ y := by exact_mod_cast hy1.le
  have hlogy : 0 < Real.log y := by linarith
  -- Σ_R 1/p ≤ (1/log y) Σ_{p < y^8} log p / p ≤ 9
  have hsum : ∑ p ∈ R, 1 / (p : ℝ) ≤ 9 := by
    have h1 : ∀ p ∈ R, 1 / (p : ℝ) ≤ (Real.log p / p) / Real.log y := by
      intro p hp
      have hyp : y ≤ p := (mem_filter.1 hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hRp p hp).pos
      have : Real.log y ≤ Real.log p := Real.log_le_log (by positivity) (by exact_mod_cast hyp)
      rw [le_div_iff₀ hlogy, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp0]
      linarith
    have hN : 1 ≤ y ^ 8 - 1 + 1 := by omega
    have h2 : ∑ p ∈ R, Real.log p / p ≤ ∑ p ∈ (range (y ^ 8 - 1 + 1)).filter Nat.Prime,
        Real.log p / p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      intro p hp
      have := (mem_filter.1 hp).1
      rw [mem_filter, mem_range] at this ⊢
      exact ⟨by omega, this.2⟩
    have h3 := sum_log_div_le (y ^ 8 - 1) (by
      have : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ hy0
      have : 2 ≤ y := by
        by_contra h
        push_neg at h
        interval_cases y
        · simp at hy1
      have : 2 ^ 8 ≤ y ^ 8 := Nat.pow_le_pow_left this 8
      omega)
    have h4 : Real.log ((y ^ 8 - 1 : ℕ) : ℝ) ≤ 8 * Real.log y := by
      have e : 8 * Real.log y = Real.log ((y : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      rw [e]
      refine Real.log_le_log (by
        have : 2 ≤ y ^ 8 := by
          have : 2 ≤ y := by
            by_contra h
            push_neg at h
            interval_cases y
            · simp at hy1
          calc 2 ≤ y := this
            _ ≤ y ^ 8 := Nat.le_self_pow (by norm_num) y
        exact_mod_cast (by omega : 0 < y ^ 8 - 1)) ?_
      have : y ^ 8 - 1 ≤ y ^ 8 := Nat.sub_le _ _
      exact_mod_cast this
    calc ∑ p ∈ R, 1 / (p : ℝ) ≤ ∑ p ∈ R, (Real.log p / p) / Real.log y := sum_le_sum h1
      _ = (∑ p ∈ R, Real.log p / p) / Real.log y := (sum_div _ _ _).symm
      _ ≤ (8 * Real.log y + 2) / Real.log y := by
          refine div_le_div_of_nonneg_right ?_ hlogy.le
          linarith
      _ ≤ 9 := by
          rw [div_le_iff₀ hlogy]
          linarith
  calc Real.exp (-18) ≤ Real.exp (∑ p ∈ R, -(2 * (1 / (p : ℝ)))) := by
        rw [Real.exp_le_exp, sum_neg_distrib, ← mul_sum]
        linarith
    _ = ∏ p ∈ R, Real.exp (-(2 * (1 / (p : ℝ)))) := Real.exp_sum _ _
    _ ≤ hT R := prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp =>
        exp_le_one_sub_inv (by exact_mod_cast (hRp p hp).two_le)

/-- Tail of the right limit: `G(1 - η+) ≤ 4/(N η)`. -/
theorem rightLim_D_tail {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    Function.rightLim (D ((range N).filter Nat.Prime) ∅) (1 - η) ≤ 4 / (N * η) := by
  have hP : ∀ p ∈ (range N).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h1 := (D_empty_mono hP).rightLim_le (by linarith : 1 - η < 1 - η / 2)
  have h2 := D_empty_tail hN (half_pos hη)
  have : 2 / ((N : ℝ) * (η / 2)) = 4 / (N * η) := by
    have : (N : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact ne_of_gt (by linarith)
    field_simp
    ring
  linarith

theorem muPhi_mutuallySingular : muPhi.MutuallySingular volume := by
  classical
  refine mutuallySingular_of_scaled_copies (ι := Finset ℕ) muPhi (κ := Real.exp (-18) / 2)
    (by positivity) fun ε hε => ?_
  obtain ⟨y, hy8, hyε⟩ : ∃ y : ℕ, 8 ≤ y ∧ 4 / (y : ℝ) ≤ ε := by
    refine ⟨max 8 ⌈4 / ε⌉₊, le_max_left _ _, ?_⟩
    have h1 : 4 / ε ≤ ((max 8 ⌈4 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hpos : (0 : ℝ) < ((max 8 ⌈4 / ε⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_max_left 8 _))
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  have hyR : (8 : ℝ) ≤ y := by exact_mod_cast hy8
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : 2 ≤ Real.log y := by
    have : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) hyR
    have h8 : 2 < Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  set P := (range (y ^ 8)).filter Nat.Prime with hP_def
  set Py := (range y).filter Nat.Prime with hPy_def
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hPy : ∀ p ∈ Py, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hPyP : Py ⊆ P := by
    intro p hp
    simp only [hPy_def, hP_def, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.le_self_pow (by norm_num) y), hp.2⟩
  have hsubP : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT' p hp => hP p (mem_powerset.1 hT' hp)
  set G := Py.powerset.filter (fun T : Finset ℕ => ¬ (4 * Real.log y < ∑ p ∈ T, Real.log (p : ℝ)))
    with hG
  have hGsub : G ⊆ P.powerset := fun T hT' =>
    mem_powerset.2 ((mem_powerset.1 (mem_filter.1 hT').1).trans hPyP)
  have hGPy : ∀ T ∈ G, T ⊆ Py := fun T hT' => mem_powerset.1 (mem_filter.1 hT').1
  have hprod : ∀ T ∈ G, ∏ p ∈ T, (p : ℝ) ≤ (y : ℝ) ^ 4 := by
    intro T hT'
    have h := not_lt.1 (mem_filter.1 hT').2
    have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by
      exact_mod_cast (hPy p (hGPy T hT' hp)).pos
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_prod (fun p hp => by
      exact_mod_cast (hPy p (hGPy T hT' hp)).ne_zero), Real.log_pow]
    push_cast
    linarith
  have hinvPy : 1 / hT Py ≤ y := by
    have := inv_hT_primesBelow_le y (by omega)
    linarith
  have hwPy : ∀ T ∈ Py.powerset, 0 ≤ 1 / wT T := fun T hT' =>
    div_nonneg zero_le_one (zero_le_one.trans (one_le_wT fun p hp => hPy p (mem_powerset.1 hT' hp)))
  have hsumG : ∑ T ∈ G, 1 / wT T ≤ 1 / hT Py := by
    rw [← sum_inv_wT hPy]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT' _ => hwPy T hT'
  refine ⟨P.powerset, G, fun T => 1 / wT T, hT, fun T => 1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ)),
    lam hP, inferInstance, hGsub, fun T hT' => ⟨div_nonneg zero_le_one
      (zero_le_one.trans (one_le_wT (hsubP T hT'))), hT_pos (hsubP T hT'), by
        have : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hsubP T hT' p hp).pos
        positivity⟩, lam_Ioi_one hP, muPhi_eq_sum hP, ?_, ?_, ?_⟩
  · -- weight: the good patterns carry a fixed share
    rw [sum_inv_wT hP]
    have hbad := sum_inv_wT_bad_le hPy (fun p : ℕ => Real.log (p : ℝ)) (fun p => Real.log_natCast_nonneg p)
      (by positivity : 0 < 4 * Real.log y)
    have hmert : ∑ p ∈ Py, Real.log p / p ≤ Real.log y + 2 := by
      have hPy' : Py = (range (y - 1 + 1)).filter Nat.Prime := by
        rw [hPy_def, Nat.sub_add_cancel (by omega)]
      rw [hPy']
      refine (sum_log_div_le (y - 1) (by omega)).trans ?_
      have : Real.log ((y - 1 : ℕ) : ℝ) ≤ Real.log y :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < y - 1)) (by exact_mod_cast Nat.sub_le y 1)
      linarith
    have hsplit := sum_filter_add_sum_filter_not Py.powerset
      (fun T : Finset ℕ => 4 * Real.log y < ∑ p ∈ T, Real.log (p : ℝ)) (fun T => 1 / wT T)
    rw [sum_inv_wT hPy] at hsplit
    have hhalf : 1 / hT Py * (∑ p ∈ Py, Real.log p / p) / (4 * Real.log y) ≤ 1 / hT Py / 2 := by
      have hpos : 0 < 1 / hT Py := one_div_pos.2 (hT_pos hPy)
      rw [div_le_iff₀ (by positivity),
        show 1 / hT Py / 2 * (4 * Real.log y) = 1 / hT Py * (2 * Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have hGge : 1 / hT Py / 2 ≤ ∑ T ∈ G, 1 / wT T := by
      rw [hG]
      linarith
    -- h_P = h_{P_y} h_R with h_R ≥ e^{-18}
    have hsplitP : hT P = hT ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·)) * hT Py := by
      rw [hT, hT, hT, ← prod_filter_mul_prod_filter_not P (y ≤ ·)]
      congr 2
      ext p
      simp only [hP_def, hPy_def, mem_filter, mem_range, not_le]
      constructor
      · rintro ⟨⟨-, hp⟩, hpy⟩
        exact ⟨hpy, hp⟩
      · rintro ⟨hpy, hp⟩
        exact ⟨⟨lt_of_lt_of_le hpy (Nat.le_self_pow (by norm_num) y), hp⟩, hpy⟩
    have hR := hT_large_primes_ge hlogy
    have hTP := hT_pos hP
    have hTPy := hT_pos hPy
    have hRpos := lt_of_lt_of_le (Real.exp_pos (-18)) hR
    have : Real.exp (-18) / 2 * (1 / hT P) ≤ 1 / hT Py / 2 := by
      rw [hsplitP]
      calc Real.exp (-18) / 2 * (1 / (hT ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·)) * hT Py))
          = (Real.exp (-18) / hT ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·))) *
            (1 / hT Py / 2) := by field_simp
        _ ≤ 1 * (1 / hT Py / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hRpos).2 hR) (by positivity)
        _ = 1 / hT Py / 2 := one_mul _
    linarith
  · -- the windows are short
    calc ∑ T ∈ G, hT T * (1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ)))
        ≤ ∑ T ∈ Py.powerset, 1 / (y : ℝ) ^ 2 * (1 / ∏ p ∈ T, (p : ℝ)) := by
          refine (sum_le_sum fun T hT' => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => by positivity)
          have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPy p (hGPy T hT' hp)
          have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hTp p hp).pos
          rw [one_div_mul_one_div]
          exact mul_le_of_le_one_left (by positivity) (hT_le_one hTp)
      _ = 1 / (y : ℝ) ^ 2 * ∑ T ∈ Py.powerset, 1 / ∏ p ∈ T, (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 1 / (y : ℝ) ^ 2 * y := mul_le_mul_of_nonneg_left
          ((sum_inv_prod_le y (by omega)).trans (by linarith)) (by positivity)
      _ ≤ ε := by
          rw [one_div_mul_eq_div, pow_two, div_mul_eq_div_div, div_self hy0.ne']
          calc 1 / (y : ℝ) ≤ 4 / y := div_le_div_of_nonneg_right (by norm_num) hy0.le
            _ ≤ ε := hyε
  · -- the good copies have little mass below their windows
    have hN : 2 ≤ y ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) y)
    calc ∑ T ∈ G, 1 / wT T * ((lam hP) (Set.Iic (1 - 1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ))))).toReal
        ≤ ∑ T ∈ G, 1 / wT T * (4 / (y : ℝ) ^ 2) := by
          refine sum_le_sum fun T hT' => mul_le_mul_of_nonneg_left ?_ (hwPy T (mem_filter.1 hT').1)
          have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPy p (hGPy T hT' hp)
          have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hTp p hp).pos
          rw [lam_Iic, ENNReal.toReal_ofReal (rightLim_D_nonneg hP _)]
          refine (rightLim_D_tail hN (by positivity)).trans ?_
          have hpr := hprod T hT'
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          field_simp
          nlinarith [pow_pos hy0 4, pow_pos hy0 2]
      _ = (∑ T ∈ G, 1 / wT T) * (4 / (y : ℝ) ^ 2) := (sum_mul _ _ _).symm
      _ ≤ y * (4 / (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (hsumG.trans hinvPy) (by positivity)
      _ = 4 / y := by field_simp
      _ ≤ ε := hyε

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
