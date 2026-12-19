import FormalConjectures.ErdosProblems.«862»
import AquiferMemo.Sidon

/-!
Erdős 862 `variants.lower_bound`: Saxton–Thomason [SaTh15] lower bound on the number of
maximal Sidon subsets of `{1, …, N}`,
`∀ ε > 0, ∀ᶠ N in atTop, 2 ^ ((0.16 - ε) * N ^ (1 / 2)) ≤ numMaximalSidonSets N`.

Proof sketch (Bose–Chowla modular Sidon 4-lift + maximal extension + Lindström bound,
reusing `AquiferMemo.exists_modSidon_Icc_card_prime`, `AquiferMemo.exists_maximal_sidon_subset`,
and `AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`):
1. Given any modular Sidon set `S₁ ⊆ Icc 1 M` (injecting into `ZMod M`) and `k * M ≤ N`,
   each choice `f : S₁ → Option (Fin k)` selects at most one lift `s + r * M ∈ Icc 1 N` per
   `s ∈ S₁`. Distinct choices produce distinct Sidon subsets of `Icc 1 N`, giving at least
   `(k + 1) ^ S₁.card` Sidon subsets of `Icc 1 N`.
2. Taking `k = 4` and a Bose–Chowla modular Sidon set `S₁ ⊆ Icc 1 (p ^ 2 - 1)` of size `p`
   (`AquiferMemo.exists_modSidon_Icc_card_prime`) yields at least `5 ^ p` Sidon subsets of
   `Icc 1 N` whenever `4 * (p ^ 2 - 1) ≤ N`.
3. Every Sidon subset of `Icc 1 N` extends to a maximal one (`AquiferMemo.exists_maximal_sidon_subset`),
   and each maximal Sidon subset `B ⊆ Icc 1 N` has `|B| ≤ √N + N ^ (1 / 4) + 1`
   (`AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one`), hence at most `2 ^ (√N + N ^ (1 / 4) + 1)`
   subsets. Thus `5 ^ p ≤ numMaximalSidonSets N * 2 ^ (√N + N ^ (1 / 4) + 1)`.
4. Using `5 ^ 25 > 2 ^ 58` (so `2 ^ (58 / 25) ≤ 5`, where `(58 / 25) / 2 = 1.16`) and Mathlib's
   small prime gaps (`Nat.eventually_exists_prime_mem_Ioc_sub`) around `x = √N / 2`, eventually
   there is a prime `p` with `4 * (p ^ 2 - 1) ≤ N` and
   `(0.16 - ε) * N ^ (1 / 2) + (√N + N ^ (1 / 4) + 1) ≤ (58 / 25) * p`, giving the bound.
-/

open Filter
open scoped Classical

namespace Erdos862LowerBound

/-- The family of all Sidon subsets of `{1, …, N}` as a `Finset`. -/
noncomputable def sidonSubsetsFinset (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (fun A => IsSidon (A : Set ℕ))

/-- For any modular Sidon set `S₁ ⊆ {1, …, M}` (injecting into `ZMod M`) and any `k` with
`k * M ≤ N`, choosing at most one lift `s + r * M` (`0 ≤ r < k`) per element `s ∈ S₁`
produces `(k + 1) ^ S₁.card` distinct Sidon subsets of `{1, …, N}`. -/
lemma card_sidon_subsets_ge_of_modSidon {M k N : ℕ} (hM : 0 < M) (hkM : k * M ≤ N)
    (S₁ : Finset ℕ) (hS₁_sub : S₁ ⊆ Finset.Icc 1 M)
    (hS₁_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S₁ : Set ℕ))
    (hS₁_sidon : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      (a : ZMod M) + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    (k + 1) ^ S₁.card ≤ (sidonSubsetsFinset N).card := by
  let lift : (S₁ → Option (Fin k)) → Finset ℕ := fun f =>
    S₁.attach.biUnion (fun s => match f s with
      | none => ∅
      | some r => {s.1 + r.1 * M})
  have hmem : ∀ f, lift f ∈ sidonSubsetsFinset N := by
    intro f
    rw [sidonSubsetsFinset, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨a, ha, hxa⟩
      cases hf : f ⟨a, ha⟩ with
      | none => simp [hf] at hxa
      | some r =>
        simp only [hf, Finset.mem_singleton] at hxa
        subst hxa
        have ha_mem := Finset.mem_Icc.mp (hS₁_sub ha)
        have hr : r.1 + 1 ≤ k := r.2
        have hle : a + r.1 * M ≤ N := by
          calc a + r.1 * M ≤ M + r.1 * M := by linarith [ha_mem.2]
            _ = (r.1 + 1) * M := by ring
            _ ≤ k * M := Nat.mul_le_mul_right M hr
            _ ≤ N := hkM
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      have hextract : ∀ x ∈ (lift f : Set ℕ),
          ∃ s, ∃ hs : s ∈ S₁, ∃ r : Fin k, f ⟨s, hs⟩ = some r ∧ x = s + r.1 * M := by
        intro x hx
        simp only [lift, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Subtype.exists] at hx
        rcases hx with ⟨s, hs, hxs⟩
        cases hf : f ⟨s, hs⟩ with
        | none => simp [hf] at hxs
        | some r =>
          simp only [hf, Finset.mem_singleton] at hxs
          exact ⟨s, hs, r, hf, hxs⟩
      rcases hextract i₁ hi₁ with ⟨s₁, hs₁, r₁, hfr₁, hi₁_eq⟩
      rcases hextract j₁ hj₁ with ⟨t₁, ht₁, q₁, hfq₁, hj₁_eq⟩
      rcases hextract i₂ hi₂ with ⟨s₂, hs₂, r₂, hfr₂, hi₂_eq⟩
      rcases hextract j₂ hj₂ with ⟨t₂, ht₂, q₂, hfq₂, hj₂_eq⟩
      have hmod : (s₁ : ZMod M) + s₂ = t₁ + t₂ := by
        have hcast := congrArg (Nat.cast : ℕ → ZMod M) hsum
        simpa [hi₁_eq, hj₁_eq, hi₂_eq, hj₂_eq, ZMod.natCast_self] using hcast
      rcases hS₁_sidon s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hmod with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · left
        subst hs1 hs2
        have hrq₁ : r₁ = q₁ := Option.some.inj (hfr₁.symm.trans hfq₁)
        have hrq₂ : r₂ = q₂ := Option.some.inj (hfr₂.symm.trans hfq₂)
        exact ⟨by rw [hi₁_eq, hj₁_eq, hrq₁], by rw [hi₂_eq, hj₂_eq, hrq₂]⟩
      · right
        subst hs1 hs2
        have hrq₁ : r₁ = q₂ := Option.some.inj (hfr₁.symm.trans hfq₂)
        have hrq₂ : r₂ = q₁ := Option.some.inj (hfr₂.symm.trans hfq₁)
        exact ⟨by rw [hi₁_eq, hj₂_eq, hrq₁], by rw [hi₂_eq, hj₁_eq, hrq₂]⟩
  have hinj : Function.Injective (fun f : S₁ → Option (Fin k) =>
      (⟨lift f, hmem f⟩ : sidonSubsetsFinset N)) := by
    have hsome : ∀ (f g : S₁ → Option (Fin k)), lift f = lift g →
        ∀ s (r : Fin k), f s = some r → g s = some r := by
      intro f g hfg ⟨s, hs⟩ r hfs
      have hmem_lift : s + r.1 * M ∈ lift g := by
        rw [← hfg]
        simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨s, hs, by simp [hfs]⟩
      simp only [lift, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hmem_lift
      rcases hmem_lift with ⟨t, ht, hmem_t⟩
      cases hgt : g ⟨t, ht⟩ with
      | none => simp [hgt] at hmem_t
      | some q =>
        simp only [hgt, Finset.mem_singleton] at hmem_t
        have hmod : (s : ZMod M) = (t : ZMod M) := by
          have hcast := congrArg (Nat.cast : ℕ → ZMod M) hmem_t
          simpa [ZMod.natCast_self] using hcast
        have hst : s = t := hS₁_inj hs ht hmod
        subst hst
        have hrq_mul : r.1 * M = q.1 * M := by omega
        have hrq : r = q := Fin.ext (Nat.eq_of_mul_eq_mul_right hM hrq_mul)
        simpa [hrq] using hgt
    intro f g hfg
    have hfg' : lift f = lift g := congrArg Subtype.val hfg
    funext s
    cases hf : f s with
    | none =>
      cases hg : g s with
      | none => rfl
      | some q => exact absurd (hsome g f hfg'.symm s q hg) (by simp [hf])
    | some r => exact (hsome f g hfg' s r hf).symm
  calc (k + 1) ^ S₁.card
      = Fintype.card (S₁ → Option (Fin k)) := by
          simp [Fintype.card_option, Fintype.card_fin]
    _ ≤ Fintype.card (sidonSubsetsFinset N) := Fintype.card_le_of_injective _ hinj
    _ = (sidonSubsetsFinset N).card := Fintype.card_coe _

/-- For any prime `p` and `N` with `4 * (p ^ 2 - 1) ≤ N`, there are at least `5 ^ p` Sidon
subsets of `{1, …, N}` (via a 4-lift of a Bose–Chowla modular Sidon set). -/
lemma card_sidon_subsets_ge_five_pow {p N : ℕ} (hp : Nat.Prime p) (hN : 4 * (p ^ 2 - 1) ≤ N) :
    5 ^ p ≤ (sidonSubsetsFinset N).card := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨S₁, hsub, hcard, hinj, hsidon⟩ := AquiferMemo.exists_modSidon_Icc_card_prime p
  have hM : 0 < p ^ 2 - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have h := card_sidon_subsets_ge_of_modSidon hM hN S₁ hsub hinj hsidon
  simpa [hcard] using h

/-- Every Sidon subset of `{1, …, N}` is contained in a maximal one, and each maximal Sidon
subset has at most `√N + N ^ (1 / 4) + 1` elements (Lindström), giving an upper bound on
`(sidonSubsetsFinset N).card` in terms of `Erdos862.numMaximalSidonSets N`. -/
lemma card_sidon_subsets_le_numMaximalSidonSets_mul (N : ℕ) :
    ((sidonSubsetsFinset N).card : ℝ) ≤
      (Erdos862.numMaximalSidonSets N : ℝ) *
        (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
  let MFin : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun A => Set.IsMaximalSidonSetIn (A : Set ℕ) N)
  have hMFin_card : MFin.card = Erdos862.numMaximalSidonSets N := by
    rw [← Set.ncard_coe_finset MFin, Erdos862.numMaximalSidonSets]
    congr 1
    ext A
    simp [MFin, Finset.mem_powerset]
  have hcov : sidonSubsetsFinset N ⊆ MFin.biUnion Finset.powerset := by
    intro A₀ hA₀
    rw [sidonSubsetsFinset, Finset.mem_filter, Finset.mem_powerset] at hA₀
    obtain ⟨B, hA₀B, hBU, hB_sidon, hB_max⟩ :=
      AquiferMemo.exists_maximal_sidon_subset hA₀.1 hA₀.2
    refine Finset.mem_biUnion.mpr ⟨B, ?_, Finset.mem_powerset.mpr hA₀B⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hBU, ?_, hB_sidon, ?_⟩
    · intro x hx
      exact Finset.mem_Icc.mp (hBU hx)
    · intro x hx hxB
      have hmax := hB_max x (Finset.mem_Icc.mpr hx) hxB
      simpa [Finset.coe_insert, Set.union_singleton] using hmax
  have hcard_le : (sidonSubsetsFinset N).card ≤ ∑ B ∈ MFin, B.powerset.card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((sidonSubsetsFinset N).card : ℝ)
      ≤ ∑ B ∈ MFin, (B.powerset.card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ B ∈ MFin, (2 : ℝ) ^ (B.card : ℝ) := by
          refine Finset.sum_congr rfl (fun B _ => ?_)
          rw [Finset.card_powerset]
          push_cast
          rw [Real.rpow_natCast]
    _ ≤ ∑ _B ∈ MFin, (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun B hB => ?_)
          rw [Finset.mem_filter, Finset.mem_powerset] at hB
          have hB_le := AquiferMemo.sidon_card_le_sqrt_add_rpow_add_one B N hB.2.isSidon hB.1
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le
    _ = (Erdos862.numMaximalSidonSets N : ℝ) *
          (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hMFin_card]

/-- Elementary power comparison `2 ^ (58 / 25) ≤ 5` (since `2 ^ 58 ≤ 5 ^ 25`). -/
lemma two_rpow_58_div_25_le_five : (2 : ℝ) ^ (58 / 25 : ℝ) ≤ 5 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (25 : ℕ) ≠ 0) (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (58 / 25 : ℝ)) 25, ← Real.rpow_mul (by norm_num)]
  have h58 : (58 / 25 : ℝ) * ((25 : ℕ) : ℝ) = (58 : ℕ) := by norm_num
  rw [h58, Real.rpow_natCast]
  norm_num

/-- For every `ε > 0`, eventually for `N : ℕ` there exists a prime `p` with `4 * (p ^ 2 - 1) ≤ N`
and `(0.16 - ε) * N ^ (1 / 2) + (√N + N ^ (1 / 4) + 1) ≤ (58 / 25) * p`. -/
lemma eventually_exists_prime_and_exponent_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, Nat.Prime p ∧ 4 * (p ^ 2 - 1) ≤ N ∧
        ((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ) +
            (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) ≤
          (58 / 25 : ℝ) * (p : ℝ) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have h_tend : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil ((max b 0 * 2) ^ 2), fun N hN => ?_⟩
    have h1 : (max b 0 * 2) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have h2 : max b 0 * 2 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ max b 0 * 2)]
      exact Real.sqrt_le_sqrt h1
    linarith [le_max_left b 0]
  have h_prime : ∀ᶠ N : ℕ in atTop,
      ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) ∈ Set.Ioc ((1 - δ) * (Real.sqrt (N : ℝ) / 2))
        (Real.sqrt (N : ℝ) / 2) :=
    h_tend.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hδ)
  have h_tail : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (4⁻¹ : ℝ) + 1 ≤ (ε / 2) * Real.sqrt (N : ℝ) := by
    rw [eventually_atTop]
    refine ⟨Nat.ceil ((max (4 / ε) 1) ^ 4), fun N hN => ?_⟩
    let u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
    have hM_le : max (4 / ε) 1 ≤ u := by
      have hN' : (max (4 / ε) 1) ^ (4 : ℕ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      have hrpow := Real.rpow_le_rpow (by positivity) hN' (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      have h_id : ((max (4 / ε) 1) ^ (4 : ℕ)) ^ (4⁻¹ : ℝ) = max (4 / ε) 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h_id] at hrpow
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hM_le
    have hu_eps : 4 / ε ≤ u := le_trans (le_max_left _ _) hM_le
    have hu2 : 2 ≤ (ε / 2) * u := by
      have hmul := mul_le_mul_of_nonneg_left hu_eps (by positivity : 0 ≤ ε / 2)
      have h_eq : (ε / 2) * (4 / ε) = 2 := by field_simp; norm_num
      linarith
    have hu_sq : u ^ 2 = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have h_step : u + 1 ≤ (ε / 2) * u ^ 2 := by nlinarith
    simpa [u, hu_sq] using h_step
  filter_upwards [h_prime, h_tail] with N ⟨p, hp, hp_gt, hp_le⟩ htail
  refine ⟨p, hp, ?_, ?_⟩
  · have h2p : 2 * (p : ℝ) ≤ Real.sqrt (N : ℝ) := by linarith
    have hsq : (2 * (p : ℝ)) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2p 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
    have h4p : 4 * p ^ 2 ≤ N := by
      exact_mod_cast (by linarith : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (N : ℝ))
    omega
  · have h_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) :=
      (Real.sqrt_eq_rpow (N : ℝ)).symm
    have h58 : (58 / 25 : ℝ) * ((1 - δ) * (Real.sqrt (N : ℝ) / 2)) ≤ (58 / 25 : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hp_gt.le (by norm_num)
    have h_coeff : (0.16 : ℝ) - ε + 1 + ε / 2 ≤ (58 / 25 : ℝ) * ((1 - δ) / 2) := by
      linarith
    have h_mul : ((0.16 : ℝ) - ε + 1 + ε / 2) * Real.sqrt (N : ℝ) ≤
        (58 / 25 : ℝ) * ((1 - δ) / 2) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right h_coeff (Real.sqrt_nonneg _)
    rw [h_sqrt]
    have h58' : (58 / 25 : ℝ) * ((1 - δ) / 2) * Real.sqrt (N : ℝ) =
        (58 / 25 : ℝ) * ((1 - δ) * (Real.sqrt (N : ℝ) / 2)) := by ring
    linarith

/-- **Erdős Problem 862 (lower bound, Saxton–Thomason [SaTh15])**: for every `ε > 0`,
eventually `2 ^ ((0.16 - ε) * N ^ (1 / 2)) ≤ numMaximalSidonSets N`. -/
theorem erdos_862_variants_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        (Erdos862.numMaximalSidonSets N : ℝ) := by
  filter_upwards [eventually_exists_prime_and_exponent_bound ε hε] with N ⟨p, hp, hN, hexp⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) *
        (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1)
      = (2 : ℝ) ^ ((((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) +
          (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ ((58 / 25 : ℝ) * (p : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (58 / 25 : ℝ)) ^ p := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (5 : ℝ) ^ p :=
          pow_le_pow_left₀ (by positivity) two_rpow_58_div_25_le_five p
    _ ≤ ((sidonSubsetsFinset N).card : ℝ) := by
          exact_mod_cast card_sidon_subsets_ge_five_pow hp hN
    _ ≤ (Erdos862.numMaximalSidonSets N : ℝ) *
          (2 : ℝ) ^ (Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) :=
          card_sidon_subsets_le_numMaximalSidonSets_mul N

end Erdos862LowerBound
