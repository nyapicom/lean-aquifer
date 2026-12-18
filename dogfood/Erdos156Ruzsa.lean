import FormalConjectures.ErdosProblems.«156»
import AquiferMemo.Sidon

/-!
Erdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem [Ru98b],
`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)`.

次: Finish（メモ移動と `verify`）。

Proof sketch (Bose–Chowla modular Sidon lift + finite averaging, reusing `AquiferMemo.exists_modSidon_card_prime`):
1. Given large `N`, choose a prime `p` by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) with
   `X < p ≤ 2 * X`, where `X = ⌈(2500 * N * log N)^(1/3)⌉`. Set `M = p^2 - 1` and `L = N / M` (`L ≥ 12` for large `N`).
2. Take a Bose–Chowla modular Sidon set `S ⊆ [0, M)` of size `p` (`AquiferMemo.exists_modSidon_card_prime`),
   and shift it by `+1` to `S₁ ⊆ [1, M]` (`|S₁| = p`, Sidon mod `M`).
3. Work in `ZMod M` with the image `S_z` of `S₁`:
   - The nonzero differences `D = (S_z - S_z) \ {0}` have size `p(p - 1)`, so `R = univ \ D` has size `p - 1`.
   - Define the bad residues `T_z = S_z ∪ T₁ ∪ T₂`, where `T₁ = {r | 2 * |{x ∈ S_z | r - x ∈ R}| ≥ p}` (`|T₁| ≤ 2p`)
     and `T₂ = {r | 4 * |{(x, z) ∈ S_z² | 2x - z = r}| ≥ p}` (`|T₂| ≤ 4p`). Thus `|T_z| ≤ 7p`.
   - For every `r ∉ T_z`, the set of pairwise-distinct triples `(x, y, z) ∈ S_z³` with `x + y - z = r`
     has size `> p / 4`, and each `v ∈ S_z` appears in at most `4` such triples. A maximal vertex-disjoint
     subfamily `ℳ` has `48 * |ℳ| > p`, and lifts back to `S₁³`.
4. For any `k : S₁ → Fin L`, define the lifted set `A₀(k) = {s + M * (k s).val | s ∈ S₁} ⊆ [1, N]`.
   - `A₀(k)` is always Sidon (sums mod `M` determine the summands in `S₁`).
   - For any `n ∈ [1, N]` with `(n : ZMod M) ∉ T_z` and any triple `(x, y, z) ∈ ℳ_n`, the quotient
     `q = ((n : ℤ) + z - x - y) / M` lies in `[-1, L + 1]`. By a 3-rectangle argument, at least `L² / 25`
     of the `L³` triples `(u, v, w) ∈ (Fin L)³` satisfy `u + v - w = q`.
   - Because the `m` triples in `ℳ_n` are vertex-disjoint, induction on `ℳ_n` shows the number of `k`
     missing `n` is at most `L^p * (1 - 1 / (25 * L))^m ≤ L^p * exp(-p / (1200 * L)) < L^p / N`.
   - Summing over `n ∈ [1, N]` with `(n : ZMod M) ∉ T_z`, the average number of uncovered `n` is `< 1`,
     so some `k` covers EVERY `n ∈ [1, N]` with `(n : ZMod M) ∉ T_z` as `n + c = a + b` (`a, b, c ∈ A₀(k)`).
5. Extend `A₀(k)` to a maximal Sidon set `A ⊆ [1, N]`. Every element of `A` must satisfy `(a : ZMod M) ∈ T_z`.
   By distinctness of positive differences `a - b` divisible by `M` inside `A` (and `d ≤ 1 + d.choose 2`),
   `|A| ≤ |T_z| + N / M ≤ 7p + L ≤ 8p ≪ (N * log N)^(1/3)`.
-/

open Filter Asymptotics
open scoped Real

namespace Erdos156Ruzsa

-- ### Section 1: Sidon extension, modular difference bound, and modular lift

/-- Any Sidon subset `A₀ ⊆ [1, N]` extends to a maximal Sidon set `A ⊆ [1, N]`. -/
lemma exists_maximal_sidon_superset {N : ℕ} {A₀ : Finset ℕ}
    (hsub : A₀ ⊆ Finset.Icc 1 N) (hsid : IsSidon (A₀ : Set ℕ)) :
    ∃ A : Finset ℕ, A₀ ⊆ A ∧ A ⊆ Finset.Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
  classical
  let ℱ : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter fun A => A₀ ⊆ A ∧ IsSidon (A : Set ℕ)
  have hA₀_mem : A₀ ∈ ℱ := by
    simp [ℱ, Finset.mem_powerset, hsub, hsid]
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨A₀, hA₀_mem⟩
  simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hA_mem
  rcases hA_mem with ⟨hAsub, hA₀A, hAsid⟩
  refine ⟨A, hA₀A, hAsub, ?_, hAsid, ?_⟩
  · intro x hx
    exact Finset.mem_Icc.mp (hAsub hx)
  · intro x hxIcc hxA hsid'
    have hB_mem : insert x A ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr hxIcc, hAsub⟩,
        hA₀A.trans (Finset.subset_insert x A), ?_⟩
      simpa [Finset.coe_insert, Set.union_singleton] using hsid'
    have hle : (insert x A).card ≤ A.card := hA_max (insert x A) hB_mem
    have hlt : A.card < (insert x A).card := Finset.card_lt_card (Finset.ssubset_insert hxA)
    omega

/-- A maximal Sidon set `A ⊆ [1, N]` gives an upper bound `minMaximalSidonSet N ≤ A.card`. -/
lemma minMaximalSidonSet_le_of_exists {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    Erdos156.minMaximalSidonSet N ≤ A.card := by
  unfold Erdos156.minMaximalSidonSet
  apply Nat.sInf_le
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨A, ⟨hsub, hmax⟩, rfl⟩

/-- A Sidon subset `A ⊆ [1, N]` has at most `|T| + N / M` elements whose residues mod `M` lie in `T`:
within each residue class `t ∈ T`, pairs `b < a` give distinct positive multiples of `M` below `N`,
so `∑ |A_t| ≤ ∑ (1 + |A_t|.choose 2) ≤ |T| + N / M`. -/
lemma sidon_card_mod_subset_le {M N : ℕ} (hM : 1 ≤ M) (T : Finset (ZMod M))
    {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 N) (hsid : IsSidon (A : Set ℕ)) :
    (A.filter fun (a : ℕ) => (a : ZMod M) ∈ T).card ≤ T.card + N / M := by
  let A_T : Finset ℕ := A.filter fun (a : ℕ) => (a : ZMod M) ∈ T
  let F : ZMod M → Finset ℕ := fun t => A_T.filter fun (a : ℕ) => (a : ZMod M) = t
  let P : Finset ℕ → Finset (ℕ × ℕ) := fun S => (S ×ˢ S).filter fun p => p.1 < p.2
  have hcard_fiber : A_T.card = ∑ t ∈ T, (F t).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun (a : ℕ) => (a : ZMod M))
      (s := A_T) (t := T) (fun a ha => (Finset.mem_filter.mp ha).2)
  have hS_le : ∀ S : Finset ℕ, S.card ≤ 1 + (P S).card := by
    intro S
    by_cases hne : S.Nonempty
    · let m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      have himg_sub : (S.erase m).image (fun a => (m, a)) ⊆ P S := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rcases Finset.mem_erase.mp ha with ⟨ham, haS⟩
        have hle : m ≤ a := Finset.min'_le S a haS
        simp only [P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmS, haS⟩, lt_of_le_of_ne hle (Ne.symm ham)⟩
      have hcard_img : ((S.erase m).image (fun a => (m, a))).card = (S.erase m).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      have hle_P : (S.erase m).card ≤ (P S).card := by
        rw [← hcard_img]
        exact Finset.card_le_card himg_sub
      have herase : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem hmS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  let Q : Finset (ℕ × ℕ) :=
    (A_T ×ˢ A_T).filter fun p => p.1 < p.2 ∧ (p.1 : ZMod M) = (p.2 : ZMod M)
  have hdisj : Set.PairwiseDisjoint (T : Set (ZMod M)) (fun t => P (F t)) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P, F, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact hne (hp₁.1.1.2.symm.trans hp₂.1.1.2)
  have hbiUnion_sub : T.biUnion (fun t => P (F t)) ⊆ Q := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
    simp only [P, F, Finset.mem_filter, Finset.mem_product] at hpt
    simp only [Q, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hpt.1.1.1, hpt.1.2.1⟩, hpt.2, hpt.1.1.2.trans hpt.1.2.2.symm⟩
  have hsum_P_le : ∑ t ∈ T, (P (F t)).card ≤ Q.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hbiUnion_sub
  have hdvd_of_Q : ∀ p ∈ Q, M ∣ p.2 - p.1 := by
    intro p hp
    simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp
    have hlt : p.1 < p.2 := hp.2.1
    have hmod : (p.1 : ZMod M) = (p.2 : ZMod M) := hp.2.2
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (le_of_lt hlt), hmod, sub_self]
  have hQ_le : Q.card ≤ N / M := by
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => (p.2 - p.1) / M) (Q : Set (ℕ × ℕ))
        (Finset.Icc 1 (N / M) : Set ℕ) := by
      intro p hp
      have hp' : p ∈ Q := hp
      have hdvd : M ∣ p.2 - p.1 := hdvd_of_Q p hp'
      simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp'
      have hlt : p.1 < p.2 := hp'.2.1
      have haN : p.2 ≤ N := (Finset.mem_Icc.mp (hsub hp'.1.2.1)).2
      have hM_le : M ≤ p.2 - p.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.div_pos hM_le (by omega), Nat.div_le_div_right (by omega)⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 - p.1) / M) (Q : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hdvd₁ : M ∣ p₁.2 - p₁.1 := hdvd_of_Q p₁ hp₁
      have hdvd₂ : M ∣ p₂.2 - p₂.1 := hdvd_of_Q p₂ hp₂
      have hsub_eq : p₁.2 - p₁.1 = p₂.2 - p₂.1 := by
        dsimp only at heq
        calc p₁.2 - p₁.1 = M * ((p₁.2 - p₁.1) / M) := (Nat.mul_div_cancel' hdvd₁).symm
          _ = M * ((p₂.2 - p₂.1) / M) := by rw [heq]
          _ = p₂.2 - p₂.1 := Nat.mul_div_cancel' hdvd₂
      have hp₁' : p₁ ∈ Q := hp₁
      have hp₂' : p₂ ∈ Q := hp₂
      simp only [Q, A_T, Finset.mem_filter, Finset.mem_product] at hp₁' hp₂'
      have hsum_eq : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by omega
      have hcase := hsid p₁.2 hp₁'.1.2.1 p₂.2 hp₂'.1.2.1 p₂.1 hp₂'.1.1.1 p₁.1 hp₁'.1.1.1 hsum_eq
      rcases hcase with ⟨h2, h1⟩ | ⟨hcontra, _⟩
      · exact Prod.ext h1.symm h2
      · omega
    calc Q.card ≤ (Finset.Icc 1 (N / M)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = N / M := by simp
  calc A_T.card = ∑ t ∈ T, (F t).card := hcard_fiber
    _ ≤ ∑ t ∈ T, (1 + (P (F t)).card) := Finset.sum_le_sum fun t _ => hS_le (F t)
    _ = T.card + ∑ t ∈ T, (P (F t)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ T.card + Q.card := Nat.add_le_add_left hsum_P_le T.card
    _ ≤ T.card + N / M := Nat.add_le_add_left hQ_le T.card

/-- Lifting a modular Sidon set `S₁ ⊆ [1, M]` by arbitrary multiples of `M` produces a Sidon set
in `[1, N]` (whenever `k s < L` and `M * L ≤ N`). -/
lemma isSidon_lift_modSidon {M L N : ℕ} (hML : M * L ≤ N)
    {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ Finset.Icc 1 M)
    (hmod : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      ((a : ZMod M) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (k : ℕ → ℕ) (hk : ∀ s ∈ S₁, k s < L) :
    let A₀ := S₁.image fun s => s + M * k s
    A₀ ⊆ Finset.Icc 1 N ∧ IsSidon (A₀ : Set ℕ) := by
  dsimp only
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hsIcc := Finset.mem_Icc.mp (hS₁ hs)
    have hks : k s + 1 ≤ L := hk s hs
    have hleN : s + M * k s ≤ N := calc
      s + M * k s ≤ M + M * k s := Nat.add_le_add_right hsIcc.2 _
      _ = M * (k s + 1) := by ring
      _ ≤ M * L := Nat.mul_le_mul_left M hks
      _ ≤ N := hML
    exact Finset.mem_Icc.mpr ⟨by omega, hleN⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rcases Finset.mem_image.mp hi₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hj₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨s₂, hs₂, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨t₂, ht₂, rfl⟩
    have hcast : ((s₁ + M * k s₁ + (s₂ + M * k s₂) : ℕ) : ZMod M) =
        ((t₁ + M * k t₁ + (t₂ + M * k t₂) : ℕ) : ZMod M) := congrArg Nat.cast heq
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
    rcases hmod s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hcast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

-- ### Section 2: Vertex-disjoint modular triples from a Bose–Chowla set

/-- A Bose–Chowla modular Sidon set shifted into `[1, p² - 1]`, with injective reduction into
`ZMod (p² - 1)`. Reuses `AquiferMemo.exists_modSidon_card_prime`. -/
lemma exists_modSidon_Icc_card_prime (p : ℕ) [Fact p.Prime] :
    ∃ S₁ : Finset ℕ, S₁ ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ S₁.card = p ∧
      Set.InjOn (Nat.cast : ℕ → ZMod (p ^ 2 - 1)) (S₁ : Set ℕ) ∧
      ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
        ((a : ZMod (p ^ 2 - 1)) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨S, hSsub, hScard, hSsid⟩ := AquiferMemo.exists_modSidon_card_prime p
  refine ⟨S.image (· + 1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hs' : s < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hs)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), hScard]
  · intro a ha b hb hcast
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨sb, hsb, rfl⟩
    have hsa' : sa < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hsa)
    have hsb' : sb < p ^ 2 - 1 := Finset.mem_range.mp (hSsub hsb)
    have hcast' : (sa : ZMod (p ^ 2 - 1)) = (sb : ZMod (p ^ 2 - 1)) := by
      simpa [Nat.cast_add] using hcast
    have hmod : sa % (p ^ 2 - 1) = sb % (p ^ 2 - 1) :=
      (ZMod.natCast_eq_natCast_iff' sa sb (p ^ 2 - 1)).mp hcast'
    rw [Nat.mod_eq_of_lt hsa', Nat.mod_eq_of_lt hsb'] at hmod
    omega
  · intro a ha b hb c hc d hd hcast
    rcases Finset.mem_image.mp ha with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨sb, hsb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨sc, hsc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨sd, hsd, rfl⟩
    have hcast' : ((sa + sb : ℕ) : ZMod (p ^ 2 - 1)) = ((sc + sd : ℕ) : ZMod (p ^ 2 - 1)) := by
      have h1 : ((sa + sb : ℕ) : ZMod (p ^ 2 - 1)) + 2 =
          ((sc + sd : ℕ) : ZMod (p ^ 2 - 1)) + 2 := by
        push_cast at hcast ⊢
        linear_combination hcast
      exact add_right_cancel h1
    have hmod : (sa + sb) % (p ^ 2 - 1) = (sc + sd) % (p ^ 2 - 1) :=
      (ZMod.natCast_eq_natCast_iff' (sa + sb) (sc + sd) (p ^ 2 - 1)).mp hcast'
    rcases hSsid sa hsa sb hsb sc hsc sd hsd hmod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Pairwise vertex-disjointness of a finite family of triples. -/
def TriplesDisjoint {α : Type*} [DecidableEq α] (ℳ : Finset (α × α × α)) : Prop :=
  ∀ t₁ ∈ ℳ, ∀ t₂ ∈ ℳ, t₁ ≠ t₂ →
    Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset α) {t₂.1, t₂.2.1, t₂.2.2}

/-- Given a Sidon set `S_z ⊆ ZMod (p² - 1)` of size `p`, there is a bad set `T_z` of size `≤ 7p`
containing `S_z` such that every `r ∉ T_z` has a vertex-disjoint family `ℳ` of `> p / 48`
triples `(x, y, z) ∈ S_z³` with `x, y, z` pairwise distinct and `x + y - z = r`. -/
lemma exists_disjoint_triples_of_modSidon (p : ℕ) (hp : 2 ≤ p)
    (S_z : Finset (ZMod (p ^ 2 - 1))) (hcard : S_z.card = p)
    (hsid : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    ∃ T_z : Finset (ZMod (p ^ 2 - 1)), S_z ⊆ T_z ∧ T_z.card ≤ 7 * p ∧
      ∀ r : ZMod (p ^ 2 - 1), r ∉ T_z →
        ∃ ℳ : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)),
          p < 48 * ℳ.card ∧
          TriplesDisjoint ℳ ∧
          ∀ t ∈ ℳ, t.1 ∈ S_z ∧ t.2.1 ∈ S_z ∧ t.2.2 ∈ S_z ∧
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            t.1 + t.2.1 - t.2.2 = r := by
  classical
  have hp2_ge : 4 ≤ p ^ 2 := by nlinarith
  have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
  have hdiff : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a ≠ b → a - b = c - d → a = c ∧ b = d := by
    intro a ha b hb c hc d hd hab heq
    have hsum : a + d = c + b := by linear_combination heq
    rcases hsid a ha d hd c hc b hb hsum with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h1 hab
  let D : Finset (ZMod (p ^ 2 - 1)) := S_z.offDiag.image (fun xy => xy.1 - xy.2)
  have hD_card : D.card = p * p - p := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.offDiag_card, hcard]
    · intro xy₁ h₁ xy₂ h₂ heq
      rcases Finset.mem_offDiag.mp h₁ with ⟨ha₁, hb₁, hne₁⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨ha₂, hb₂, _⟩
      obtain ⟨h1, h2⟩ := hdiff xy₁.1 ha₁ xy₁.2 hb₁ xy₂.1 ha₂ xy₂.2 hb₂ hne₁ heq
      exact Prod.ext h1 h2
  let R : Finset (ZMod (p ^ 2 - 1)) := Finset.univ \ D
  have hR_card : R.card = p - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hD_card]
    have hsq : p ^ 2 = p * p := sq p
    have hple : p ≤ p * p := by nlinarith
    omega
  let f₁ : ZMod (p ^ 2 - 1) → ℕ := fun r => (S_z.filter (fun x => r - x ∈ R)).card
  let T₁ : Finset (ZMod (p ^ 2 - 1)) := Finset.univ.filter (fun r => p ≤ 2 * f₁ r)
  have hsum_f₁ : ∑ r : ZMod (p ^ 2 - 1), f₁ r = p * (p - 1) := by
    have h1 : ∑ r : ZMod (p ^ 2 - 1), f₁ r =
        ∑ r : ZMod (p ^ 2 - 1), ∑ x ∈ S_z, if r - x ∈ R then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.card_filter _ _
    rw [h1, Finset.sum_comm]
    have hinner : ∀ x ∈ S_z,
        (∑ r : ZMod (p ^ 2 - 1), if r - x ∈ R then 1 else 0) = R.card := by
      intro x _
      rw [← Finset.card_filter]
      have heq : Finset.univ.filter (fun r : ZMod (p ^ 2 - 1) => r - x ∈ R) = R.image (· + x) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr
          exact ⟨r - x, hr, sub_add_cancel r x⟩
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
      rw [heq, Finset.card_image_of_injective _ (add_left_injective x)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcard, hR_card]
  have hT₁_card : T₁.card ≤ 2 * p := by
    have hle : p * T₁.card ≤ p * (2 * p) := calc
      p * T₁.card = ∑ _r ∈ T₁, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ T₁, 2 * f₁ r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : ZMod (p ^ 2 - 1), 2 * f₁ r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * ∑ r : ZMod (p ^ 2 - 1), f₁ r := (Finset.mul_sum _ _ _).symm
      _ = 2 * (p * (p - 1)) := by rw [hsum_f₁]
      _ ≤ p * (2 * p) := by
        have hsub : p - 1 ≤ p := Nat.sub_le p 1
        nlinarith
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  let f₂ : ZMod (p ^ 2 - 1) → ℕ :=
    fun r => ((S_z ×ˢ S_z).filter (fun xz => 2 * xz.1 - xz.2 = r)).card
  let T₂ : Finset (ZMod (p ^ 2 - 1)) := Finset.univ.filter (fun r => p ≤ 4 * f₂ r)
  have hsum_f₂ : ∑ r : ZMod (p ^ 2 - 1), f₂ r = p * p := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun xz : ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) => 2 * xz.1 - xz.2)
      (s := S_z ×ˢ S_z) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [← hfib, Finset.card_product, hcard]
  have hT₂_card : T₂.card ≤ 4 * p := by
    have hle : p * T₂.card ≤ p * (4 * p) := calc
      p * T₂.card = ∑ _r ∈ T₂, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ T₂, 4 * f₂ r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : ZMod (p ^ 2 - 1), 4 * f₂ r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 4 * ∑ r : ZMod (p ^ 2 - 1), f₂ r := (Finset.mul_sum _ _ _).symm
      _ = 4 * (p * p) := by rw [hsum_f₂]
      _ = p * (4 * p) := by ring
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  let T_z : Finset (ZMod (p ^ 2 - 1)) := S_z ∪ T₁ ∪ T₂
  refine ⟨T_z, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · calc
      T_z.card ≤ (S_z ∪ T₁).card + T₂.card := Finset.card_union_le _ _
      _ ≤ S_z.card + T₁.card + T₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ p + 2 * p + 4 * p := by omega
      _ = 7 * p := by ring
  · intro r hr
    have hrS : r ∉ S_z := fun h => hr (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hrT₁ : r ∉ T₁ := fun h => hr (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hrT₂ : r ∉ T₂ := fun h => hr (Finset.mem_union_right _ h)
    have hf₁_lt : 2 * f₁ r < p := by
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrT₁
      exact hrT₁
    have hf₂_lt : 4 * f₂ r < p := by
      simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrT₂
      exact hrT₂
    let Tri : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      (S_z ×ˢ S_z ×ˢ S_z).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.1 + t.2.1 - t.2.2 = r
    let B : Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      (S_z ×ˢ S_z).filter fun xz => 2 * xz.1 - xz.2 = r
    let A_D : Finset (ZMod (p ^ 2 - 1)) := S_z.filter fun x => r - x ∈ D
    have hAD_add : A_D.card + f₁ r = p := by
      have hR_iff : ∀ x, r - x ∈ R ↔ r - x ∉ D := fun x => by
        simp [R, Finset.mem_sdiff]
      have hf₁_eq : f₁ r = (S_z.filter fun x => ¬ (r - x ∈ D)).card := by
        simp only [f₁, hR_iff]
      rw [hf₁_eq, Finset.card_filter_add_card_filter_not, hcard]
    have hAD_sub : A_D ⊆ Tri.image Prod.fst ∪ B.image Prod.fst := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hrxD⟩
      rcases Finset.mem_image.mp hrxD with ⟨⟨y, z⟩, hyz, hyz_eq⟩
      rcases Finset.mem_offDiag.mp hyz with ⟨hyS, hzS, hyz_ne⟩
      have hxyz_eq : x + y - z = r := by linear_combination hyz_eq
      have hxz_ne : x ≠ z := by
        intro hxz
        subst hxz
        have hyr : y = r := by linear_combination hxyz_eq
        exact hrS (hyr ▸ hyS)
      by_cases hxy : x = y
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(x, z), ?_, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hxS, hzS⟩, ?_⟩
        linear_combination hxyz_eq + hxy
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨(x, y, z), ?_, rfl⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hxS, hyS, hzS⟩, hxy, hxz_ne, hyz_ne, hxyz_eq⟩
    have hAD_le : A_D.card ≤ Tri.card + f₂ r := calc
      A_D.card ≤ (Tri.image Prod.fst ∪ B.image Prod.fst).card := Finset.card_le_card hAD_sub
      _ ≤ (Tri.image Prod.fst).card + (B.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ Tri.card + B.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Tri.card + f₂ r := rfl
    have hTri_gt : p < 4 * Tri.card := by omega
    let Tri_v : ZMod (p ^ 2 - 1) →
        Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1)) :=
      fun v => Tri.filter fun t => t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v
    have hTri_v_le : ∀ v : ZMod (p ^ 2 - 1), (Tri_v v).card ≤ 4 := by
      intro v
      let C₁ := Tri.filter fun t => t.1 = v
      let C₂ := Tri.filter fun t => t.2.1 = v
      let C₃ := Tri.filter fun t => t.2.2 = v
      have hC₁ : C₁.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁T, ht₁v⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂T, ht₂v⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₁T ht₂T
        rcases ht₁T with ⟨⟨_, hy₁, hz₁⟩, _, _, hyz₁, heq₁⟩
        rcases ht₂T with ⟨⟨_, hy₂, hz₂⟩, _, _, _, heq₂⟩
        have hsub_eq : t₁.2.1 - t₁.2.2 = t₂.2.1 - t₂.2.2 := by
          linear_combination heq₁ - heq₂ - ht₁v + ht₂v
        obtain ⟨h1, h2⟩ := hdiff t₁.2.1 hy₁ t₁.2.2 hz₁ t₂.2.1 hy₂ t₂.2.2 hz₂ hyz₁ hsub_eq
        exact Prod.ext (ht₁v.trans ht₂v.symm) (Prod.ext h1 h2)
      have hC₂ : C₂.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁T, ht₁v⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂T, ht₂v⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₁T ht₂T
        rcases ht₁T with ⟨⟨hx₁, _, hz₁⟩, _, hxz₁, _, heq₁⟩
        rcases ht₂T with ⟨⟨hx₂, _, hz₂⟩, _, _, _, heq₂⟩
        have hsub_eq : t₁.1 - t₁.2.2 = t₂.1 - t₂.2.2 := by
          linear_combination heq₁ - heq₂ - ht₁v + ht₂v
        obtain ⟨h1, h2⟩ := hdiff t₁.1 hx₁ t₁.2.2 hz₁ t₂.1 hx₂ t₂.2.2 hz₂ hxz₁ hsub_eq
        exact Prod.ext h1 (Prod.ext (ht₁v.trans ht₂v.symm) h2)
      have hC₃ : C₃.card ≤ 2 := by
        by_cases hne : C₃.Nonempty
        · obtain ⟨t₀, ht₀⟩ := hne
          rcases Finset.mem_filter.mp ht₀ with ⟨ht₀T, ht₀v⟩
          simp only [Tri, Finset.mem_filter, Finset.mem_product] at ht₀T
          rcases ht₀T with ⟨⟨hx₀, hy₀, _⟩, _, _, _, heq₀⟩
          have hsub : C₃ ⊆ {(t₀.1, t₀.2.1, v), (t₀.2.1, t₀.1, v)} := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htT, htv⟩
            simp only [Tri, Finset.mem_filter, Finset.mem_product] at htT
            rcases htT with ⟨⟨hx, hy, _⟩, _, _, _, heq⟩
            have hsum_eq : t.1 + t.2.1 = t₀.1 + t₀.2.1 := by
              linear_combination heq - heq₀ + htv - ht₀v
            rcases hsid t.1 hx t.2.1 hy t₀.1 hx₀ t₀.2.1 hy₀ hsum_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              left
              exact Prod.ext h1 (Prod.ext h2 htv)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              right
              exact Prod.ext h1 (Prod.ext h2 htv)
          calc
            C₃.card ≤ ({(t₀.1, t₀.2.1, v), (t₀.2.1, t₀.1, v)} : Finset _).card :=
              Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le 2
      have hsub_v : Tri_v v ⊆ C₁ ∪ C₂ ∪ C₃ := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, h1 | h2 | h3⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htT, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htT, h3⟩)
      calc
        (Tri_v v).card ≤ (C₁ ∪ C₂ ∪ C₃).card := Finset.card_le_card hsub_v
        _ ≤ (C₁ ∪ C₂).card + C₃.card := Finset.card_union_le _ _
        _ ≤ C₁.card + C₂.card + C₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + 1 + 2 := by omega
        _ = 4 := rfl
    let ℱ : Finset (Finset (ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1))) :=
      Tri.powerset.filter TriplesDisjoint
    have h_empty : ∅ ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, fun t₁ ht₁ => absurd ht₁ (Finset.notMem_empty _)⟩
    obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, h_empty⟩
    simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hℳ_mem
    rcases hℳ_mem with ⟨hℳ_sub, hℳ_disj⟩
    have hTri_cover : Tri ⊆ ℳ.biUnion fun m => Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2 := by
      intro t ht
      by_contra hnot
      have hdisj_all : ∀ m ∈ ℳ,
          Disjoint ({t.1, t.2.1, t.2.2} : Finset _) {m.1, m.2.1, m.2.2} := by
        intro m hm
        rw [Finset.disjoint_left]
        intro v hvt hvm
        apply hnot
        refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
        have ht_in : t ∈ Tri_v v := by
          refine Finset.mem_filter.mpr ⟨ht, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
          rcases hvt with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
        rcases hvm with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht_in)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ht_in)
        · exact Finset.mem_union_right _ ht_in
      have ht_not_mem : t ∉ ℳ := by
        intro htℳ
        have hd := hdisj_all t htℳ
        exact (Finset.disjoint_left.mp hd) (by simp : t.1 ∈ _) (by simp)
      have hins_mem : insert t ℳ ∈ ℱ := by
        simp only [ℱ, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset_iff.mpr ⟨ht, hℳ_sub⟩, ?_⟩
        intro t₁ ht₁ t₂ ht₂ hne
        rcases Finset.mem_insert.mp ht₁ with rfl | ht₁'
        · rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
          · exact absurd rfl hne
          · exact hdisj_all t₂ ht₂'
        · rcases Finset.mem_insert.mp ht₂ with rfl | ht₂'
          · exact (hdisj_all t₁ ht₁').symm
          · exact hℳ_disj t₁ ht₁' t₂ ht₂' hne
      have hle : (insert t ℳ).card ≤ ℳ.card := hℳ_max (insert t ℳ) hins_mem
      have hlt : ℳ.card < (insert t ℳ).card := Finset.card_lt_card (Finset.ssubset_insert ht_not_mem)
      omega
    have hTri_le : Tri.card ≤ 12 * ℳ.card := calc
      Tri.card ≤ (ℳ.biUnion fun m => Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card :=
        Finset.card_le_card hTri_cover
      _ ≤ ∑ m ∈ ℳ, (Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ ℳ, 12 := Finset.sum_le_sum fun m _ => calc
          (Tri_v m.1 ∪ Tri_v m.2.1 ∪ Tri_v m.2.2).card
            ≤ (Tri_v m.1 ∪ Tri_v m.2.1).card + (Tri_v m.2.2).card := Finset.card_union_le _ _
          _ ≤ (Tri_v m.1).card + (Tri_v m.2.1).card + (Tri_v m.2.2).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 4 + 4 + 4 := by
              have h1 := hTri_v_le m.1
              have h2 := hTri_v_le m.2.1
              have h3 := hTri_v_le m.2.2
              omega
          _ = 12 := rfl
      _ = 12 * ℳ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨ℳ, by omega, hℳ_disj, ?_⟩
    intro t ht
    have htT := hℳ_sub ht
    simp only [Tri, Finset.mem_filter, Finset.mem_product] at htT
    rcases htT with ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Lift the vertex-disjoint modular triples from `ZMod (p² - 1)` back to `S₁ ⊆ [1, p² - 1]`. -/
lemma exists_disjoint_triples_nat (p : ℕ) [Fact p.Prime] :
    ∃ (S₁ : Finset ℕ) (T_z : Finset (ZMod (p ^ 2 - 1))),
      S₁ ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ S₁.card = p ∧
      (∀ s ∈ S₁, (s : ZMod (p ^ 2 - 1)) ∈ T_z) ∧ T_z.card ≤ 7 * p ∧
      (∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
        ((a : ZMod (p ^ 2 - 1)) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      ∀ r : ZMod (p ^ 2 - 1), r ∉ T_z →
        ∃ ℳ : Finset (ℕ × ℕ × ℕ),
          p < 48 * ℳ.card ∧
          TriplesDisjoint ℳ ∧
          ∀ t ∈ ℳ, t.1 ∈ S₁ ∧ t.2.1 ∈ S₁ ∧ t.2.2 ∈ S₁ ∧
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
            ((t.1 : ZMod (p ^ 2 - 1)) + t.2.1 - t.2.2 = r) := by
  classical
  obtain ⟨S₁, hS₁sub, hS₁card, hS₁inj, hS₁sid⟩ := exists_modSidon_Icc_card_prime p
  let S_z : Finset (ZMod (p ^ 2 - 1)) := S₁.image (Nat.cast : ℕ → ZMod (p ^ 2 - 1))
  have hSz_card : S_z.card = p := by
    rw [Finset.card_image_of_injOn hS₁inj, hS₁card]
  have hSz_sid : ∀ a ∈ S_z, ∀ b ∈ S_z, ∀ c ∈ S_z, ∀ d ∈ S_z,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd heq
    rcases Finset.mem_image.mp ha with ⟨sa, hsa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨sb, hsb, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨sc, hsc, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨sd, hsd, rfl⟩
    rcases hS₁sid sa hsa sb hsb sc hsc sd hsd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨T_z, hSzT, hTz_card, hTz_triples⟩ :=
    exists_disjoint_triples_of_modSidon p hp2 S_z hSz_card hSz_sid
  let inv : ZMod (p ^ 2 - 1) → ℕ :=
    fun z => if h : z ∈ S_z then (Finset.mem_image.mp h).choose else 0
  have hinv_mem : ∀ z ∈ S_z, inv z ∈ S₁ := by
    intro z hz
    simp only [inv, hz, ↓reduceDIte]
    exact (Finset.mem_image.mp hz).choose_spec.1
  have hinv_cast : ∀ z ∈ S_z, (inv z : ZMod (p ^ 2 - 1)) = z := by
    intro z hz
    simp only [inv, hz, ↓reduceDIte]
    exact (Finset.mem_image.mp hz).choose_spec.2
  refine ⟨S₁, T_z, hS₁sub, hS₁card, ?_, hTz_card, hS₁sid, ?_⟩
  · intro s hs
    exact hSzT (Finset.mem_image_of_mem _ hs)
  · intro r hr
    obtain ⟨ℳ_z, hℳz_card, hℳz_disj, hℳz_prop⟩ := hTz_triples r hr
    let lift : ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) × ZMod (p ^ 2 - 1) → ℕ × ℕ × ℕ :=
      fun t => (inv t.1, inv t.2.1, inv t.2.2)
    let ℳ : Finset (ℕ × ℕ × ℕ) := ℳ_z.image lift
    have hℳ_card : ℳ.card = ℳ_z.card := by
      refine Finset.card_image_of_injOn ?_
      intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨h1₁, h2₁, h3₁, _⟩ := hℳz_prop t₁ ht₁
      obtain ⟨h1₂, h2₂, h3₂, _⟩ := hℳz_prop t₂ ht₂
      have hc1 : t₁.1 = t₂.1 := by
        rw [← hinv_cast t₁.1 h1₁, ← hinv_cast t₂.1 h1₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.1 : ZMod (p ^ 2 - 1))) heq
      have hc2 : t₁.2.1 = t₂.2.1 := by
        rw [← hinv_cast t₁.2.1 h2₁, ← hinv_cast t₂.2.1 h2₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.2.1 : ZMod (p ^ 2 - 1))) heq
      have hc3 : t₁.2.2 = t₂.2.2 := by
        rw [← hinv_cast t₁.2.2 h3₁, ← hinv_cast t₂.2.2 h3₂]
        exact congrArg (fun u : ℕ × ℕ × ℕ => (u.2.2 : ZMod (p ^ 2 - 1))) heq
      exact Prod.ext hc1 (Prod.ext hc2 hc3)
    refine ⟨ℳ, by omega, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_image.mp hu₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨t₂, ht₂, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hne (congrArg lift h)
      have hdz := hℳz_disj t₁ ht₁ t₂ ht₂ ht_ne
      obtain ⟨h1₁, h2₁, h3₁, _⟩ := hℳz_prop t₁ ht₁
      obtain ⟨h1₂, h2₂, h3₂, _⟩ := hℳz_prop t₂ ht₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx₁z : (x : ZMod (p ^ 2 - 1)) ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset _) := by
        simp only [lift, Finset.mem_insert, Finset.mem_singleton] at hx₁ ⊢
        rcases hx₁ with rfl | rfl | rfl
        · exact Or.inl (hinv_cast _ h1₁)
        · exact Or.inr (Or.inl (hinv_cast _ h2₁))
        · exact Or.inr (Or.inr (hinv_cast _ h3₁))
      have hx₂z : (x : ZMod (p ^ 2 - 1)) ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset _) := by
        simp only [lift, Finset.mem_insert, Finset.mem_singleton] at hx₂ ⊢
        rcases hx₂ with rfl | rfl | rfl
        · exact Or.inl (hinv_cast _ h1₂)
        · exact Or.inr (Or.inl (hinv_cast _ h2₂))
        · exact Or.inr (Or.inr (hinv_cast _ h3₂))
      exact Finset.disjoint_left.mp hdz hx₁z hx₂z
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨tz, htz, rfl⟩
      obtain ⟨h1, h2, h3, hne12, hne13, hne23, heq⟩ := hℳz_prop tz htz
      refine ⟨hinv_mem _ h1, hinv_mem _ h2, hinv_mem _ h3, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hne12 (by rw [← hinv_cast _ h1, ← hinv_cast _ h2]; exact congrArg Nat.cast h)
      · intro h
        exact hne13 (by rw [← hinv_cast _ h1, ← hinv_cast _ h3]; exact congrArg Nat.cast h)
      · intro h
        exact hne23 (by rw [← hinv_cast _ h2, ← hinv_cast _ h3]; exact congrArg Nat.cast h)
      · simp only [lift, hinv_cast _ h1, hinv_cast _ h2, hinv_cast _ h3, heq]

-- ### Section 3: Triple-sum counting and finite probabilistic averaging

/-- For `L ≥ 12` and `-1 ≤ q ≤ L + 1`, at least `L² / 25` triples `(u, v, w) ∈ (Fin L)³` satisfy
`(u : ℤ) + v - w = q` (proved via three explicit `⌊L/4⌋ × ⌊L/4⌋` rectangles). -/
lemma card_triple_sub_eq_ge {L : ℕ} (hL : 12 ≤ L) {q : ℤ} (hq1 : -1 ≤ q) (hq2 : q ≤ (L : ℤ) + 1) :
    L ^ 2 ≤ 25 * ((Finset.univ : Finset (Fin L × Fin L × Fin L)).filter fun t =>
      (t.1.val : ℤ) + (t.2.1.val : ℤ) - (t.2.2.val : ℤ) = q).card := by
  let h : ℕ := L / 4
  have hh3 : 3 ≤ h := by omega
  have h4h_le : 4 * h ≤ L := by omega
  have hL_le : L ≤ 4 * h + 3 := by omega
  have hL_le5h : L ≤ 5 * h := by omega
  have hsq : L ^ 2 ≤ 25 * h ^ 2 := by nlinarith
  let T : Finset (Fin L × Fin L × Fin L) :=
    (Finset.univ : Finset (Fin L × Fin L × Fin L)).filter fun t =>
      (t.1.val : ℤ) + (t.2.1.val : ℤ) - (t.2.2.val : ℤ) = q
  have hrect : ∀ a b : ℕ,
      a + h ≤ L → b + h ≤ L →
      (∀ i j : ℕ, i < h → j < h →
        0 ≤ ((i + a : ℕ) : ℤ) + ((j + b : ℕ) : ℤ) - q ∧
        ((i + a : ℕ) : ℤ) + ((j + b : ℕ) : ℤ) - q < (L : ℤ)) →
      h ^ 2 ≤ T.card := by
    intro a b ha hb hbounds
    let f : Fin h × Fin h → Fin L × Fin L × Fin L := fun p =>
      (⟨p.1.val + a, by omega⟩,
       ⟨p.2.val + b, by omega⟩,
       ⟨(((p.1.val + a : ℕ) : ℤ) + ((p.2.val + b : ℕ) : ℤ) - q).toNat, by
          have hb' := hbounds p.1.val p.2.val p.1.isLt p.2.isLt
          omega⟩)
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have h1 : p₁.1.val + a = p₂.1.val + a := congrArg (fun t => t.1.val) heq
      have h2 : p₁.2.val + b = p₂.2.val + b := congrArg (fun t => t.2.1.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hf_sub : (Finset.univ : Finset (Fin h × Fin h)).image f ⊆ T := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hb' := hbounds p.1.val p.2.val p.1.isLt p.2.isLt
      omega
    calc h ^ 2
        = ((Finset.univ : Finset (Fin h × Fin h)).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, sq]
      _ ≤ T.card := Finset.card_le_card hf_sub
  have hh2_le : h ^ 2 ≤ T.card := by
    by_cases hq_c1 : q ≤ 2 * (h : ℤ)
    · exact hrect h h (by omega) (by omega) (fun i j hi hj => by omega)
    · by_cases hq_c2 : q ≤ 4 * (h : ℤ)
      · exact hrect (2 * h) (2 * h) (by omega) (by omega) (fun i j hi hj => by omega)
      · exact hrect (L - h - 1) (L - h) (by omega) (by omega) (fun i j hi hj => by omega)
  exact le_trans hsq (Nat.mul_le_mul_left 25 hh2_le)

/-- Evaluate an assignment `k : S → Fin L` at a natural number `x` (returning `0` outside `S`). -/
def evalK {S : Finset ℕ} {L : ℕ} (k : S → Fin L) (x : ℕ) : ℕ :=
  if h : x ∈ S then (k ⟨x, h⟩).val else 0

/-- Induction on a vertex-disjoint family `ℳ` of triples in `S`: the number of assignments
`k : S → Fin L` avoiding `evalK k x + evalK k y - evalK k z = q t` for every `t ∈ ℳ` is at most
`L ^ |S| * (1 - 1 / (25 * L)) ^ |ℳ|`. -/
lemma card_bad_assignments_le {L : ℕ} (hL : 12 ≤ L)
    (S : Finset ℕ) (ℳ : Finset (ℕ × ℕ × ℕ)) (q : ℕ × ℕ × ℕ → ℤ)
    (hdisj : TriplesDisjoint ℳ)
    (hmem : ∀ t ∈ ℳ, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hq : ∀ t ∈ ℳ, -1 ≤ q t ∧ q t ≤ (L : ℤ) + 1) :
    (((Finset.univ : Finset (S → Fin L)).filter fun k =>
      ∀ t ∈ ℳ, (evalK k t.1 : ℤ) + (evalK k t.2.1 : ℤ) - (evalK k t.2.2 : ℤ) ≠ q t).card : ℝ) ≤
      (L : ℝ) ^ S.card * (1 - 1 / (25 * (L : ℝ))) ^ ℳ.card := by
  classical
  induction ℳ using Finset.induction_on generalizing S with
  | empty =>
    simp
  | @insert t ℳ' ht ih =>
    have htm := hmem t (Finset.mem_insert_self t ℳ')
    rcases htm with ⟨ht1, ht2, ht3, hne12, hne13, hne23⟩
    let T : Finset ℕ := {t.1, t.2.1, t.2.2}
    let S' : Finset ℕ := S \ T
    have hT_sub : T ⊆ S := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht1
      · exact ht2
      · exact ht3
    have hT_card : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne23]
      · simp [hne12, hne13]
    have hS'_card : S'.card + 3 = S.card := by
      have hcard_le : T.card ≤ S.card := Finset.card_le_card hT_sub
      have hsdiff : S'.card = S.card - T.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub]
      omega
    have hdisj' : TriplesDisjoint ℳ' := by
      intro t₁ ht₁ t₂ ht₂ hne
      exact hdisj t₁ (Finset.mem_insert_of_mem ht₁) t₂ (Finset.mem_insert_of_mem ht₂) hne
    have hmem' : ∀ t' ∈ ℳ', t'.1 ∈ S' ∧ t'.2.1 ∈ S' ∧ t'.2.2 ∈ S' ∧
        t'.1 ≠ t'.2.1 ∧ t'.1 ≠ t'.2.2 ∧ t'.2.1 ≠ t'.2.2 := by
      intro t' ht'
      have ht'm := hmem t' (Finset.mem_insert_of_mem ht')
      have hne_t : t ≠ t' := fun h => ht (h ▸ ht')
      have hd := hdisj t (Finset.mem_insert_self t ℳ') t' (Finset.mem_insert_of_mem ht') hne_t
      have hnotT : ∀ x, x ∈ ({t'.1, t'.2.1, t'.2.2} : Finset ℕ) → x ∉ T := fun x hx =>
        Finset.disjoint_right.mp hd hx
      refine ⟨Finset.mem_sdiff.mpr ⟨ht'm.1, hnotT _ (by simp)⟩,
        Finset.mem_sdiff.mpr ⟨ht'm.2.1, hnotT _ (by simp)⟩,
        Finset.mem_sdiff.mpr ⟨ht'm.2.2.1, hnotT _ (by simp)⟩,
        ht'm.2.2.2.1, ht'm.2.2.2.2.1, ht'm.2.2.2.2.2⟩
    have hq' : ∀ t' ∈ ℳ', -1 ≤ q t' ∧ q t' ≤ (L : ℤ) + 1 :=
      fun t' ht' => hq t' (Finset.mem_insert_of_mem ht')
    let e : (S → Fin L) ≃ (Fin L × Fin L × Fin L) × (S' → Fin L) :=
      { toFun := fun k =>
          ((k ⟨t.1, ht1⟩, k ⟨t.2.1, ht2⟩, k ⟨t.2.2, ht3⟩),
            fun x => k ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
        invFun := fun p x =>
          if h1 : x.1 = t.1 then p.1.1
          else if h2 : x.1 = t.2.1 then p.1.2.1
          else if h3 : x.1 = t.2.2 then p.1.2.2
          else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
            simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h1, h2, h3⟩⟩⟩
        left_inv := fun k => by
          funext x
          dsimp only
          split_ifs with h1 h2 h3
          · exact congrArg k (Subtype.ext h1.symm)
          · exact congrArg k (Subtype.ext h2.symm)
          · exact congrArg k (Subtype.ext h3.symm)
          · rfl
        right_inv := fun p => by
          rcases p with ⟨⟨u, v, w⟩, k'⟩
          apply Prod.ext
          · apply Prod.ext
            · simp
            · apply Prod.ext
              · simp [hne12.symm]
              · simp [hne13.symm, hne23.symm]
          · funext x
            have hx_notT : x.1 ∉ T := (Finset.mem_sdiff.mp x.2).2
            have h1 : x.1 ≠ t.1 := fun h => hx_notT (by simp [T, h])
            have h2 : x.1 ≠ t.2.1 := fun h => hx_notT (by simp [T, h])
            have h3 : x.1 ≠ t.2.2 := fun h => hx_notT (by simp [T, h])
            simp [h1, h2, h3] }
    let Bad : Finset (S → Fin L) :=
      Finset.univ.filter fun k =>
        ∀ t' ∈ insert t ℳ', (evalK k t'.1 : ℤ) + (evalK k t'.2.1 : ℤ) - (evalK k t'.2.2 : ℤ) ≠ q t'
    let BadT : Finset (Fin L × Fin L × Fin L) :=
      Finset.univ.filter fun u =>
        (u.1.val : ℤ) + (u.2.1.val : ℤ) - (u.2.2.val : ℤ) ≠ q t
    let Bad' : Finset (S' → Fin L) :=
      Finset.univ.filter fun k' =>
        ∀ t' ∈ ℳ', (evalK k' t'.1 : ℤ) + (evalK k' t'.2.1 : ℤ) - (evalK k' t'.2.2 : ℤ) ≠ q t'
    have he_mem : ∀ k : S → Fin L, k ∈ Bad ↔ e k ∈ BadT ×ˢ Bad' := by
      intro k
      simp only [Bad, BadT, Bad', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨htk, hℳk⟩
        refine ⟨?_, ?_⟩
        · simpa [e, evalK, ht1, ht2, ht3] using htk
        · intro t' ht'
          have ht'm := hmem' t' ht'
          have h1S : t'.1 ∈ S := (Finset.mem_sdiff.mp ht'm.1).1
          have h2S : t'.2.1 ∈ S := (Finset.mem_sdiff.mp ht'm.2.1).1
          have h3S : t'.2.2 ∈ S := (Finset.mem_sdiff.mp ht'm.2.2.1).1
          simpa [e, evalK, ht'm.1, ht'm.2.1, ht'm.2.2.1, h1S, h2S, h3S] using hℳk t' ht'
      · rintro ⟨htk, hℳk⟩
        refine ⟨?_, ?_⟩
        · simpa [e, evalK, ht1, ht2, ht3] using htk
        · intro t' ht'
          have ht'm := hmem' t' ht'
          have h1S : t'.1 ∈ S := (Finset.mem_sdiff.mp ht'm.1).1
          have h2S : t'.2.1 ∈ S := (Finset.mem_sdiff.mp ht'm.2.1).1
          have h3S : t'.2.2 ∈ S := (Finset.mem_sdiff.mp ht'm.2.2.1).1
          simpa [e, evalK, ht'm.1, ht'm.2.1, ht'm.2.2.1, h1S, h2S, h3S] using hℳk t' ht'
    have himg : Bad.image e = BadT ×ˢ Bad' := by
      ext p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (he_mem k).mp hk
      · intro hp
        refine ⟨e.symm p, (he_mem (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
        rwa [e.apply_symm_apply]
    have hBad_card : Bad.card = BadT.card * Bad'.card := by
      rw [← Finset.card_image_of_injective Bad e.injective, himg, Finset.card_product]
    let GoodT : Finset (Fin L × Fin L × Fin L) :=
      Finset.univ.filter fun u =>
        (u.1.val : ℤ) + (u.2.1.val : ℤ) - (u.2.2.val : ℤ) = q t
    have hGoodBad : GoodT.card + BadT.card = L ^ 3 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin L × Fin L × Fin L)))
        (p := fun u => (u.1.val : ℤ) + (u.2.1.val : ℤ) - (u.2.2.val : ℤ) = q t)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hsum
      have hpow : L * (L * L) = L ^ 3 := by ring
      simpa [GoodT, BadT, hpow] using hsum
    have hqt := hq t (Finset.mem_insert_self t ℳ')
    have hGood_ge : L ^ 2 ≤ 25 * GoodT.card := card_triple_sub_eq_ge hL hqt.1 hqt.2
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hBadT_le : (BadT.card : ℝ) ≤ (L : ℝ) ^ 3 * (1 - 1 / (25 * (L : ℝ))) := by
      have hGood_geR : (L : ℝ) ^ 2 ≤ 25 * (GoodT.card : ℝ) := by exact_mod_cast hGood_ge
      have hGoodBadR : (GoodT.card : ℝ) + (BadT.card : ℝ) = (L : ℝ) ^ 3 := by
        exact_mod_cast hGoodBad
      have hrhs : (L : ℝ) ^ 3 * (1 - 1 / (25 * (L : ℝ))) = (L : ℝ) ^ 3 - (L : ℝ) ^ 2 / 25 := by
        field_simp
      rw [hrhs]
      linarith
    have hih := ih S' hdisj' hmem' hq'
    have hfac_nonneg : 0 ≤ 1 - 1 / (25 * (L : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 25 * (L : ℝ) := by
        have : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have h2 : 1 / (25 * (L : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact h1
      linarith
    calc (Bad.card : ℝ)
        = (BadT.card : ℝ) * (Bad'.card : ℝ) := by exact_mod_cast hBad_card
      _ ≤ ((L : ℝ) ^ 3 * (1 - 1 / (25 * (L : ℝ)))) *
            ((L : ℝ) ^ S'.card * (1 - 1 / (25 * (L : ℝ))) ^ ℳ'.card) :=
          mul_le_mul hBadT_le hih (Nat.cast_nonneg _) (by positivity)
      _ = (L : ℝ) ^ (S'.card + 3) * (1 - 1 / (25 * (L : ℝ))) ^ (ℳ'.card + 1) := by
          rw [pow_add, pow_succ]
          ring
      _ = (L : ℝ) ^ S.card * (1 - 1 / (25 * (L : ℝ))) ^ (insert t ℳ').card := by
          rw [hS'_card, Finset.card_insert_of_notMem ht]

/-- Averaging over `k : S₁ → Fin L`: if every `n ∈ [1, N]` outside the bad residue classes `T_z`
has at least `m` vertex-disjoint modular triples in `S₁`, and `N * (1 - 1 / (25 * L))^m < 1`,
then some `k : ℕ → ℕ` (with `k s < L` on `S₁`) covers every such `n` as `n + c = a + b` with
`a, b, c` in the lifted set `A₀(k)`. -/
lemma exists_good_lift_covering {M L N m : ℕ} (hM : 1 ≤ M) (hL : 12 ≤ L)
    (hML : M * L ≤ N) (hNlt : N < M * (L + 1))
    (S₁ : Finset ℕ) (hS₁ : S₁ ⊆ Finset.Icc 1 M)
    (T_z : Finset (ZMod M))
    (htriples : ∀ r : ZMod M, r ∉ T_z →
      ∃ ℳ : Finset (ℕ × ℕ × ℕ),
        m ≤ ℳ.card ∧
        TriplesDisjoint ℳ ∧
        ∀ t ∈ ℳ, t.1 ∈ S₁ ∧ t.2.1 ∈ S₁ ∧ t.2.2 ∈ S₁ ∧
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          ((t.1 : ZMod M) + t.2.1 - t.2.2 = r))
    (hprob : (N : ℝ) * (1 - 1 / (25 * (L : ℝ))) ^ m < 1) :
    ∃ k : ℕ → ℕ, (∀ s ∈ S₁, k s < L) ∧
      ∀ n ∈ Finset.Icc 1 N, (n : ZMod M) ∉ T_z →
        ∃ a ∈ S₁.image (fun s => s + M * k s),
        ∃ b ∈ S₁.image (fun s => s + M * k s),
        ∃ c ∈ S₁.image (fun s => s + M * k s),
          n + c = a + b := by
  classical
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
  have _ : M * L ≤ N := hML
  let GoodN : Finset ℕ := (Finset.Icc 1 N).filter fun n => (n : ZMod M) ∉ T_z
  have hGoodN_card : GoodN.card ≤ N := by
    calc GoodN.card
        ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by rw [Nat.card_Icc]; omega
  let covers : (S₁ → Fin L) → ℕ → Prop := fun k n =>
    ∃ a ∈ S₁.image (fun s => s + M * evalK k s),
    ∃ b ∈ S₁.image (fun s => s + M * evalK k s),
    ∃ c ∈ S₁.image (fun s => s + M * evalK k s),
      n + c = a + b
  let BadFor : ℕ → Finset (S₁ → Fin L) := fun n =>
    Finset.univ.filter fun k => ¬ covers k n
  have hfac_nonneg : 0 ≤ 1 - 1 / (25 * (L : ℝ)) := by
    have hL12 : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : 1 / (25 * (L : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hfac_le_one : 1 - 1 / (25 * (L : ℝ)) ≤ 1 := by
    have hpos : (0 : ℝ) ≤ 1 / (25 * (L : ℝ)) := by positivity
    linarith
  have hBadFor_le : ∀ n ∈ GoodN,
      ((BadFor n).card : ℝ) ≤ (L : ℝ) ^ S₁.card * (1 - 1 / (25 * (L : ℝ))) ^ m := by
    intro n hn
    simp only [GoodN, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnT⟩
    obtain ⟨ℳ, hℳ_card, hℳ_disj, hℳ_prop⟩ := htriples (n : ZMod M) hnT
    let q : ℕ × ℕ × ℕ → ℤ := fun t =>
      ((n : ℤ) + (t.2.2 : ℤ) - (t.1 : ℤ) - (t.2.1 : ℤ)) / (M : ℤ)
    have hq_mul : ∀ t ∈ ℳ,
        (M : ℤ) * q t = (n : ℤ) + (t.2.2 : ℤ) - (t.1 : ℤ) - (t.2.1 : ℤ) := by
      intro t ht
      have hmod := (hℳ_prop t ht).2.2.2.2.2.2
      have hcast0 : (((n : ℤ) + (t.2.2 : ℤ) - (t.1 : ℤ) - (t.2.1 : ℤ) : ℤ) : ZMod M) = 0 := by
        push_cast
        linear_combination -hmod
      have hdvd : (M : ℤ) ∣ ((n : ℤ) + (t.2.2 : ℤ) - (t.1 : ℤ) - (t.2.1 : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hcast0
      exact Int.mul_ediv_cancel' hdvd
    have hq_bounds : ∀ t ∈ ℳ, -1 ≤ q t ∧ q t ≤ (L : ℤ) + 1 := by
      intro t ht
      have ht_prop := hℳ_prop t ht
      have h1 := Finset.mem_Icc.mp (hS₁ ht_prop.1)
      have h2 := Finset.mem_Icc.mp (hS₁ ht_prop.2.1)
      have h3 := Finset.mem_Icc.mp (hS₁ ht_prop.2.2.1)
      have hmul := hq_mul t ht
      constructor
      · nlinarith
      · nlinarith
    have hBad_sub : BadFor n ⊆ Finset.univ.filter fun k : S₁ → Fin L =>
        ∀ t ∈ ℳ, (evalK k t.1 : ℤ) + (evalK k t.2.1 : ℤ) - (evalK k t.2.2 : ℤ) ≠ q t := by
      intro k hk
      simp only [BadFor, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      intro t ht heq
      apply hk
      have ht_prop := hℳ_prop t ht
      have hmul := hq_mul t ht
      have hlin : (n : ℤ) + ((t.2.2 : ℤ) + (M : ℤ) * (evalK k t.2.2 : ℤ)) =
          ((t.1 : ℤ) + (M : ℤ) * (evalK k t.1 : ℤ)) +
          ((t.2.1 : ℤ) + (M : ℤ) * (evalK k t.2.1 : ℤ)) := by
        linear_combination -(M : ℤ) * heq - hmul
      refine ⟨t.1 + M * evalK k t.1, Finset.mem_image_of_mem _ ht_prop.1,
        t.2.1 + M * evalK k t.2.1, Finset.mem_image_of_mem _ ht_prop.2.1,
        t.2.2 + M * evalK k t.2.2, Finset.mem_image_of_mem _ ht_prop.2.2.1, ?_⟩
      omega
    have hcard_le : ((BadFor n).card : ℝ) ≤
        (L : ℝ) ^ S₁.card * (1 - 1 / (25 * (L : ℝ))) ^ ℳ.card := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hBad_sub)) ?_
      exact card_bad_assignments_le hL S₁ ℳ q hℳ_disj
        (fun t ht => by
          have hp := hℳ_prop t ht
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩)
        hq_bounds
    have hpow_le : (1 - 1 / (25 * (L : ℝ))) ^ ℳ.card ≤ (1 - 1 / (25 * (L : ℝ))) ^ m :=
      pow_le_pow_of_le_one hfac_nonneg hfac_le_one hℳ_card
    exact le_trans hcard_le (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  let missCount : (S₁ → Fin L) → ℕ := fun k => (GoodN.filter fun n => ¬ covers k n).card
  have hdouble : ∑ k : S₁ → Fin L, missCount k = ∑ n ∈ GoodN, (BadFor n).card := by
    simp only [missCount, BadFor, Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum_ltR : ((∑ k : S₁ → Fin L, missCount k : ℕ) : ℝ) <
      ((Finset.univ : Finset (S₁ → Fin L)).card : ℝ) := by
    rw [hdouble, Nat.cast_sum]
    have hcard_univ : ((Finset.univ : Finset (S₁ → Fin L)).card : ℝ) = (L : ℝ) ^ S₁.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
    rw [hcard_univ]
    calc ∑ n ∈ GoodN, ((BadFor n).card : ℝ)
        ≤ ∑ _n ∈ GoodN, ((L : ℝ) ^ S₁.card * (1 - 1 / (25 * (L : ℝ))) ^ m) :=
          Finset.sum_le_sum hBadFor_le
      _ = (GoodN.card : ℝ) * ((L : ℝ) ^ S₁.card * (1 - 1 / (25 * (L : ℝ))) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((L : ℝ) ^ S₁.card * (1 - 1 / (25 * (L : ℝ))) ^ m) := by
          gcongr
      _ = (L : ℝ) ^ S₁.card * ((N : ℝ) * (1 - 1 / (25 * (L : ℝ))) ^ m) := by ring
      _ < (L : ℝ) ^ S₁.card * 1 := by
          have hLpos : (0 : ℝ) < (L : ℝ) ^ S₁.card := by positivity
          exact mul_lt_mul_of_pos_left hprob hLpos
      _ = (L : ℝ) ^ S₁.card := mul_one _
  have hsum_lt : ∑ k : S₁ → Fin L, missCount k < (Finset.univ : Finset (S₁ → Fin L)).card := by
    exact_mod_cast hsum_ltR
  have hex : ∃ k : S₁ → Fin L, missCount k = 0 := by
    by_contra h
    simp only [not_exists] at h
    have hge : (Finset.univ : Finset (S₁ → Fin L)).card ≤ ∑ k : S₁ → Fin L, missCount k := by
      calc (Finset.univ : Finset (S₁ → Fin L)).card
          = ∑ _k : S₁ → Fin L, 1 := by simp
        _ ≤ ∑ k : S₁ → Fin L, missCount k :=
            Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.mpr (h k)
    omega
  obtain ⟨k, hk0⟩ := hex
  refine ⟨evalK k, ?_, ?_⟩
  · intro s hs
    simp only [evalK, hs, ↓reduceDIte]
    exact (k ⟨s, hs⟩).isLt
  · intro n hnIcc hnT
    have hnGood : n ∈ GoodN := Finset.mem_filter.mpr ⟨hnIcc, hnT⟩
    by_contra hncov
    have hmem_bad : n ∈ GoodN.filter (fun n => ¬ covers k n) :=
      Finset.mem_filter.mpr ⟨hnGood, hncov⟩
    have hpos : 0 < missCount k := Finset.card_pos.mpr ⟨n, hmem_bad⟩
    omega

-- ### Section 4: Parameter choice and main theorem

/-- Quantitative Ruzsa upper bound for all sufficiently large `N`. -/
lemma minMaximalSidonSet_le_of_large :
    ∀ᶠ N : ℕ in atTop,
      (Erdos156.minMaximalSidonSet N : ℝ) ≤ 250 * ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ) := by
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hlog2_le : ∀ᶠ N : ℕ in atTop, (10800 : ℝ) ^ 3 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show (0 : ℝ) < 1 / (10800 : ℝ) ^ 3 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo] with N hN
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hN
    have hmul := mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ (10800 : ℝ) ^ 3 by positivity)
    linarith
  filter_upwards [eventually_ge_atTop 3, hlog_ge1, hlog2_le] with N hN3 hlog1 hlog2
  let t : ℝ := ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNL_ge1 : (1 : ℝ) ≤ (N : ℝ) * Real.log N := by nlinarith
  have ht_ge1 : (1 : ℝ) ≤ t := Real.one_le_rpow hNL_ge1 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have ht_cube : t ^ 3 = (N : ℝ) * Real.log N := by
    rw [← Real.rpow_natCast t 3]
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  let X : ℕ := ⌈14 * t⌉₊
  have hX_ge : 14 * t ≤ (X : ℝ) := Nat.le_ceil (14 * t)
  have hX_lt : (X : ℝ) < 14 * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hX_le : (X : ℝ) ≤ 15 * t := by linarith
  have hX_ne0 : X ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hX_ge
    linarith
  obtain ⟨p, hp_prime, hXp, hp2X⟩ := Nat.exists_prime_lt_and_le_two_mul X hX_ne0
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_gt : 14 * t < (p : ℝ) := lt_of_le_of_lt hX_ge (by exact_mod_cast hXp)
  have hp_le : (p : ℝ) ≤ 30 * t := by
    have h2X : (p : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hp2X
    linarith
  let M : ℕ := p ^ 2 - 1
  let L : ℕ := N / M
  let m : ℕ := p / 48 + 1
  have hM1 : 1 ≤ M := by
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hML : M * L ≤ N := Nat.mul_div_le N M
  have hNlt : N < M * (L + 1) := by
    have hdiv := Nat.div_add_mod N M
    have hmod := Nat.mod_lt N (by omega : 0 < M)
    dsimp only [L]
    nlinarith
  have hM_cast : (M : ℝ) = (p : ℝ) ^ 2 - 1 := by
    have hp1 : 1 ≤ p ^ 2 := by nlinarith
    dsimp only [M]
    rw [Nat.cast_sub hp1]
    push_cast
    ring
  have hM_ge_half : (p : ℝ) ^ 2 / 2 ≤ (M : ℝ) := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [hM_cast]
    nlinarith
  have h10800_le : 10800 * t ^ 2 ≤ (N : ℝ) := by
    have hcube : (10800 * t ^ 2) ^ 3 ≤ (N : ℝ) ^ 3 := by
      calc (10800 * t ^ 2) ^ 3
          = (10800 : ℝ) ^ 3 * (t ^ 3) ^ 2 := by ring
        _ = (10800 : ℝ) ^ 3 * ((N : ℝ) * Real.log N) ^ 2 := by rw [ht_cube]
        _ = ((10800 : ℝ) ^ 3 * Real.log (N : ℝ) ^ 2) * (N : ℝ) ^ 2 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hlog2 (sq_nonneg _)
        _ = (N : ℝ) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube
  have h12_le_L : 12 ≤ L := by
    have h12M_R : (12 * M : ℝ) ≤ (N : ℝ) := by
      have hp2_le : (p : ℝ) ^ 2 ≤ (30 * t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_le 2
      have hM_le : (M : ℝ) ≤ (p : ℝ) ^ 2 := by linarith [hM_cast]
      linarith
    have h12M : 12 * M ≤ N := by exact_mod_cast h12M_R
    exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr h12M
  have hp3_gt : 2744 * ((N : ℝ) * Real.log N) < (p : ℝ) ^ 3 := by
    have h14 : (14 * t) ^ 3 < (p : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num)
    have heq : (14 * t) ^ 3 = 2744 * ((N : ℝ) * Real.log N) := by
      calc (14 * t) ^ 3 = 2744 * t ^ 3 := by ring
        _ = 2744 * ((N : ℝ) * Real.log N) := by rw [ht_cube]
    linarith
  have hL_le_p : L ≤ p := by
    have hN_lt_MpR : (N : ℝ) < (M : ℝ) * (p : ℝ) := by
      have hMp : (p : ℝ) ^ 3 / 2 ≤ (M : ℝ) * (p : ℝ) := by
        nlinarith [hM_ge_half]
      nlinarith
    have hN_lt_Mp : N < M * p := by exact_mod_cast hN_lt_MpR
    nlinarith [hML]
  have hprob : (N : ℝ) * (1 - 1 / (25 * (L : ℝ))) ^ m < 1 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      have : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h12_le_L
      linarith
    have hL_upper : (L : ℝ) * (p : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
      have hMLR : (M : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hML
      nlinarith [hM_ge_half]
    have hm_gt : (p : ℝ) < 48 * (m : ℝ) := by
      have hnat : p < 48 * m := by dsimp only [m]; omega
      exact_mod_cast hnat
    have hlog_lt : Real.log (N : ℝ) < (m : ℝ) / (25 * (L : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hprod_lt : 48 * (p : ℝ) ^ 2 * (Real.log (N : ℝ) * (25 * (L : ℝ))) <
          48 * (p : ℝ) ^ 2 * (m : ℝ) := by
        have hstep1 : 48 * (p : ℝ) ^ 2 * (Real.log (N : ℝ) * (25 * (L : ℝ))) =
            1200 * ((L : ℝ) * (p : ℝ) ^ 2) * Real.log (N : ℝ) := by ring
        have hstep2 : 1200 * ((L : ℝ) * (p : ℝ) ^ 2) * Real.log (N : ℝ) ≤
            2400 * ((N : ℝ) * Real.log (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hL_upper (show 0 ≤ 1200 * Real.log (N : ℝ) by linarith)
          linarith
        have hstep3 : (p : ℝ) ^ 3 < 48 * (p : ℝ) ^ 2 * (m : ℝ) := by
          have := mul_lt_mul_of_pos_left hm_gt (show 0 < (p : ℝ) ^ 2 by positivity)
          linarith
        linarith
      exact lt_of_mul_lt_mul_left hprod_lt (by positivity)
    have hfac_nonneg : 0 ≤ 1 - 1 / (25 * (L : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 25 * (L : ℝ) := by
        have : (12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h12_le_L
        linarith
      have h2 : 1 / (25 * (L : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have h1_le_exp : 1 - 1 / (25 * (L : ℝ)) ≤ Real.exp (-(1 / (25 * (L : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (25 * (L : ℝ))))]
    have hpow_le : (1 - 1 / (25 * (L : ℝ))) ^ m ≤ Real.exp (-((m : ℝ) / (25 * (L : ℝ)))) := by
      calc (1 - 1 / (25 * (L : ℝ))) ^ m
          ≤ (Real.exp (-(1 / (25 * (L : ℝ))))) ^ m :=
            pow_le_pow_left₀ hfac_nonneg h1_le_exp m
        _ = Real.exp ((m : ℝ) * -(1 / (25 * (L : ℝ)))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-((m : ℝ) / (25 * (L : ℝ)))) := by congr 1; ring
    calc (N : ℝ) * (1 - 1 / (25 * (L : ℝ))) ^ m
        ≤ (N : ℝ) * Real.exp (-((m : ℝ) / (25 * (L : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = Real.exp (Real.log (N : ℝ)) * Real.exp (-((m : ℝ) / (25 * (L : ℝ)))) := by
          rw [Real.exp_log hN_pos]
      _ = Real.exp (Real.log (N : ℝ) - (m : ℝ) / (25 * (L : ℝ))) := by
          rw [← Real.exp_add, sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  obtain ⟨S₁, T_z, hS₁sub, _, hS₁T, hTz_card, hS₁sid, hTz_triples⟩ :=
    exists_disjoint_triples_nat p
  have htriples : ∀ r : ZMod M, r ∉ T_z →
      ∃ ℳ : Finset (ℕ × ℕ × ℕ), m ≤ ℳ.card ∧ TriplesDisjoint ℳ ∧
        ∀ t ∈ ℳ, t.1 ∈ S₁ ∧ t.2.1 ∈ S₁ ∧ t.2.2 ∈ S₁ ∧
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          ((t.1 : ZMod M) + t.2.1 - t.2.2 = r) := by
    intro r hr
    obtain ⟨ℳ, hcard, hdisj, hprop⟩ := hTz_triples r hr
    exact ⟨ℳ, by dsimp only [m]; omega, hdisj, hprop⟩
  obtain ⟨k, hk, hcov⟩ :=
    exists_good_lift_covering hM1 h12_le_L hML hNlt S₁ hS₁sub T_z htriples hprob
  let A₀ : Finset ℕ := S₁.image fun s => s + M * k s
  obtain ⟨hA₀sub, hA₀sid⟩ := isSidon_lift_modSidon hML hS₁sub hS₁sid k hk
  obtain ⟨A, hA₀A, hAsub, hAmax⟩ := exists_maximal_sidon_superset hA₀sub hA₀sid
  have hAsid : IsSidon (A : Set ℕ) := hAmax.2.1
  have hA_mod_T : ∀ n ∈ A, (n : ZMod M) ∈ T_z := by
    intro n hnA
    by_contra hnT
    obtain ⟨a, ha, b, hb, c, hc, heq⟩ := hcov n (hAsub hnA) hnT
    have hcase := hAsid n hnA a (hA₀A ha) c (hA₀A hc) b (hA₀A hb) heq
    have hnA₀ : n ∈ A₀ := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha
      · exact hb
    rcases Finset.mem_image.mp hnA₀ with ⟨s, hs, rfl⟩
    apply hnT
    have hcast : ((s + M * k s : ℕ) : ZMod M) = (s : ZMod M) := by
      simp
    rw [hcast]
    exact hS₁T s hs
  have hfilter_eq : A.filter (fun (a : ℕ) => (a : ZMod M) ∈ T_z) = A :=
    Finset.filter_true_of_mem hA_mod_T
  have hA_card : A.card ≤ 8 * p := by
    have hle := sidon_card_mod_subset_le hM1 T_z hAsub hAsid
    rw [hfilter_eq] at hle
    dsimp only [L] at hL_le_p
    omega
  have hmin_le : Erdos156.minMaximalSidonSet N ≤ 8 * p :=
    (minMaximalSidonSet_le_of_exists hAsub hAmax).trans hA_card
  calc (Erdos156.minMaximalSidonSet N : ℝ)
      ≤ ((8 * p : ℕ) : ℝ) := by exact_mod_cast hmin_le
    _ = 8 * (p : ℝ) := by push_cast; ring
    _ ≤ 8 * (30 * t) := by linarith
    _ ≤ 250 * t := by linarith

/-- Ruzsa's theorem [Ru98b] (Erdős Problem 156, `variants.ruzsa_upper_bound`):
there exists a maximal Sidon set in `{1, ..., N}` of size `≪ (N log N)^(1/3)`. -/
theorem erdos_156_ruzsa_upper_bound :
    (fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[atTop]
      fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ) := by
  refine IsBigO.of_bound 250 ?_
  filter_upwards [minMaximalSidonSet_le_of_large, eventually_ge_atTop 2] with N hN hN2
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrhs : 0 ≤ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs]
  exact hN

end Erdos156Ruzsa
