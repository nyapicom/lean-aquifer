import FormalConjectures.ErdosProblems.«156»
import AquiferMemo.Sidon

/-!
Erdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem [Ru98b],
`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)`.

次: Work 節 3〜4 を順に証明する（次は節 3 `card_triple_sub_eq_ge`・`card_bad_assignments_le`・`exists_good_lift_covering`）。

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
  sorry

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
  sorry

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
  sorry

-- ### Section 4: Parameter choice and main theorem

/-- Quantitative Ruzsa upper bound for all sufficiently large `N`. -/
lemma minMaximalSidonSet_le_of_large :
    ∀ᶠ N : ℕ in atTop,
      (Erdos156.minMaximalSidonSet N : ℝ) ≤ 250 * ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ) := by
  sorry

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
