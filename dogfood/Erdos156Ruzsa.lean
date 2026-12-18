import FormalConjectures.ErdosProblems.«156»
import AquiferMemo.Sidon

/-!
Erdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem [Ru98b],
`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)`.

次: Work 節 2〜4 を順に証明する（次は節 2 `exists_modSidon_Icc_card_prime`・`exists_disjoint_triples_of_modSidon`・`exists_disjoint_triples_nat`）。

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
  sorry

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
  sorry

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
  sorry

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
