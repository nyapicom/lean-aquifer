import FormalConjectures.ErdosProblems.«156»
import AquiferMemo.Sidon
import AquiferMemo.Counting

/-!
Erdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem [Ru98b],
`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)`.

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

-- ### Section 1: Sidon extension and modular lift

/-- Any Sidon subset `A₀ ⊆ [1, N]` extends to a maximal Sidon set `A ⊆ [1, N]`. -/
lemma exists_maximal_sidon_superset {N : ℕ} {A₀ : Finset ℕ}
    (hsub : A₀ ⊆ Finset.Icc 1 N) (hsid : IsSidon (A₀ : Set ℕ)) :
    ∃ A : Finset ℕ, A₀ ⊆ A ∧ A ⊆ Finset.Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
  obtain ⟨A, hA₀A, hAsub, hAsid, hAmax⟩ := AquiferMemo.exists_maximal_sidon_subset hsub hsid
  refine ⟨A, hA₀A, hAsub, fun x hx => Finset.mem_Icc.mp (hAsub hx), hAsid, ?_⟩
  intro x hxIcc hxA hsid'
  exact hAmax x (Finset.mem_Icc.mpr hxIcc) hxA
    (by simpa [Finset.coe_insert, Set.union_singleton] using hsid')

/-- A maximal Sidon set `A ⊆ [1, N]` gives an upper bound `minMaximalSidonSet N ≤ A.card`. -/
lemma minMaximalSidonSet_le_of_exists {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    Erdos156.minMaximalSidonSet N ≤ A.card := by
  unfold Erdos156.minMaximalSidonSet
  apply Nat.sInf_le
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨A, ⟨hsub, hmax⟩, rfl⟩

/-- Lifting a modular Sidon set `S₁ ⊆ [1, M]` by multiples `k s < L` produces a Sidon set
in `[1, N]` (whenever `M * L ≤ N`). -/
lemma isSidon_lift_modSidon {M L N : ℕ} (hML : M * L ≤ N)
    {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ Finset.Icc 1 M)
    (hmod : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      ((a : ZMod M) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (k : ℕ → ℕ) (hk : ∀ s ∈ S₁, k s < L) :
    let A₀ := S₁.image fun s => s + M * k s
    A₀ ⊆ Finset.Icc 1 N ∧ IsSidon (A₀ : Set ℕ) := by
  refine ⟨?_, AquiferMemo.isSidon_image_add_mul_of_modSidon hmod k⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
  have hsIcc := Finset.mem_Icc.mp (hS₁ hs)
  have hks : k s + 1 ≤ L := hk s hs
  have hleN : s + M * k s ≤ N := calc
    s + M * k s ≤ M + M * k s := Nat.add_le_add_right hsIcc.2 _
    _ = M * (k s + 1) := by ring
    _ ≤ M * L := Nat.mul_le_mul_left M hks
    _ ≤ N := hML
  exact Finset.mem_Icc.mpr ⟨by omega, hleN⟩

-- ### Section 2: Finite probabilistic averaging

/-- Evaluate an assignment `k : S → Fin L` at a natural number `x` (returning `0` outside `S`). -/
def evalK {S : Finset ℕ} {L : ℕ} (k : S → Fin L) (x : ℕ) : ℕ :=
  if h : x ∈ S then (k ⟨x, h⟩).val else 0

/-- Induction on a vertex-disjoint family `ℳ` of triples in `S`: the number of assignments
`k : S → Fin L` avoiding `evalK k x + evalK k y - evalK k z = q t` for every `t ∈ ℳ` is at most
`L ^ |S| * (1 - 1 / (25 * L)) ^ |ℳ|`. -/
lemma card_bad_assignments_le {L : ℕ} (hL : 12 ≤ L)
    (S : Finset ℕ) (ℳ : Finset (ℕ × ℕ × ℕ)) (q : ℕ × ℕ × ℕ → ℤ)
    (hdisj : AquiferMemo.TriplesDisjoint ℳ)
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
    have hdisj' : AquiferMemo.TriplesDisjoint ℳ' := by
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
    have hGood_ge : L ^ 2 ≤ 25 * GoodT.card := AquiferMemo.card_triple_sub_eq_ge hL hqt.1 hqt.2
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
        AquiferMemo.TriplesDisjoint ℳ ∧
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
    AquiferMemo.exists_disjoint_triples_nat p
  have htriples : ∀ r : ZMod M, r ∉ T_z →
      ∃ ℳ : Finset (ℕ × ℕ × ℕ), m ≤ ℳ.card ∧ AquiferMemo.TriplesDisjoint ℳ ∧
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
    have hle := AquiferMemo.sidon_card_mod_subset_le hM1 T_z
      (fun a ha => (Finset.mem_Icc.mp (hAsub ha)).2) hAsid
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
