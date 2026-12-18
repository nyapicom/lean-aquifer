import FormalConjectures.ErdosProblems.«156»
import AquiferMemo.Sidon

/-!
Erdős 156 `variants.ruzsa_upper_bound`: Ruzsa's theorem [Ru98b],
`(fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[Filter.atTop] fun N ↦ ((N : ℝ) * Real.log N) ^ (1 / 3 : ℝ)`.

次: Work 節 1〜4 を順に証明する（まず節 1 `exists_maximal_sidon_superset`・`minMaximalSidonSet_le_of_exists`・`sidon_card_mod_subset_le`・`isSidon_lift_modSidon` から開始）。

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
  sorry

/-- A maximal Sidon set `A ⊆ [1, N]` gives an upper bound `minMaximalSidonSet N ≤ A.card`. -/
lemma minMaximalSidonSet_le_of_exists {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    Erdos156.minMaximalSidonSet N ≤ A.card := by
  sorry

/-- A Sidon subset `A ⊆ [1, N]` has at most `|T| + N / M` elements whose residues mod `M` lie in `T`:
within each residue class `t ∈ T`, pairs `b < a` give distinct positive multiples of `M` below `N`,
so `∑ |A_t| ≤ ∑ (1 + |A_t|.choose 2) ≤ |T| + N / M`. -/
lemma sidon_card_mod_subset_le {M N : ℕ} (hM : 1 ≤ M) (T : Finset (ZMod M))
    {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 N) (hsid : IsSidon (A : Set ℕ)) :
    (A.filter fun (a : ℕ) => (a : ZMod M) ∈ T).card ≤ T.card + N / M := by
  sorry

/-- Lifting a modular Sidon set `S₁ ⊆ [1, M]` by arbitrary multiples of `M` produces a Sidon set
in `[1, N]` (whenever `k s < L` and `M * L ≤ N`). -/
lemma isSidon_lift_modSidon {M L N : ℕ} (hML : M * L ≤ N)
    {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ Finset.Icc 1 M)
    (hmod : ∀ a ∈ S₁, ∀ b ∈ S₁, ∀ c ∈ S₁, ∀ d ∈ S₁,
      ((a : ZMod M) + b = c + d) → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (k : ℕ → ℕ) (hk : ∀ s ∈ S₁, k s < L) :
    let A₀ := S₁.image fun s => s + M * k s
    A₀ ⊆ Finset.Icc 1 N ∧ IsSidon (A₀ : Set ℕ) := by
  sorry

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
