/-
次:
1. Work 節 1〜4 を順に `lean-worker`（既定 `Model="flash"`）へ委譲して全 16 件の `sorry` を解消する（各節完了ごとにコミット）。
2. Finish で一般補題を `AquiferMemo`（`AdditiveComb` または新トピック `ZeroSumFree`）へ抽出し、`memo_sync.py` → `verify`（L1）→ ログ・開発計画更新（上流 `PALOMAR-2026-12-13-000011` 登録済みのため投稿見送り）。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«131»

/-!
# Erdős Problem 131 (`erdos_131.variants.elrss`): $F(N) < 3\sqrt{N} + 1$

We prove the Erdős–Lev–Rauzy–Sándor–Sárközy (1999) bound `F N < 3 * Real.sqrt N + 1` for
non-dividing subsets `A ⊆ {1, ..., N}` by reducing to Olson's (1975) theorem on zero-sum-free
subsets of finite abelian groups (*Sums of sets of group elements*, Acta Arith. 28, pp. 147–156,
Corollary 3.2.1):

1. **Reduction to `ZMod a`**: For nonempty non-dividing `A ⊆ {1, ..., N}`, let `a = max A ≤ N`
   and `B = A \ {a} ⊆ {1, ..., a - 1}`. The canonical map `ℕ → ZMod a` injects `B` onto a
   zero-sum-free subset `S ⊆ ZMod a` of size `|A| - 1`. It suffices to show `|S| < 3√|G|` for
   every zero-sum-free subset `S` of a finite abelian group `G`.
2. **Moser–Scherk & iterated sumset growth (Section 1)**: Dyson's `e`-transform gives
   `|A| + |B| ≤ |A + B| + |{a ∈ A | c - a ∈ B}|` for any `c ∈ A + B`. Consequently, for
   `0 ∈ A`, either `n A = ⟨A⟩` or `|n A| ≥ |A| + (n - 1) ⌊(|A| + 1) / 2⌋` (Olson Thm 2.2).
3. **Boundary-averaging lemma (Section 2)**: For `B ⊂ G` nonempty proper, `k = min(|B|, |Bᶜ|)`,
   and `w` distinct nonzero elements `S` with `|⟨S⟩| ≥ 2k`, subadditivity of
   `λ(g) = |(B + g) \ B|`, double counting `∑_{c ∈ C} λ(c) ≥ k^2` (`|C| = 2k - 1`), and
   Section 1's growth bound yield `a ∈ S` with `λ(a) ≥ min((k + 1)/2, (w + 2)/4)` (Olson Lem 3.1).
4. **Greedy subset-sum growth (Section 3)**: Choosing `a_1, ..., a_s ∈ S` greedily to maximize
   `|Σ(a_1, ..., a_t)|` gives `|Σ(a_1, ..., a_t)| ≥ y_t ≥ 4 + [(s-2)(s+3) - (s-t)(s-t+5)]/8 - Δ(s)`
   with `Δ(s) < s^2 / 72` up to the first `q` where `H = ⟨a_{q+1}, ..., a_s⟩` has
   `|H| < 2 min(|Σ|, |Σᶜ|)` (Olson Thm 3.1).
5. **Quadratic lower bound & conclusion (Section 4)**: Strong induction on `|S|` combines
   Section 3, coset doubling at the last `a_v ∉ H`, and Moser–Scherk (`k = 1`, since `0` has a
   unique representation in `Σ(A) + Σ(B)` for zero-sum-free `S`) to prove `|Σ(S)| > 1 + |S|^2 / 9`
   for `|S| ≥ 1`, hence `|S| < 3√|G|` and `F(N) < 3√N + 1`.
-/

namespace Erdos131Elrss

open Finset
open scoped Pointwise

/-- `iterAdd n A` is the `n`-fold pointwise sumset `A + ... + A` in an additive commutative group,
with `iterAdd 0 A = {0}`. When `0 ∈ A`, `iterAdd 1 A = A` and `iterAdd n A` is monotone in `n`. -/
def iterAdd {G : Type*} [AddCommGroup G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | n + 1, A => iterAdd n A + A

/-- A finite subset `S` of an additive commutative monoid is *zero-sum-free* if no nonempty
subset `T ⊆ S` has sum `0`. -/
def IsZeroSumFree {G : Type*} [AddCommMonoid G] (S : Finset G) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, x ≠ 0

/-- The boundary size `λ_B(g) = |(B + g) \ B|` of a finite subset `B` of an additive group
under translation by `g`. -/
def boundaryCard {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) (g : G) : ℕ :=
  ((B.image (· + g)) \ B).card

/-- Olson's greedy growth recursion `y_t` (`y_2 = 4`,
`y_t = y_{t-1} + min((y_{t-1} + 1)/2, (s - t + 3)/4)` for `t ≥ 3`). -/
noncomputable def olsonY (s : ℕ) : ℕ → ℝ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | t + 1 =>
    let prev := olsonY s t
    prev + min ((prev + 1) / 2) (((s : ℝ) - (t + 1 : ℝ) + 3) / 4)

/- ### Section 1: Moser–Scherk and iterated sumset growth (Olson Thm 2.1 & 2.2) -/

/-- **Moser–Scherk theorem at `0`** (abelian Kemperman–Wehn): for finite subsets `A, B` of an
additive commutative group containing `0`, `|A| + |B| ≤ |A + B| + |{a ∈ A | -a ∈ B}|`.
Proved by strong induction on `|A|` via Dyson's `e`-transform. -/
lemma moser_scherk_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : (0 : G) ∈ A) (hB : (0 : G) ∈ B) :
    A.card + B.card ≤ (A + B).card + (A.filter (fun a => -a ∈ B)).card := by
  classical
  suffices h : ∀ n (A B : Finset G), A.card = n → (0 : G) ∈ A → (0 : G) ∈ B →
      A.card + B.card ≤ (A + B).card + (A.filter (fun a => -a ∈ B)).card from
    h A.card A B rfl hA hB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hcard hA hB
    by_cases hclosed : ∀ b ∈ B, ∀ a ∈ A, a + b ∈ B
    · have hfilt : A.filter (fun a => -a ∈ B) = A := by
        rw [Finset.filter_eq_self]
        intro a ha
        have himg_sub : B.image (a + ·) ⊆ B := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          exact hclosed b hb a ha
        have himg_eq : B.image (a + ·) = B :=
          Finset.eq_of_subset_of_card_le himg_sub
            (by rw [Finset.card_image_of_injective _ (add_right_injective a)])
        have h0img : (0 : G) ∈ B.image (a + ·) := himg_eq.symm ▸ hB
        rcases Finset.mem_image.mp h0img with ⟨b, hb, hab⟩
        exact (eq_neg_of_add_eq_zero_right hab).symm ▸ hb
      have hBsub : B ⊆ A + B := by
        intro b hb
        simpa using Finset.add_mem_add hA hb
      have hBcard : B.card ≤ (A + B).card := Finset.card_le_card hBsub
      rw [hfilt]
      omega
    · push Not at hclosed
      rcases hclosed with ⟨b₀, hb₀, a₀, ha₀, hab₀⟩
      let A' : Finset G := A.filter (fun a => a + b₀ ∈ B)
      let B' : Finset G := B ∪ A.image (· + b₀)
      have hA'0 : (0 : G) ∈ A' := Finset.mem_filter.mpr ⟨hA, by simpa using hb₀⟩
      have hB'0 : (0 : G) ∈ B' := Finset.mem_union_left _ hB
      have hA'sub : A' ⊆ A := Finset.filter_subset _ _
      have hA'lt : A'.card < A.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hA'sub]
        exact ⟨a₀, ha₀, fun h => hab₀ (Finset.mem_filter.mp h).2⟩
      have hinter : B ∩ A.image (· + b₀) = A'.image (· + b₀) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image, A', Finset.mem_filter]
        constructor
        · rintro ⟨hxB, a, ha, rfl⟩
          exact ⟨a, ⟨ha, hxB⟩, rfl⟩
        · rintro ⟨a, ⟨ha, haB⟩, rfl⟩
          exact ⟨haB, a, ha, rfl⟩
      have hsum_card : A'.card + B'.card = A.card + B.card := by
        have h1 := Finset.card_union_add_card_inter B (A.image (· + b₀))
        rw [hinter, Finset.card_image_of_injective _ (add_left_injective b₀),
            Finset.card_image_of_injective _ (add_left_injective b₀)] at h1
        change B'.card + A'.card = B.card + A.card at h1
        omega
      have hsum_sub : A' + B' ⊆ A + B := by
        intro x hx
        rcases Finset.mem_add.mp hx with ⟨a', ha', y, hy, rfl⟩
        rcases Finset.mem_filter.mp ha' with ⟨ha'A, ha'B⟩
        rcases Finset.mem_union.mp hy with hyB | hyImg
        · exact Finset.add_mem_add ha'A hyB
        · rcases Finset.mem_image.mp hyImg with ⟨a, haA, rfl⟩
          have heq : a' + (a + b₀) = a + (a' + b₀) := by abel
          rw [heq]
          exact Finset.add_mem_add haA ha'B
      have hfilt_card :
          (A'.filter (fun a => -a ∈ B')).card ≤ (A.filter (fun a => -a ∈ B)).card := by
        let f : G → G := fun x => if -x ∈ B then x else -(x + b₀)
        have hf_maps : ∀ x ∈ A'.filter (fun a => -a ∈ B'), f x ∈ A.filter (fun a => -a ∈ B) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxA', hxB'⟩
          rcases Finset.mem_filter.mp hxA' with ⟨hxA, hxb₀⟩
          dsimp [f]
          split_ifs with hxB
          · exact Finset.mem_filter.mpr ⟨hxA, hxB⟩
          · rcases Finset.mem_union.mp hxB' with hxB' | hxImg
            · exact absurd hxB' hxB
            · rcases Finset.mem_image.mp hxImg with ⟨a, haA, haeq⟩
              have hxa : -(x + b₀) = a := by
                calc -(x + b₀) = -x - b₀ := by abel
                  _ = (a + b₀) - b₀ := by rw [← haeq]
                  _ = a := by abel
              have hnegeq : -(-(x + b₀)) = x + b₀ := neg_neg (x + b₀)
              rw [hxa]
              refine Finset.mem_filter.mpr ⟨haA, ?_⟩
              rw [← hxa, hnegeq]
              exact hxb₀
        have hf_inj : Set.InjOn f ↑(A'.filter (fun a => -a ∈ B')) := by
          intro x hx y hy hxy
          rcases Finset.mem_coe.mp hx |> Finset.mem_filter.mp with ⟨hxA', _⟩
          rcases Finset.mem_coe.mp hy |> Finset.mem_filter.mp with ⟨hyA', _⟩
          have hxb₀ : x + b₀ ∈ B := (Finset.mem_filter.mp hxA').2
          have hyb₀ : y + b₀ ∈ B := (Finset.mem_filter.mp hyA').2
          dsimp [f] at hxy
          split_ifs at hxy with hxB hyB
          · exact hxy
          · exfalso
            have : -y = x + b₀ := by
              calc -y = -(y + b₀) + b₀ := by abel
                _ = x + b₀ := by rw [← hxy]
            exact hyB (this ▸ hxb₀)
          · exfalso
            have : -x = y + b₀ := by
              calc -x = -(x + b₀) + b₀ := by abel
                _ = y + b₀ := by rw [hxy]
            exact hxB (this ▸ hyb₀)
          · exact add_left_injective b₀ (neg_inj.mp hxy)
        have himg_sub : (A'.filter (fun a => -a ∈ B')).image f ⊆ A.filter (fun a => -a ∈ B) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          exact hf_maps x hx
        calc (A'.filter (fun a => -a ∈ B')).card
            = ((A'.filter (fun a => -a ∈ B')).image f).card :=
              (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ (A.filter (fun a => -a ∈ B)).card := Finset.card_le_card himg_sub
      have hih := ih A'.card (hcard ▸ hA'lt) A' B' rfl hA'0 hB'0
      have hsum_card_le : (A' + B').card ≤ (A + B).card := Finset.card_le_card hsum_sub
      omega

/-- **Moser–Scherk theorem** (abelian Kemperman–Wehn): for any finite subsets `A, B` of an
additive commutative group and any `c ∈ A + B`,
`|A| + |B| ≤ |A + B| + |{a ∈ A | c - a ∈ B}|`. -/
lemma moser_scherk {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {c : G} (hc : c ∈ A + B) :
    A.card + B.card ≤ (A + B).card + (A.filter (fun a => c - a ∈ B)).card := by
  classical
  rcases Finset.mem_add.mp hc with ⟨a₀, ha₀, b₀, hb₀, rfl⟩
  let A₀ : Finset G := A.image (· - a₀)
  let B₀ : Finset G := B.image (· - b₀)
  have hA₀ : (0 : G) ∈ A₀ := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
  have hB₀ : (0 : G) ∈ B₀ := Finset.mem_image.mpr ⟨b₀, hb₀, sub_self b₀⟩
  have hcardA : A₀.card = A.card := Finset.card_image_of_injective _ (sub_left_injective)
  have hcardB : B₀.card = B.card := Finset.card_image_of_injective _ (sub_left_injective)
  have hsum : A₀ + B₀ = (A + B).image (· - (a₀ + b₀)) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_image, A₀, B₀]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
      abel
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine ⟨a - a₀, ⟨a, ha, rfl⟩, b - b₀, ⟨b, hb, rfl⟩, ?_⟩
      abel
  have hcard_sum : (A₀ + B₀).card = (A + B).card := by
    rw [hsum, Finset.card_image_of_injective _ sub_left_injective]
  have hfilt : A₀.filter (fun a => -a ∈ B₀) =
      (A.filter (fun a => (a₀ + b₀) - a ∈ B)).image (· - a₀) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, A₀, B₀]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbeq⟩⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have hba : b = a₀ + b₀ - a := by
        calc b = (b - b₀) + b₀ := by abel
          _ = -(a - a₀) + b₀ := by rw [hbeq]
          _ = a₀ + b₀ - a := by abel
      exact hba ▸ hb
    · rintro ⟨a, ⟨ha, haB⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ⟨a₀ + b₀ - a, haB, ?_⟩⟩
      abel
  have hcard_filt : (A₀.filter (fun a => -a ∈ B₀)).card =
      (A.filter (fun a => (a₀ + b₀) - a ∈ B)).card := by
    rw [hfilt, Finset.card_image_of_injective _ sub_left_injective]
  have hms := moser_scherk_zero A₀ B₀ hA₀ hB₀
  omega

/-- If `0 ∈ A`, then `0 ∈ iterAdd n A` for every `n : ℕ`. -/
lemma zero_mem_iterAdd {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) : ∀ n, (0 : G) ∈ iterAdd n A
  | 0 => Finset.mem_singleton_self 0
  | n + 1 => by
    change (0 : G) ∈ iterAdd n A + A
    simpa using Finset.add_mem_add (zero_mem_iterAdd h0 n) h0

/-- `iterAdd 1 A = A` for any finite subset `A` of an additive commutative group. -/
lemma iterAdd_one {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    iterAdd 1 A = A := by
  change ({0} : Finset G) + A = A
  ext x
  simp [Finset.mem_add]

/-- If `0 ∈ A`, then `iterAdd n A ⊆ iterAdd (n + 1) A` for every `n`. -/
lemma iterAdd_subset_iterAdd_succ {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) (n : ℕ) :
    iterAdd n A ⊆ iterAdd (n + 1) A := by
  intro x hx
  change x ∈ iterAdd n A + A
  simpa using Finset.add_mem_add hx h0

/-- If `0 ∈ A` and `m ≤ n`, then `iterAdd m A ⊆ iterAdd n A`. -/
lemma iterAdd_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) {m n : ℕ} (hmn : m ≤ n) :
    iterAdd m A ⊆ iterAdd n A := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (iterAdd_subset_iterAdd_succ h0 _)

/-- Every element of `iterAdd n A` lies in `AddSubgroup.closure (A : Set G)`. -/
lemma iterAdd_subset_closure {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∀ n, (iterAdd n A : Set G) ⊆ AddSubgroup.closure (A : Set G)
  | 0 => by
    intro x hx
    rw [Finset.mem_coe, iterAdd, Finset.mem_singleton] at hx
    subst hx
    exact (AddSubgroup.closure (A : Set G)).zero_mem
  | n + 1 => by
    intro x hx
    rw [Finset.mem_coe] at hx
    change x ∈ iterAdd n A + A at hx
    rcases Finset.mem_add.mp hx with ⟨y, hy, a, ha, rfl⟩
    exact (AddSubgroup.closure (A : Set G)).add_mem
      (iterAdd_subset_closure A n hy) (AddSubgroup.subset_closure ha)

/-- If `0 ∈ A` and the `n`-fold sumset `iterAdd n A` (`n ≥ 1`) stabilizes at step `n + 1`,
then `iterAdd n A` equals the subgroup generated by `A`. -/
lemma iterAdd_eq_closure_of_eq_succ {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) {n : ℕ} (_hn : 1 ≤ n)
    (heq : iterAdd (n + 1) A = iterAdd n A) :
    (iterAdd n A : Set G) = (AddSubgroup.closure (A : Set G) : Set G) := by
  apply Set.Subset.antisymm (iterAdd_subset_closure A n)
  intro g hg
  have hact : ∀ (k : G), k ∈ AddSubgroup.closure (A : Set G) →
      ∀ x ∈ iterAdd n A, x + k ∈ iterAdd n A := by
    intro k hk
    induction hk using AddSubgroup.closure_induction with
    | mem a ha =>
      intro x hx
      rw [← heq]
      change x + a ∈ iterAdd n A + A
      exact Finset.add_mem_add hx ha
    | zero =>
      intro x hx
      simpa using hx
    | add k₁ k₂ _ _ ih₁ ih₂ =>
      intro x hx
      rw [← add_assoc]
      exact ih₂ _ (ih₁ x hx)
    | neg k _ ih =>
      intro x hx
      have himg_sub : (iterAdd n A).image (· + k) ⊆ iterAdd n A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact ih y hy
      have himg_eq : (iterAdd n A).image (· + k) = iterAdd n A :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ (add_left_injective k)])
      have hximg : x ∈ (iterAdd n A).image (· + k) := himg_eq.symm ▸ hx
      rcases Finset.mem_image.mp hximg with ⟨y, hy, hyk⟩
      have hxy : x + -k = y := by
        calc x + -k = (y + k) + -k := by rw [← hyk]
          _ = y := by abel
      exact hxy ▸ hy
  have hz := hact g hg 0 (zero_mem_iterAdd h0 n)
  simpa using hz

/-- One-step growth bound for `iterAdd`: if `iterAdd (k + 2) A ≠ iterAdd (k + 1) A` with
`0 ∈ A`, then `(|A| + 1) / 2 + |iterAdd k A| ≤ |iterAdd (k + 1) A|`. -/
lemma card_iterAdd_step_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) (k : ℕ)
    (hne : iterAdd (k + 2) A ≠ iterAdd (k + 1) A) :
    (A.card + 1) / 2 + (iterAdd k A).card ≤ (iterAdd (k + 1) A).card := by
  classical
  have hsub1 : iterAdd k A ⊆ iterAdd (k + 1) A := iterAdd_subset_iterAdd_succ h0 k
  have hsub2 : iterAdd (k + 1) A ⊆ iterAdd (k + 2) A := iterAdd_subset_iterAdd_succ h0 (k + 1)
  have hex : ∃ x ∈ iterAdd (k + 2) A, x ∉ iterAdd (k + 1) A := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm h hsub2)
  rcases hex with ⟨x, hx2, hx1⟩
  change x ∈ iterAdd (k + 1) A + A at hx2
  rcases Finset.mem_add.mp hx2 with ⟨y, hy, a₀, ha₀, rfl⟩
  have hy' : y ∈ A + iterAdd k A := by
    change y ∈ iterAdd k A + A at hy
    rwa [add_comm] at hy
  have hms := moser_scherk hy'
  rw [add_comm A (iterAdd k A)] at hms
  let Astar : Finset G := A.filter (fun a => y - a ∈ iterAdd k A)
  change A.card + (iterAdd k A).card ≤ (iterAdd (k + 1) A).card + Astar.card at hms
  have himg_sub : Astar.image (fun a => y + a₀ - a) ⊆ iterAdd (k + 1) A \ iterAdd k A := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haA, hya⟩
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · have heq : y + a₀ - a = (y - a) + a₀ := by abel
      rw [heq]
      change (y - a) + a₀ ∈ iterAdd k A + A
      exact Finset.add_mem_add hya ha₀
    · intro hmem
      have heq : (y + a₀ - a) + a = y + a₀ := by abel
      apply hx1
      rw [← heq]
      change (y + a₀ - a) + a ∈ iterAdd k A + A
      exact Finset.add_mem_add hmem haA
  have himg_card : Astar.card ≤ (iterAdd (k + 1) A \ iterAdd k A).card := by
    rw [← Finset.card_image_of_injective Astar (sub_right_injective)]
    exact Finset.card_le_card himg_sub
  have hsdiff : (iterAdd (k + 1) A \ iterAdd k A).card =
      (iterAdd (k + 1) A).card - (iterAdd k A).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
  have hle : (iterAdd k A).card ≤ (iterAdd (k + 1) A).card := Finset.card_le_card hsub1
  omega

/-- **Olson's iterated sumset growth theorem** (Olson 1975, Thm 2.2): if `0 ∈ A` and `n ≥ 1`
satisfies `iterAdd n A ≠ ⟨A⟩`, then `|iterAdd n A| ≥ |A| + (n - 1) * ⌊(|A| + 1) / 2⌋`. -/
lemma card_iterAdd_ge_of_ne_closure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∈ A) {n : ℕ} (hn : 1 ≤ n)
    (hne : (iterAdd n A : Set G) ≠ (AddSubgroup.closure (A : Set G) : Set G)) :
    A.card + (n - 1) * ((A.card + 1) / 2) ≤ (iterAdd n A).card := by
  have hne_step : ∀ m, 1 ≤ m → m ≤ n → iterAdd (m + 1) A ≠ iterAdd m A := by
    intro m hm hmn heq
    apply hne
    have hm_eq := iterAdd_eq_closure_of_eq_succ h0 hm heq
    apply Set.Subset.antisymm (iterAdd_subset_closure A n)
    rw [← hm_eq]
    exact Finset.coe_subset.mpr (iterAdd_mono h0 hmn)
  suffices h : ∀ k, 1 ≤ k → k ≤ n →
      A.card + (k - 1) * ((A.card + 1) / 2) ≤ (iterAdd k A).card from
    h n hn le_rfl
  intro k hk hkn
  induction k, hk using Nat.le_induction with
  | base =>
    rw [iterAdd_one]
    simp
  | succ k hk ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    have ihk := ih hk_le
    have hstep := card_iterAdd_step_ge h0 k (hne_step (k + 1) (by omega) hkn)
    have hmul : (k + 1 - 1) * ((A.card + 1) / 2) =
        (k - 1) * ((A.card + 1) / 2) + (A.card + 1) / 2 := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    omega

/- ### Section 2: Olson's boundary-averaging lemma (Olson Lemma 3.1) -/

/-- The boundary size of `0` is `0`: `boundaryCard B 0 = 0`. -/
lemma boundaryCard_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) :
    boundaryCard B 0 = 0 := by
  simp [boundaryCard]

/-- Complement symmetry of boundary size: `|(Bᶜ + g) \ Bᶜ| = |(B + g) \ B|` in any finite
additive group. -/
lemma boundaryCard_compl {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (B : Finset G) (g : G) :
    boundaryCard Bᶜ g = boundaryCard B g := by
  have hsdiff : (Bᶜ.image (· + g)) \ Bᶜ = B \ (B.image (· + g)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hyB, rfl⟩, hxB⟩
      refine ⟨not_not.mp hxB, fun ⟨z, hzB, hzg⟩ => ?_⟩
      exact hyB ((add_right_cancel hzg) ▸ hzB)
    · rintro ⟨hxB, hximg⟩
      refine ⟨⟨x - g, fun h => hximg ⟨x - g, h, sub_add_cancel x g⟩, sub_add_cancel x g⟩,
        not_not.mpr hxB⟩
  rw [boundaryCard, hsdiff, boundaryCard]
  have h1 := Finset.card_sdiff_add_card_inter B (B.image (· + g))
  have h2 := Finset.card_sdiff_add_card_inter (B.image (· + g)) B
  have himg : (B.image (· + g)).card = B.card :=
    Finset.card_image_of_injective B (add_left_injective g)
  rw [Finset.inter_comm] at h1
  omega

/-- Subadditivity of boundary size: `λ_B(x + y) ≤ λ_B(x) + λ_B(y)`. -/
lemma boundaryCard_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (x y : G) :
    boundaryCard B (x + y) ≤ boundaryCard B x + boundaryCard B y := by
  have hsub : (B.image (· + (x + y))) \ B ⊆
      ((B.image (· + y)) \ B) ∪ (((B.image (· + x)) \ B).image (· + y)) := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzimg, hzB⟩
    rcases Finset.mem_image.mp hzimg with ⟨b, hb, rfl⟩
    by_cases hbx : b + x ∈ B
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b + x, hbx, add_assoc b x y⟩, hzB⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b + x,
          Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩, hbx⟩,
          add_assoc b x y⟩)
  calc boundaryCard B (x + y)
      ≤ (((B.image (· + y)) \ B) ∪ (((B.image (· + x)) \ B).image (· + y))).card :=
        Finset.card_le_card hsub
    _ ≤ ((B.image (· + y)) \ B).card + (((B.image (· + x)) \ B).image (· + y)).card :=
        Finset.card_union_le _ _
    _ ≤ boundaryCard B y + boundaryCard B x :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = boundaryCard B x + boundaryCard B y := Nat.add_comm _ _

/-- Iterated sumset boundary bound: if `boundaryCard B a ≤ α` for every `a ∈ A`, then
`boundaryCard B c ≤ n * α` for every `c ∈ iterAdd n A`. -/
lemma boundaryCard_iterAdd_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B A : Finset G) (α : ℕ) (hA : ∀ a ∈ A, boundaryCard B a ≤ α) :
    ∀ n, ∀ c ∈ iterAdd n A, boundaryCard B c ≤ n * α
  | 0, c, hc => by
    rw [iterAdd, Finset.mem_singleton] at hc
    subst hc
    rw [boundaryCard_zero]
    exact Nat.zero_le _
  | n + 1, c, hc => by
    change c ∈ iterAdd n A + A at hc
    rcases Finset.mem_add.mp hc with ⟨y, hy, a, ha, rfl⟩
    have h1 := boundaryCard_add_le B y a
    have h2 := boundaryCard_iterAdd_le B A α hA n y hy
    have h3 := hA a ha
    rw [Nat.succ_mul]
    omega

/-- Erdős–Heilbronn double-counting lower bound (Olson 1975, eq. (32)): for any finite set `B`
and any `C` of cardinality `2 * |B| - 1` not containing `0`, `∑_{c ∈ C} λ_B(c) ≥ |B|^2`. -/
lemma sum_boundaryCard_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B C : Finset G) (h0 : (0 : G) ∉ C) (hC : C.card = 2 * B.card - 1) :
    B.card ^ 2 ≤ ∑ c ∈ C, boundaryCard B c := by
  classical
  rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
  · simp [hB0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hBpos)
  have hsum_eq :
      (∑ c ∈ C, boundaryCard B c) + ∑ c ∈ C, ((B.image (· + c)) ∩ B).card =
        C.card * B.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ c ∈ C, (boundaryCard B c + ((B.image (· + c)) ∩ B).card)
        = ∑ c ∈ C, (B.image (· + c)).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact Finset.card_sdiff_add_card_inter (B.image (· + c)) B
      _ = ∑ _c ∈ C, B.card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact Finset.card_image_of_injective B (add_left_injective c)
      _ = C.card * B.card := by simp
  have hinter_eq : ∀ c : G,
      ((B.image (· + c)) ∩ B).card = (B.filter (fun b => b + c ∈ B)).card := by
    intro c
    have hset : (B.image (· + c)) ∩ B = (B.filter (fun b => b + c ∈ B)).image (· + c) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hbc⟩
        exact ⟨b, ⟨hb, hbc⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hbc⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, hbc⟩
    rw [hset, Finset.card_image_of_injective _ (add_left_injective c)]
  have hinter_le :
      ∑ c ∈ C, ((B.image (· + c)) ∩ B).card ≤ B.card * (B.card - 1) := by
    calc ∑ c ∈ C, ((B.image (· + c)) ∩ B).card
        = ∑ c ∈ C, (B.filter (fun b => b + c ∈ B)).card := by
          refine Finset.sum_congr rfl fun c _ => hinter_eq c
      _ = ∑ c ∈ C, ∑ b ∈ B, (if b + c ∈ B then 1 else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.card_filter]
      _ = ∑ b ∈ B, ∑ c ∈ C, (if b + c ∈ B then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ B, (C.filter (fun c => b + c ∈ B)).card := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _b ∈ B, (B.card - 1) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have himg_sub : (C.filter (fun c => b + c ∈ B)).image (b + ·) ⊆ B.erase b := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
            rcases Finset.mem_filter.mp hc with ⟨hcC, hbcB⟩
            refine Finset.mem_erase.mpr ⟨?_, hbcB⟩
            intro hEq
            have hc0 : c = 0 := by simpa using hEq
            exact h0 (hc0 ▸ hcC)
          calc (C.filter (fun c => b + c ∈ B)).card
              = ((C.filter (fun c => b + c ∈ B)).image (b + ·)).card :=
                (Finset.card_image_of_injective _ (add_right_injective b)).symm
            _ ≤ (B.erase b).card := Finset.card_le_card himg_sub
            _ = B.card - 1 := Finset.card_erase_of_mem hb
      _ = B.card * (B.card - 1) := by simp
  rw [hC, hm] at hsum_eq
  rw [hm] at hinter_le ⊢
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  rw [h1] at hsum_eq
  rw [h2] at hinter_le
  nlinarith

/-- Double the sum of integers from `2` to `n` (`n ≥ 1`) equals `n * (n + 1) - 2`. -/
lemma sum_Icc_two_int (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ j ∈ Finset.Icc 2 n, (j : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) - 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
    push_cast
    linarith

/-- Arithmetic core of Olson Lemma 3.1 Case 2 (`w < 2k - 1`): from `k ^ 2 ≤ α * S_sum` with
`2 * S_sum = 2w - 2u + u r (r - 1) + 2 r q`, `u = (w + 2) / 2`, and `w + (r - 2) u + q = 2k - 1`,
deduce `w + 2 ≤ 4 * α`. -/
lemma boundary_case2_ineq {k w u r q α S_sum : ℕ}
    (hk1 : 1 ≤ k) (hw1 : 1 ≤ w) (hu : u = (w + 2) / 2) (hr2 : 2 ≤ r)
    (hdiv : w + (r - 2) * u + q = 2 * k - 1) (hkS : k ^ 2 ≤ α * S_sum)
    (h2S : 2 * (S_sum : ℤ) =
      2 * (w : ℤ) - 2 * (u : ℤ) + (u : ℤ) * (r : ℤ) * ((r : ℤ) - 1) + 2 * (r : ℤ) * (q : ℤ)) :
    w + 2 ≤ 4 * α := by
  set S2 : ℤ :=
    2 * (w : ℤ) - 2 * (u : ℤ) + (u : ℤ) * (r : ℤ) * ((r : ℤ) - 1) + 2 * (r : ℤ) * (q : ℤ)
  have hkS_int : 2 * (k : ℤ) ^ 2 ≤ S2 * (α : ℤ) := by
    have h1 : ((k ^ 2 : ℕ) : ℤ) ≤ ((α * S_sum : ℕ) : ℤ) := Nat.cast_le.mpr hkS
    push_cast at h1
    nlinarith
  have hS2_pos : 0 < S2 := by
    have hkpos : (0 : ℤ) < 2 * (k : ℤ) ^ 2 := by positivity
    have hα0 : (0 : ℤ) ≤ (α : ℤ) := Nat.cast_nonneg α
    have hS0 : (0 : ℤ) ≤ S2 := by
      rw [← h2S]
      positivity
    nlinarith
  have hr_cast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
  have hdivZ : (w : ℤ) + ((r : ℤ) - 2) * (u : ℤ) + (q : ℤ) = 2 * (k : ℤ) - 1 := by
    have h1 : ((w + (r - 2) * u + q : ℕ) : ℤ) = ((2 * k - 1 : ℕ) : ℤ) := congrArg Nat.cast hdiv
    have hk_cast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    push_cast at h1
    rw [hr_cast, hk_cast] at h1
    exact h1
  have hkey_int : ((w : ℤ) + 1) * S2 < 8 * (k : ℤ) ^ 2 := by
    rcases Nat.even_or_odd w with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      set M : ℕ := m + 1
      have hwM : (w : ℤ) = 2 * (M : ℤ) - 2 := by
        have : w + 2 = 2 * M := by omega
        linarith [show (w : ℤ) + 2 = 2 * (M : ℤ) from by exact_mod_cast this]
      have huM : (u : ℤ) = (M : ℤ) := by
        have : u = M := by omega
        exact_mod_cast this
      have hrMq : (r : ℤ) * (M : ℤ) + (q : ℤ) = 2 * (k : ℤ) + 1 := by
        rw [hwM, huM] at hdivZ
        linarith
      have hM2 : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (show 2 ≤ M by omega)
      have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hk_eq : 2 * (k : ℤ) = (r : ℤ) * (M : ℤ) + (q : ℤ) - 1 := by linarith
      have hident : 4 * (k : ℤ) ^ 2 - (M : ℤ) * S2 =
          (M : ℤ) * ((M : ℤ) - 2) * ((r : ℤ) - 2) + ((q : ℤ) - 1) ^ 2 := by
        dsimp [S2]
        rw [hwM, huM]
        linear_combination ((r : ℤ) * (M : ℤ) + (q : ℤ) - 1 + 2 * (k : ℤ)) * hk_eq
      have hnonneg : 0 ≤ (M : ℤ) * ((M : ℤ) - 2) * ((r : ℤ) - 2) + ((q : ℤ) - 1) ^ 2 := by
        have hprod : 0 ≤ (M : ℤ) * ((M : ℤ) - 2) * ((r : ℤ) - 2) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith [sq_nonneg ((q : ℤ) - 1)]
      have hMS2 : (M : ℤ) * S2 ≤ 4 * (k : ℤ) ^ 2 := by linarith
      calc ((w : ℤ) + 1) * S2
          = (2 * (M : ℤ) - 1) * S2 := by rw [hwM]; ring
        _ < 2 * (M : ℤ) * S2 := by nlinarith
        _ ≤ 8 * (k : ℤ) ^ 2 := by linarith
    · set M : ℕ := m + 1
      have hwM : (w : ℤ) = 2 * (M : ℤ) - 1 := by
        have : w + 1 = 2 * M := by omega
        linarith [show (w : ℤ) + 1 = 2 * (M : ℤ) from by exact_mod_cast this]
      have huM : (u : ℤ) = (M : ℤ) := by
        have : u = M := by omega
        exact_mod_cast this
      have hrMq : (r : ℤ) * (M : ℤ) + (q : ℤ) = 2 * (k : ℤ) := by
        rw [hwM, huM] at hdivZ
        linarith
      have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hident : 4 * (k : ℤ) ^ 2 - (M : ℤ) * S2 =
          ((r : ℤ) - 2) * (M : ℤ) ^ 2 + 2 * (M : ℤ) + (q : ℤ) ^ 2 := by
        have h4k : 4 * (k : ℤ) ^ 2 = ((r : ℤ) * (M : ℤ) + (q : ℤ)) ^ 2 := by
          calc 4 * (k : ℤ) ^ 2 = (2 * (k : ℤ)) ^ 2 := by ring
            _ = ((r : ℤ) * (M : ℤ) + (q : ℤ)) ^ 2 := by rw [hrMq]
        dsimp [S2]
        rw [h4k, hwM, huM]
        ring
      have hpos : 0 < ((r : ℤ) - 2) * (M : ℤ) ^ 2 + 2 * (M : ℤ) + (q : ℤ) ^ 2 := by
        have h1 : 0 ≤ ((r : ℤ) - 2) * (M : ℤ) ^ 2 := by positivity
        have h2 : 0 ≤ (q : ℤ) ^ 2 := sq_nonneg _
        linarith
      have hMS2 : (M : ℤ) * S2 < 4 * (k : ℤ) ^ 2 := by linarith
      calc ((w : ℤ) + 1) * S2
          = 2 * ((M : ℤ) * S2) := by rw [hwM]; ring
        _ < 8 * (k : ℤ) ^ 2 := by linarith
  have hlt : ((w : ℤ) + 1) * S2 < (4 * (α : ℤ)) * S2 := by linarith
  have hlt' : (w : ℤ) + 1 < 4 * (α : ℤ) := by nlinarith
  omega

/-- **Olson's boundary-averaging lemma** (Olson 1975, Lemma 3.1): for a nonempty proper subset
`B` of a finite abelian group `G` with `k = min(|B|, |Bᶜ|)` and a subset `S ⊆ G \ {0}` whose
generated subgroup has order `≥ 2k`, some `a ∈ S` satisfies
`|(B + a) \ B| ≥ min((k + 1) / 2, (|S| + 2) / 4)`. -/
lemma exists_boundaryCard_ge {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (B S : Finset G) (hBne : B.Nonempty) (hBproper : B ≠ Finset.univ)
    (h0 : (0 : G) ∉ S)
    (hH : 2 * min B.card Bᶜ.card ≤ Nat.card (AddSubgroup.closure (S : Set G))) :
    ∃ a ∈ S,
      min (((min B.card Bᶜ.card : ℝ) + 1) / 2) (((S.card : ℝ) + 2) / 4) ≤
        (boundaryCard B a : ℝ) := by
  have hmain : ∀ B' : Finset G, B'.Nonempty → B' ≠ Finset.univ → B'.card ≤ B'ᶜ.card →
      2 * B'.card ≤ Nat.card (AddSubgroup.closure (S : Set G)) →
      ∃ a ∈ S, min (((B'.card : ℝ) + 1) / 2) (((S.card : ℝ) + 2) / 4) ≤
        (boundaryCard B' a : ℝ) := by
    intro B' hB'ne _hB'proper _hB'le hH'
    set k := B'.card
    set w := S.card
    have hk1 : 1 ≤ k := hB'ne.card_pos
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hSempty
      have hbot : AddSubgroup.closure (S : Set G) = ⊥ := by
        simp [hSempty]
      have hcard1 : Nat.card (AddSubgroup.closure (S : Set G)) = 1 := by
        rw [hbot]
        refine Nat.card_eq_one_iff_exists.mpr ⟨0, fun x => ?_⟩
        rcases x with ⟨x, hx⟩
        simp only [AddSubgroup.mem_bot] at hx
        subst hx
        rfl
      omega
    have hw1 : 1 ≤ w := hSne.card_pos
    set α := S.sup' hSne (boundaryCard B')
    obtain ⟨a, haS, ha_eq⟩ := Finset.exists_mem_eq_sup' hSne (boundaryCard B')
    have hα_bound : ∀ x ∈ S, boundaryCard B' x ≤ α := fun x hx =>
      Finset.le_sup' (boundaryCard B') hx
    refine ⟨a, haS, ?_⟩
    rw [← ha_eq]
    by_cases hcase : 2 * k - 1 ≤ w
    · obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq hcase
      have h0C : (0 : G) ∉ C := fun h => h0 (hCS h)
      have hsum_ge : k ^ 2 ≤ ∑ c ∈ C, boundaryCard B' c :=
        sum_boundaryCard_ge B' C h0C hCcard
      have hsum_le : ∑ c ∈ C, boundaryCard B' c ≤ (2 * k - 1) * α := by
        calc ∑ c ∈ C, boundaryCard B' c
            ≤ ∑ _c ∈ C, α := Finset.sum_le_sum fun c hc => hα_bound c (hCS hc)
          _ = C.card * α := by simp
          _ = (2 * k - 1) * α := by rw [hCcard]
      have hkα : k + 1 ≤ 2 * α := by
        obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
        have h1 : 2 * k - 1 = 2 * k₁ + 1 := by omega
        rw [hk₁] at hsum_ge
        rw [h1] at hsum_le
        by_contra hlt
        push Not at hlt
        nlinarith
      have hreal : ((k : ℝ) + 1) / 2 ≤ (α : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 * α : ℕ) : ℝ) := Nat.cast_le.mpr hkα
        push_cast at hcast
        linarith
      exact min_le_of_left_le hreal
    · have hwlt : w < 2 * k - 1 := Nat.lt_of_not_ge hcase
      have hk2 : 2 ≤ k := by omega
      let A : Finset G := insert 0 S
      have h0A : (0 : G) ∈ A := Finset.mem_insert_self 0 S
      have hAcard : A.card = w + 1 := Finset.card_insert_of_notMem h0
      have hA_bc : ∀ x ∈ A, boundaryCard B' x ≤ α := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rw [boundaryCard_zero]
          exact Nat.zero_le _
        · exact hα_bound x hxS
      have hclosure : AddSubgroup.closure (A : Set G) = AddSubgroup.closure (S : Set G) := by
        apply le_antisymm
        · rw [AddSubgroup.closure_le]
          intro x hx
          rcases Finset.mem_coe.mp hx |> Finset.mem_insert.mp with rfl | hxS
          · exact (AddSubgroup.closure (S : Set G)).zero_mem
          · exact AddSubgroup.subset_closure hxS
        · exact AddSubgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert 0 S))
      have hHA : 2 * k ≤ Nat.card (AddSubgroup.closure (A : Set G)) := by
        rw [hclosure]
        exact hH'
      set u := (w + 2) / 2
      have hu1 : 1 ≤ u := by omega
      set r := (2 * k - 1 - w) / u + 2
      set q := (2 * k - 1 - w) % u
      have hr2 : 2 ≤ r := Nat.le_add_left 2 _
      have hqu : q < u := Nat.mod_lt _ hu1
      have hdiv : w + (r - 2) * u + q = 2 * k - 1 := by
        have hdm := Nat.div_add_mod' (2 * k - 1 - w) u
        have hr_sub : r - 2 = (2 * k - 1 - w) / u := Nat.add_sub_cancel _ 2
        rw [hr_sub]
        omega
      have hiter_erase : ∀ n : ℕ, 1 ≤ n →
          min (2 * k - 1) (w + (n - 1) * u) ≤ ((iterAdd n A).erase 0).card := by
        intro n hn
        have h0n : (0 : G) ∈ iterAdd n A := zero_mem_iterAdd h0A n
        have herase : ((iterAdd n A).erase 0).card = (iterAdd n A).card - 1 :=
          Finset.card_erase_of_mem h0n
        rw [herase]
        by_cases heq : (iterAdd n A : Set G) = (AddSubgroup.closure (A : Set G) : Set G)
        · have hcard_eq : (iterAdd n A).card = Nat.card (AddSubgroup.closure (A : Set G)) := by
            rw [← Set.ncard_coe_finset (iterAdd n A), heq, ← Nat.card_coe_set_eq]
            rfl
          have h2k : 2 * k - 1 ≤ (iterAdd n A).card - 1 := by omega
          exact le_trans (min_le_left _ _) h2k
        · have hgrowth := card_iterAdd_ge_of_ne_closure h0A hn heq
          rw [hAcard, show (w + 1 + 1) / 2 = u from rfl] at hgrowth
          have hge : w + (n - 1) * u ≤ (iterAdd n A).card - 1 := by omega
          exact le_trans (min_le_right _ _) hge
      let t : ℕ → ℕ := fun n => if n = 0 then 0 else if n < r then w + (n - 1) * u else 2 * k - 1
      have ht0 : t 0 = 0 := by simp [t]
      have ht1 : t 1 = w := by
        have h1r : 1 < r := by omega
        simp [t, h1r]
      have htr : t r = 2 * k - 1 := by
        have hr0 : r ≠ 0 := by omega
        simp [t, hr0]
      have ht_mono : ∀ {m n}, m ≤ n → t m ≤ t n := by
        intro m n hmn
        dsimp [t]
        split_ifs with hm0 hmr hn0 hnr hnr'
        · exact le_rfl
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · omega
        · have hmul : (m - 1) * u ≤ (n - 1) * u := Nat.mul_le_mul_right u (by omega)
          omega
        · have hm_le : m - 1 ≤ r - 2 := by omega
          have hmul : (m - 1) * u ≤ (r - 2) * u := Nat.mul_le_mul_right u hm_le
          omega
        · omega
        · omega
        · exact le_rfl
      have ht_le_card : ∀ n, 1 ≤ n → n ≤ r → t n ≤ ((iterAdd n A).erase 0).card := by
        intro n hn hnr
        have hbase := hiter_erase n hn
        dsimp [t]
        split_ifs with hn0 hnlt
        · omega
        · have hn_le : n - 1 ≤ r - 2 := by omega
          have hmul : (n - 1) * u ≤ (r - 2) * u := Nat.mul_le_mul_right u hn_le
          have hmin : min (2 * k - 1) (w + (n - 1) * u) = w + (n - 1) * u :=
            min_eq_right (by omega)
          omega
        · have hnr_eq : n = r := by omega
          subst hnr_eq
          have hmul : (r - 1) * u = (r - 2) * u + u := by
            have : r - 1 = (r - 2) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
          have hmin : min (2 * k - 1) (w + (r - 1) * u) = 2 * k - 1 :=
            min_eq_left (by omega)
          omega
      have hchain : ∀ m, m ≤ r →
          ∃ C : Finset G, C ⊆ (iterAdd m A).erase 0 ∧ C.card = t m ∧
            ∑ c ∈ C, boundaryCard B' c ≤ α * ∑ j ∈ Finset.Icc 1 m, j * (t j - t (j - 1)) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨∅, Finset.empty_subset _, by simp [ht0], by simp⟩
        | succ m ih =>
          intro hm1r
          obtain ⟨C, hCsub, hCcard, hCsum⟩ := ih (Nat.le_of_succ_le hm1r)
          have hCsub' : C ⊆ (iterAdd (m + 1) A).erase 0 :=
            hCsub.trans (Finset.erase_subset_erase 0 (iterAdd_subset_iterAdd_succ h0A m))
          have htm_le : t m ≤ t (m + 1) := ht_mono (Nat.le_succ m)
          have ht_card := ht_le_card (m + 1) (by omega) hm1r
          have hsdiff_le : t (m + 1) - t m ≤ (((iterAdd (m + 1) A).erase 0) \ C).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub', hCcard]
            omega
          obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hsdiff_le
          have hdisj : Disjoint C D := by
            rw [Finset.disjoint_left]
            intro x hxC hxD
            exact (Finset.mem_sdiff.mp (hDsub hxD)).2 hxC
          refine ⟨C ∪ D, Finset.union_subset hCsub' (hDsub.trans Finset.sdiff_subset), ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hCcard, hDcard]
            omega
          · have hDsum : ∑ c ∈ D, boundaryCard B' c ≤ α * ((m + 1) * (t (m + 1) - t m)) := by
              calc ∑ c ∈ D, boundaryCard B' c
                  ≤ ∑ _c ∈ D, (m + 1) * α := by
                    refine Finset.sum_le_sum fun c hc => ?_
                    have hc' : c ∈ iterAdd (m + 1) A :=
                      Finset.mem_of_mem_erase (Finset.sdiff_subset (hDsub hc))
                    exact boundaryCard_iterAdd_le B' A α hA_bc (m + 1) c hc'
                _ = D.card * ((m + 1) * α) := by simp
                _ = (t (m + 1) - t m) * ((m + 1) * α) := by rw [hDcard]
                _ = α * ((m + 1) * (t (m + 1) - t m)) := by ring
            rw [Finset.sum_union hdisj, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
                Nat.mul_add]
            exact Nat.add_le_add hCsum hDsum
      obtain ⟨C, hCsub, hCcard, hCsum⟩ := hchain r le_rfl
      have h0C : (0 : G) ∉ C := fun h => (Finset.mem_erase.mp (hCsub h)).1 rfl
      have hsum_ge : k ^ 2 ≤ ∑ c ∈ C, boundaryCard B' c :=
        sum_boundaryCard_ge B' C h0C (by rw [hCcard, htr])
      set S_sum := ∑ j ∈ Finset.Icc 1 r, j * (t j - t (j - 1))
      have hkS : k ^ 2 ≤ α * S_sum := le_trans hsum_ge hCsum
      have hS_split : (S_sum : ℤ) = (w : ℤ) +
          (u : ℤ) * ∑ j ∈ Finset.Icc 2 (r - 1), (j : ℤ) + (r : ℤ) * (q : ℤ) := by
        have hIcc1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have h1notin : (1 : ℕ) ∉ Finset.Icc 2 r := by simp
        have hIcc2 : ∑ j ∈ Finset.Icc 2 r, j * (t j - t (j - 1)) =
            (∑ j ∈ Finset.Icc 2 (r - 1), j * (t j - t (j - 1))) + r * (t r - t (r - 1)) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr_eq]
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (r - 1) + 1), ← hr_eq]
        have hS_nat : S_sum = w + (∑ j ∈ Finset.Icc 2 (r - 1), j * u) + r * q := by
          dsimp [S_sum]
          rw [hIcc1, Finset.sum_insert h1notin, hIcc2]
          have hfirst : 1 * (t 1 - t (1 - 1)) = w := by simp [ht0, ht1]
          have hlast : r * (t r - t (r - 1)) = r * q := by
            have htr1 : t (r - 1) = w + (r - 2) * u := by
              have hne0 : r - 1 ≠ 0 := by omega
              have hlt : r - 1 < r := by omega
              simp [t, hne0, hlt, show r - 1 - 1 = r - 2 by omega]
            rw [htr, htr1]
            congr 1
            omega
          have hmid : ∑ j ∈ Finset.Icc 2 (r - 1), j * (t j - t (j - 1)) =
              ∑ j ∈ Finset.Icc 2 (r - 1), j * u := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_Icc] at hj
            have htj : t j = w + (j - 1) * u := by
              have hj0 : j ≠ 0 := by omega
              have hjr : j < r := by omega
              simp [t, hj0, hjr]
            have htj1 : t (j - 1) = w + (j - 2) * u := by
              have hj0 : j - 1 ≠ 0 := by omega
              have hjr : j - 1 < r := by omega
              simp [t, hj0, hjr, show j - 1 - 1 = j - 2 by omega]
            rw [htj, htj1]
            have hdiff : w + (j - 1) * u - (w + (j - 2) * u) = u := by
              have : j - 1 = (j - 2) + 1 := by omega
              rw [this, Nat.add_mul, one_mul]
              omega
            rw [hdiff]
          rw [hfirst, hlast, hmid, ← add_assoc]
        rw [hS_nat]
        push_cast
        rw [← Finset.sum_mul]
        ring
      have h2S : 2 * (S_sum : ℤ) =
          2 * (w : ℤ) - 2 * (u : ℤ) + (u : ℤ) * (r : ℤ) * ((r : ℤ) - 1) +
            2 * (r : ℤ) * (q : ℤ) := by
        have hmid2 := sum_Icc_two_int (r - 1) (by omega)
        have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hr_cast] at hmid2
        rw [hS_split]
        linear_combination (u : ℤ) * hmid2
      have hwα : w + 2 ≤ 4 * α :=
        boundary_case2_ineq hk1 hw1 rfl hr2 hdiv hkS h2S
      have hreal : ((w : ℝ) + 2) / 4 ≤ (α : ℝ) := by
        have hcast : ((w + 2 : ℕ) : ℝ) ≤ ((4 * α : ℕ) : ℝ) := Nat.cast_le.mpr hwα
        push_cast at hcast
        linarith
      exact min_le_of_right_le hreal
  by_cases hle : B.card ≤ Bᶜ.card
  · have hmin : min B.card Bᶜ.card = B.card := min_eq_left hle
    have hminR : min (B.card : ℝ) (Bᶜ.card : ℝ) = (B.card : ℝ) :=
      min_eq_left (Nat.cast_le.mpr hle)
    rw [hmin] at hH
    rw [hminR]
    exact hmain B hBne hBproper hle hH
  · have hle' : Bᶜ.card ≤ B.card := Nat.le_of_not_ge hle
    have hmin : min B.card Bᶜ.card = Bᶜ.card := min_eq_right hle'
    have hminR : min (B.card : ℝ) (Bᶜ.card : ℝ) = (Bᶜ.card : ℝ) :=
      min_eq_right (Nat.cast_le.mpr hle')
    have hBcne : Bᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      have hcc := congrArg compl hc
      simp only [compl_compl, Finset.compl_empty] at hcc
      exact hBproper hcc
    have hBcproper : Bᶜ ≠ Finset.univ := by
      intro hc
      have hcc := congrArg compl hc
      simp only [compl_compl, Finset.compl_univ] at hcc
      exact hBne.ne_empty hcc
    have hBcle : Bᶜ.card ≤ (Bᶜ)ᶜ.card := by simpa using hle'
    rw [hmin] at hH
    rw [hminR]
    obtain ⟨a, haS, ha_bound⟩ := hmain Bᶜ hBcne hBcproper hBcle hH
    rw [boundaryCard_compl] at ha_bound
    exact ⟨a, haS, ha_bound⟩

/- ### Section 3: Olson's recursion and greedy subset-sum growth (Olson Thm 3.1) -/

/-- Unfolding of `olsonY s (t + 1)` for `t ≥ 2`. -/
lemma olsonY_succ (s t : ℕ) (ht : 2 ≤ t) :
    olsonY s (t + 1) =
      olsonY s t + min ((olsonY s t + 1) / 2) (((s : ℝ) - (t + 1 : ℝ) + 3) / 4) := by
  rcases t with _ | _ | k
  · omega
  · omega
  · rfl

/-- For `2 ≤ t ≤ s`, `olsonY s t ≥ 4`. -/
lemma olsonY_ge_four {s t : ℕ} (ht : 2 ≤ t) (hts : t ≤ s) : 4 ≤ olsonY s t := by
  induction t, ht using Nat.le_induction with
  | base => simp [olsonY]
  | succ k hk ih =>
    rw [olsonY_succ s k hk]
    have h4 := ih (Nat.le_of_succ_le hts)
    have hmin : 0 ≤ min ((olsonY s k + 1) / 2) (((s : ℝ) - (k + 1 : ℝ) + 3) / 4) := by
      refine le_min (by linarith) ?_
      have hks : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hts
      linarith
    linarith

/-- `olsonY s` is nondecreasing on `[2, s]`. -/
lemma olsonY_mono {s t k : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hks : k ≤ s) :
    olsonY s t ≤ olsonY s k := by
  induction k, htk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h1 := ih (Nat.le_of_succ_le hks)
    rw [olsonY_succ s m (le_trans ht hm)]
    have h4 := olsonY_ge_four (le_trans ht hm) (Nat.le_of_succ_le hks)
    have hmin : 0 ≤ min ((olsonY s m + 1) / 2) (((s : ℝ) - (m + 1 : ℝ) + 3) / 4) := by
      refine le_min (by linarith) ?_
      have hms : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hks
      linarith
    linarith

/-- Exponential growth helper for the `u ≥ 10` regime of `olsonY_lower_bound`. -/
lemma olsonY_large_u_helper {u : ℕ} (hu : 10 ≤ u) :
    18 * ((u : ℝ) - 2) < 10 * (3 / 2 : ℝ) ^ (u - 3) + ((u : ℝ) - 3) := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow7 : (3 / 2 : ℝ) ^ 7 ≤ (3 / 2 : ℝ) ^ (k - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow4 : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ (k - 3) := by
      have : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 7 := by norm_num
      linarith
    have hk_eq : k + 1 - 3 = (k - 3) + 1 := by omega
    rw [hk_eq, pow_succ]
    push_cast
    linarith

/-- The one-step map `x ↦ x + min((x + 1)/2, c)` of Olson's recursion is monotone in `x`. -/
lemma olsonY_step_mono {x y c : ℝ} (hxy : x ≤ y) :
    x + min ((x + 1) / 2) c ≤ y + min ((y + 1) / 2) c := by
  exact add_le_add hxy (le_min (le_trans (min_le_left _ _) (by linarith)) (min_le_right _ _))

/-- **Closed-form lower bound for Olson's recursion** (Olson 1975, eq. (11)): for every `s ≥ 3`,
there exists `Δ < s^2 / 72` such that for all `2 ≤ t ≤ s`,
`olsonY s t ≥ 4 + [(s - 2)(s + 3) - (s - t)(s - t + 5)] / 8 - Δ`. -/
lemma olsonY_lower_bound {s : ℕ} (hs : 3 ≤ s) :
    ∃ Δ : ℝ, Δ < (s : ℝ) ^ 2 / 72 ∧
      ∀ t : ℕ, 2 ≤ t → t ≤ s →
        4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) - ((s : ℝ) - t) * ((s : ℝ) - t + 5)) / 8 - Δ ≤
          olsonY s t := by
  classical
  let F : ℕ → ℝ := fun t =>
    4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) - ((s : ℝ) - t) * ((s : ℝ) - t + 5)) / 8
  have hF2 : F 2 = 4 := by
    dsimp [F]
    ring
  have hFsucc : ∀ t : ℕ, F (t + 1) - F t = ((s : ℝ) - (t + 1 : ℝ) + 3) / 4 := by
    intro t
    dsimp [F]
    push_cast
    ring
  let P : ℕ → Prop := fun t => (olsonY s t + 1) / 2 < ((s : ℝ) - (t + 1 : ℝ) + 3) / 4
  have hnotPs : ¬ P s := by
    have h4 := olsonY_ge_four (by omega : 2 ≤ s) le_rfl
    dsimp [P]
    linarith
  have hex : ∃ u, 2 ≤ u ∧ ¬ P u := ⟨s, by omega, hnotPs⟩
  let u := Nat.find hex
  have hu_spec : 2 ≤ u ∧ ¬ P u := Nat.find_spec hex
  have hu2 : 2 ≤ u := hu_spec.1
  have hnotPu : ¬ P u := hu_spec.2
  have hus : u ≤ s := Nat.find_min' hex ⟨by omega, hnotPs⟩
  have hu_min : ∀ t, 2 ≤ t → t < u → P t := by
    intro t ht htu
    by_contra hnt
    exact Nat.find_min hex htu ⟨ht, hnt⟩
  have hnotP_ge : ∀ k, u ≤ k → k ≤ s → ¬ P k := by
    intro k huk hks hPk
    have hy := olsonY_mono hu2 huk hks
    have hku : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast huk
    dsimp [P] at hnotPu hPk
    apply hnotPu
    linarith
  have hy_pow : ∀ t, 2 ≤ t → t ≤ u → olsonY s t = 5 * (3 / 2 : ℝ) ^ (t - 2) - 1 := by
    intro t ht htu
    induction t, ht using Nat.le_induction with
    | base => norm_num [olsonY]
    | succ k hk ih =>
      have hku : k < u := by omega
      have hPk := hu_min k hk hku
      rw [olsonY_succ s k hk, min_eq_left (le_of_lt hPk), ih (Nat.le_of_succ_le htu)]
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
      ring
  have h_up : ∀ a b, 2 ≤ a → a ≤ b → b ≤ u → F a - olsonY s a ≤ F b - olsonY s b := by
    intro a b ha hab hbu
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hbu)
      have hmu : m < u := by omega
      have ham : 2 ≤ m := le_trans ha hm
      have hPm := hu_min m ham hmu
      have hF := hFsucc m
      rw [olsonY_succ s m ham, min_eq_left (le_of_lt hPm)]
      dsimp [P] at hPm
      linarith
  have h_eq : ∀ b, u ≤ b → b ≤ s → F b - olsonY s b = F u - olsonY s u := by
    intro b hub hbs
    induction b, hub using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hbs)
      have hnotPm := hnotP_ge m hm (Nat.le_of_succ_le hbs)
      have hle : ((s : ℝ) - (m + 1 : ℝ) + 3) / 4 ≤ (olsonY s m + 1) / 2 := by
        dsimp [P] at hnotPm
        linarith
      have hF := hFsucc m
      rw [olsonY_succ s m (le_trans hu2 hm), min_eq_right hle]
      linarith
  let Δ : ℝ := F u - olsonY s u
  refine ⟨Δ, ?_, ?_⟩
  · by_cases hu2_eq : u = 2
    · have hΔ0 : Δ = 0 := by
        dsimp [Δ]
        rw [hu2_eq, hF2]
        simp [olsonY]
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      rw [hΔ0]
      positivity
    · have hu3 : 3 ≤ u := by omega
      have hyu : olsonY s u = 5 * (3 / 2 : ℝ) ^ (u - 2) - 1 := hy_pow u hu2 le_rfl
      have hΔ_eq :
          Δ = (2 * (s : ℝ) * ((u : ℝ) - 2) + (u : ℝ) * (5 - (u : ℝ)) + 34 -
            40 * (3 / 2 : ℝ) ^ (u - 2)) / 8 := by
        dsimp [Δ, F]
        rw [hyu]
        ring
      by_cases hu9 : u ≤ 9
      · suffices h : 0 < (s : ℝ) ^ 2 - 72 * Δ by linarith
        have hsq : 0 ≤ ((s : ℝ) - 9 * ((u : ℝ) - 2)) ^ 2 := sq_nonneg _
        interval_cases u <;> norm_num at hΔ_eq hsq ⊢ <;> nlinarith
      · have hu10 : 10 ≤ u := by omega
        have hu_sub : 2 ≤ u - 1 := by omega
        have hPu1 := hu_min (u - 1) hu_sub (by omega)
        have hyu1 := hy_pow (u - 1) hu_sub (by omega)
        dsimp [P] at hPu1
        rw [hyu1, show u - 1 - 2 = u - 3 by omega] at hPu1
        have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hu_cast] at hPu1
        have hlt_s : 10 * (3 / 2 : ℝ) ^ (u - 3) + ((u : ℝ) - 3) < (s : ℝ) := by linarith
        have h18 : 18 * ((u : ℝ) - 2) < (s : ℝ) :=
          lt_trans (olsonY_large_u_helper hu10) hlt_s
        have huR : (10 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu10
        have hpow_pos : (0 : ℝ) ≤ 40 * (3 / 2 : ℝ) ^ (u - 2) := by positivity
        have hquad : (u : ℝ) * (5 - (u : ℝ)) + 34 < 0 := by nlinarith
        have hΔ_lt : Δ < 2 * (s : ℝ) * ((u : ℝ) - 2) / 8 := by linarith
        have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hmul : 18 * ((u : ℝ) - 2) * (s : ℝ) < (s : ℝ) * (s : ℝ) :=
          mul_lt_mul_of_pos_right h18 hs0
        linarith
  · intro t ht hts
    have htle : F t - olsonY s t ≤ Δ := by
      by_cases htu : t ≤ u
      · exact h_up t u ht htu le_rfl
      · exact (h_eq t (by omega) hts).le
    dsimp [Δ, F] at htle ⊢
    linarith

/-- Pigeonhole full-coverage lemma: if `|B| + |C| > |G|` for subsets `B, C` of a finite
additive group `G`, then `B + C = Finset.univ`. -/
lemma add_eq_univ_of_card_lt_add {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B C : Finset G} (h : Fintype.card G < B.card + C.card) :
    B + C = Finset.univ := by
  ext g
  simp only [Finset.mem_univ, iff_true]
  let C' : Finset G := C.image (fun c => g - c)
  have hC' : C'.card = C.card :=
    Finset.card_image_of_injective C (fun _ _ hxy => sub_right_injective hxy)
  have hunion : (B ∪ C').card ≤ Fintype.card G := Finset.card_le_univ _
  have hcard := Finset.card_union_add_card_inter B C'
  have hinter : 0 < (B ∩ C').card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hinter
  rw [Finset.mem_inter] at hb
  rcases Finset.mem_image.mp hb.2 with ⟨c, hcC, rfl⟩
  exact Finset.mem_add.mpr ⟨g - c, hb.1, c, hcC, sub_add_cancel g c⟩

/-- Inserting a fresh element `x ∉ A` increases `subsetSum` by `boundaryCard A.subsetSum x`. -/
lemma subsetSum_insert_of_notMem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {x : G} (hx : x ∉ A) :
    (insert x A).subsetSum = A.subsetSum ∪ A.subsetSum.image (· + x) ∧
      (insert x A).subsetSum.card = A.subsetSum.card + boundaryCard A.subsetSum x := by
  have heq : (insert x A).subsetSum = A.subsetSum ∪ A.subsetSum.image (· + x) := by
    ext y
    simp only [Finset.mem_subsetSum_iff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨T, hT, rfl⟩
      by_cases hxT : x ∈ T
      · right
        refine ⟨∑ z ∈ T.erase x, z, ⟨T.erase x, ?_, rfl⟩, ?_⟩
        · intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzx, hzT⟩
          exact (Finset.mem_insert.mp (hT hzT)).resolve_left hzx
        · rw [Finset.sum_erase_add _ _ hxT]
      · left
        refine ⟨T, ?_, rfl⟩
        intro z hz
        exact (Finset.mem_insert.mp (hT hz)).resolve_left (fun h => hxT (h ▸ hz))
    · rintro (⟨T, hT, rfl⟩ | ⟨_, ⟨T, hT, rfl⟩, rfl⟩)
      · exact ⟨T, hT.trans (Finset.subset_insert x A), rfl⟩
      · have hxT : x ∉ T := fun h => hx (hT h)
        refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
        rw [Finset.sum_insert hxT, add_comm]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc (A.subsetSum ∪ A.subsetSum.image (· + x)).card
      = (A.subsetSum ∪ (A.subsetSum.image (· + x) \ A.subsetSum)).card := by
        rw [Finset.union_sdiff_self_eq_union]
    _ = A.subsetSum.card + boundaryCard A.subsetSum x :=
        Finset.card_union_of_disjoint disjoint_sdiff_self_right

/-- For disjoint subsets `P, R` of a zero-sum-free set `S`, `0 ∉ P.subsetSum + R`, so
`P.subsetSum ≠ Finset.univ` and `|R| ≤ |P.subsetSumᶜ|` whenever `R` is nonempty. -/
lemma zero_notMem_subsetSum_add_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S P R : Finset G} (hzsf : IsZeroSumFree S) (hPS : P ⊆ S) (hRS : R ⊆ S)
    (hdisj : Disjoint P R) :
    (0 : G) ∉ P.subsetSum + R := by
  intro h0
  rcases Finset.mem_add.mp h0 with ⟨b, hb, x, hx, hbx⟩
  rcases Finset.mem_subsetSum_iff.mp hb with ⟨T, hTP, rfl⟩
  have hxT : x ∉ T := fun h => Finset.disjoint_left.mp hdisj (hTP h) hx
  have hsub : insert x T ⊆ S := Finset.insert_subset (hRS hx) (hTP.trans hPS)
  have hsum : ∑ y ∈ insert x T, y = 0 := by
    rw [Finset.sum_insert hxT, add_comm]
    exact hbx
  exact hzsf (insert x T) hsub (Finset.insert_nonempty x T) hsum

/-- If `P, R ⊆ S` are disjoint with `R` nonempty and `S` zero-sum-free, then
`P.subsetSum ≠ Finset.univ` and `R.card ≤ P.subsetSumᶜ.card`. -/
lemma subsetSum_ne_univ_and_card_le_compl {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {S P R : Finset G} (hzsf : IsZeroSumFree S) (hPS : P ⊆ S) (hRS : R ⊆ S)
    (hdisj : Disjoint P R) (hRne : R.Nonempty) :
    P.subsetSum ≠ Finset.univ ∧ R.card ≤ P.subsetSumᶜ.card := by
  have h0 : (0 : G) ∉ P.subsetSum + R :=
    zero_notMem_subsetSum_add_of_zeroSumFree hzsf hPS hRS hdisj
  refine ⟨?_, ?_⟩
  · intro huniv
    obtain ⟨x, hx⟩ := hRne
    have hneg : -x ∈ P.subsetSum := huniv ▸ Finset.mem_univ (-x)
    exact h0 (Finset.mem_add.mpr ⟨-x, hneg, x, hx, neg_add_cancel x⟩)
  · have hne : P.subsetSum + R ≠ Finset.univ := by
      intro huniv
      exact h0 (huniv ▸ Finset.mem_univ 0)
    have hle : P.subsetSum.card + R.card ≤ Fintype.card G := by
      by_contra hlt
      push Not at hlt
      exact hne (add_eq_univ_of_card_lt_add hlt)
    have hcompl : P.subsetSum.card + P.subsetSumᶜ.card = Fintype.card G :=
      Finset.card_add_card_compl _
    omega

/-- Any two distinct elements of a zero-sum-free set have `4` distinct subset sums. -/
lemma card_subsetSum_pair_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hzsf : IsZeroSumFree S) {a₀ a₁ : G}
    (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S) (hne : a₀ ≠ a₁) :
    ({a₀, a₁} : Finset G).subsetSum.card = 4 := by
  have ha₀_ne0 : a₀ ≠ 0 := by
    have := hzsf {a₀} (Finset.singleton_subset_iff.mpr ha₀) (Finset.singleton_nonempty a₀)
    simpa using this
  have ha₁_ne0 : a₁ ≠ 0 := by
    have := hzsf {a₁} (Finset.singleton_subset_iff.mpr ha₁) (Finset.singleton_nonempty a₁)
    simpa using this
  have ha₀₁_ne0 : a₀ + a₁ ≠ 0 := by
    have hsub : ({a₀, a₁} : Finset G) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha₀
      · rw [Finset.mem_singleton.mp hx1]
        exact ha₁
    have hsum := hzsf {a₀, a₁} hsub (Finset.insert_nonempty a₀ {a₁})
    rw [Finset.sum_pair hne] at hsum
    exact hsum
  have h1 : ({a₁} : Finset G).subsetSum = {0, a₁} := by
    have := (subsetSum_insert_of_notMem (A := (∅ : Finset G)) (Finset.notMem_empty a₁)).1
    simpa [Finset.subsetSum] using this
  have h2 : ({a₀, a₁} : Finset G).subsetSum = {0, a₁, a₀, a₁ + a₀} := by
    have hnot : a₀ ∉ ({a₁} : Finset G) := by simp [hne]
    rw [(subsetSum_insert_of_notMem hnot).1, h1]
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    aesop
  rw [h2]
  have hne1 : (0 : G) ∉ ({a₁, a₀, a₁ + a₀} : Finset G) := by
    simp [ha₁_ne0.symm, ha₀_ne0.symm, add_comm a₁ a₀, ha₀₁_ne0.symm]
  have hne2 : a₁ ∉ ({a₀, a₁ + a₀} : Finset G) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hne.symm, fun h => ha₀_ne0 ?_⟩
    calc a₀ = (a₁ + a₀) - a₁ := by abel
      _ = a₁ - a₁ := by rw [← h]
      _ = 0 := sub_self a₁
  have hne3 : a₀ ∉ ({a₁ + a₀} : Finset G) := by
    simp only [Finset.mem_singleton]
    intro h
    apply ha₁_ne0
    calc a₁ = (a₁ + a₀) - a₀ := by abel
      _ = a₀ - a₀ := by rw [← h]
      _ = 0 := sub_self a₀
  rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_insert_of_notMem hne3, Finset.card_singleton]

/-- **Olson's greedy subset-sum growth theorem** (Olson 1975, Thm 3.1, zero-sum-free form):
for a zero-sum-free generating set `S` of a finite abelian group `G` with `|S| = s ≥ 3`, there
is an ordering `a : Fin s ↪ G` of `S`, an index `2 ≤ q ≤ s`, and `Δ < s^2 / 72` such that
`|Σ(a_0, ..., a_{t-1})| ≥ 4 + [(s - 2)(s + 3) - (s - t)(s - t + 5)] / 8 - Δ` for all
`2 ≤ t ≤ q`, and if `q < s` then `H = ⟨a_q, ..., a_{s-1}⟩` is a proper subgroup of `G` with
`|H| < 2 * min(|Σ(a_0, ..., a_{q-1})|, |Σ(a_0, ..., a_{q-1})ᶜ|)`. -/
lemma olson_greedy_growth {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (hs : 3 ≤ S.card) (_hgen : AddSubgroup.closure (S : Set G) = ⊤)
    (hzsf : IsZeroSumFree S) :
    ∃ (a : Fin S.card ↪ G) (q : ℕ) (Δ : ℝ),
      (∀ i, a i ∈ S) ∧ 2 ≤ q ∧ q ≤ S.card ∧ Δ < (S.card : ℝ) ^ 2 / 72 ∧
      (∀ t : ℕ, 2 ≤ t → t ≤ q →
        4 + (((S.card : ℝ) - 2) * ((S.card : ℝ) + 3) -
            ((S.card : ℝ) - t) * ((S.card : ℝ) - t + 5)) / 8 - Δ ≤
          (((Finset.univ.filter (fun i : Fin S.card => i.1 < t)).image a).subsetSum.card : ℝ)) ∧
      (q < S.card →
        let Sq := ((Finset.univ.filter (fun i : Fin S.card => i.1 < q)).image a).subsetSum
        let H := AddSubgroup.closure
          (((Finset.univ.filter (fun i : Fin S.card => q ≤ i.1)).image a) : Set G)
        H ≠ ⊤ ∧ Nat.card H < 2 * min Sq.card Sqᶜ.card) := by
  classical
  have hchain : ∀ k, 2 ≤ k → k ≤ S.card →
      ∃ L : List G, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧
        ∀ t (ht2 : 2 ≤ t) (htk : t < k) (htL : t < L.length),
          ∀ x ∈ S \ (L.take t).toFinset,
            boundaryCard (L.take t).toFinset.subsetSum x ≤
              boundaryCard (L.take t).toFinset.subsetSum (L[t]'htL) := by
    intro k hk hks
    induction k, hk using Nat.le_induction with
    | base =>
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀⟩ := hSne
      have hEne : (S.erase a₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₀]
        omega
      obtain ⟨a₁, ha₁⟩ := hEne
      rcases Finset.mem_erase.mp ha₁ with ⟨hne, ha₁S⟩
      refine ⟨[a₀, a₁], rfl, ?_, ?_, fun t ht2 htk => by omega⟩
      · simp [hne.symm]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
    | succ k hk ih =>
      obtain ⟨L, hlen, hnodup, hLS, hgreedy⟩ := ih (Nat.le_of_succ_le hks)
      have hLcard : L.toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hLsub : L.toFinset ⊆ S := by
        intro x hx
        exact hLS x (List.mem_toFinset.mp hx)
      have hRne : (S \ L.toFinset).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub, hLcard]
        omega
      set f := boundaryCard L.toFinset.subsetSum
      obtain ⟨x, hxR, hx_max⟩ := Finset.exists_mem_eq_sup' hRne f
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxR).1
      have hxnotL : x ∉ L := fun h => (Finset.mem_sdiff.mp hxR).2 (List.mem_toFinset.mpr h)
      refine ⟨L ++ [x], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton x, ?_⟩
        intro y hy z hz
        simp only [List.mem_singleton] at hz
        subst hz
        exact fun heq => hxnotL (heq ▸ hy)
      · intro y hy
        rcases List.mem_append.mp hy with hyL | hyx
        · exact hLS y hyL
        · simp only [List.mem_singleton] at hyx
          exact hyx ▸ hxS
      · intro t ht2 htk htL y hy
        by_cases htk_lt : t < k
        · have htL' : t < L.length := by omega
          have htake : (L ++ [x]).take t = L.take t :=
            List.take_append_of_le_length (by omega)
          have hget : (L ++ [x])[t]'htL = L[t]'htL' :=
            List.getElem_append_left htL'
          rw [hget]
          simp only [htake] at hy ⊢
          exact hgreedy t ht2 htk_lt htL' y hy
        · have htk_eq : t = k := by omega
          have htake : (L ++ [x]).take t = L := by
            rw [htk_eq, ← hlen]
            exact List.take_left' rfl
          have hget : (L ++ [x])[t]'htL = x := by
            have hk_le : L.length ≤ t := by omega
            rw [List.getElem_append_right hk_le]
            have hidx : t - L.length = 0 := by omega
            simp [hidx]
          rw [hget]
          simp only [htake] at hy ⊢
          calc boundaryCard L.toFinset.subsetSum y
              ≤ (S \ L.toFinset).sup' hRne f := Finset.le_sup' f hy
            _ = boundaryCard L.toFinset.subsetSum x := hx_max
  obtain ⟨L, hlen, hnodup, hLS, hgreedy⟩ := hchain S.card (by omega) le_rfl
  let a : Fin S.card ↪ G :=
    ⟨fun i => L[i.1]'(by rw [hlen]; exact i.2), fun i j hij =>
      Fin.ext ((hnodup.getElem_inj_iff).mp hij)⟩
  have haS : ∀ i, a i ∈ S := fun i => hLS _ (List.getElem_mem (by rw [hlen]; exact i.2))
  have hL_eq_S : L.toFinset = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => hLS x (List.mem_toFinset.mp hx)) ?_
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  let P : ℕ → Finset G := fun t => (Finset.univ.filter (fun i : Fin S.card => i.1 < t)).image a
  let Ssum : ℕ → Finset G := fun t => (P t).subsetSum
  let R : ℕ → Finset G := fun t => (Finset.univ.filter (fun i : Fin S.card => t ≤ i.1)).image a
  let H : ℕ → AddSubgroup G := fun t => AddSubgroup.closure (R t : Set G)
  have hP_take : ∀ t, t ≤ S.card → P t = (L.take t).toFinset := by
    intro t ht
    ext y
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨i, hit, rfl⟩
      have hitake : i.1 < (L.take t).length := by simp [List.length_take, hlen, hit, i.2]
      have ha_eq : a i = (L.take t)[i.1]'hitake := by
        change L[i.1]'(by rw [hlen]; exact i.2) = (L.take t)[i.1]'hitake
        exact List.getElem_take.symm
      rw [ha_eq]
      exact List.getElem_mem hitake
    · intro hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hk_len : k < min t L.length := by simpa [List.length_take] using hk
      have hkt : k < t := lt_of_lt_of_le hk_len (min_le_left _ _)
      have hkS : k < S.card := by omega
      refine ⟨⟨k, hkS⟩, hkt, ?_⟩
      change L[k]'(by rw [hlen]; exact hkS) = (L.take t)[k]'hk
      exact List.getElem_take.symm
  have hP_sub : ∀ t, P t ⊆ S := fun t y hy => by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact haS i
  have hR_sub : ∀ t, R t ⊆ S := fun t y hy => by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact haS i
  have hPR_disj : ∀ t, Disjoint (P t) (R t) := by
    intro t
    rw [Finset.disjoint_left]
    intro y hyP hyR
    rcases Finset.mem_image.mp hyP with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hyR with ⟨j, hj, hij⟩
    have hij' : i = j := a.injective hij.symm
    subst hij'
    have hi' : i.1 < t := (Finset.mem_filter.mp hi).2
    have hj' : t ≤ i.1 := (Finset.mem_filter.mp hj).2
    omega
  have hR_eq_sdiff : ∀ t, t ≤ S.card → R t = S \ P t := by
    intro t ht
    apply Finset.Subset.antisymm
    · intro y hyR
      exact Finset.mem_sdiff.mpr ⟨hR_sub t hyR, Finset.disjoint_right.mp (hPR_disj t) hyR⟩
    · intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyP⟩
      rw [← hL_eq_S, List.mem_toFinset] at hyS
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hyS
      have hkS : k < S.card := hlen ▸ hk
      have hkt : t ≤ k := by
        by_contra hlt
        apply hyP
        exact Finset.mem_image.mpr ⟨⟨k, hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨k, hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
  have hR_card : ∀ t, t ≤ S.card → (R t).card = S.card - t := by
    intro t ht
    dsimp [R]
    rw [Finset.card_image_of_injective _ a.injective]
    have hbij : Finset.univ.filter (fun i : Fin S.card => t ≤ i.1) =
        (Finset.Ico t S.card).attach.map
          ⟨fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩, fun j₁ j₂ h => by
            ext; exact congrArg Fin.val h⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hit
        exact ⟨i.1, ⟨hit, i.2⟩, rfl⟩
      · rintro ⟨k, ⟨htk, _⟩, rfl⟩
        exact htk
    rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  let Q : Prop := ∃ t, 2 ≤ t ∧ t < S.card ∧ Nat.card (H t) < 2 * min (Ssum t).card (Ssum t)ᶜ.card
  let q : ℕ := if hQ : Q then Nat.find hQ else S.card
  have hq2 : 2 ≤ q := by
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte]
      exact (Nat.find_spec hQ).1
    · simp only [q, hQ, ↓reduceDIte]
      omega
  have hqs : q ≤ S.card := by
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte]
      exact le_of_lt (Nat.find_spec hQ).2.1
    · simp only [q, hQ, ↓reduceDIte]
      exact le_rfl
  have hq_min : ∀ t, 2 ≤ t → t < q → 2 * min (Ssum t).card (Ssum t)ᶜ.card ≤ Nat.card (H t) := by
    intro t ht htq
    by_cases hQ : Q
    · simp only [q, hQ, ↓reduceDIte] at htq
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hQ htq ⟨ht, lt_trans htq (Nat.find_spec hQ).2.1, hlt⟩
    · simp only [q, hQ, ↓reduceDIte] at htq
      by_contra hlt
      push Not at hlt
      exact hQ ⟨t, ht, htq, hlt⟩
  have hgrowth : ∀ t, 2 ≤ t → t ≤ q → olsonY S.card t ≤ ((Ssum t).card : ℝ) := by
    intro t ht htq
    induction t, ht using Nat.le_induction with
    | base =>
      have ha01_ne : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ := by
        intro h
        have := a.injective h
        simp at this
      have hP2 : P 2 = {a ⟨0, by omega⟩, a ⟨1, by omega⟩} := by
        ext y
        simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi2, rfl⟩
          have : i.1 = 0 ∨ i.1 = 1 := by omega
          rcases this with h0 | h1
          · left; exact congrArg a (Fin.ext h0)
          · right; exact congrArg a (Fin.ext h1)
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by omega⟩, by simp, rfl⟩
          · exact ⟨⟨1, by omega⟩, by simp, rfl⟩
      have hcard4 : (Ssum 2).card = 4 := by
        dsimp [Ssum]
        rw [hP2]
        exact card_subsetSum_pair_of_zeroSumFree hzsf (haS _) (haS _) ha01_ne
      simp [olsonY, hcard4]
    | succ k hk ih =>
      have hkq : k < q := by omega
      have hks : k < S.card := lt_of_lt_of_le hkq hqs
      have hPsucc : P (k + 1) = insert (a ⟨k, hks⟩) (P k) := by
        ext y
        simp only [P, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hik, rfl⟩
          by_cases hik_eq : i.1 = k
          · left; exact congrArg a (Fin.ext hik_eq)
          · right; exact ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hik, rfl⟩)
          · exact ⟨⟨k, hks⟩, Nat.lt_succ_self k, rfl⟩
          · exact ⟨i, by omega, rfl⟩
      have hnotP : a ⟨k, hks⟩ ∉ P k := by
        intro h
        rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
        have hval : i.1 = k := congrArg Fin.val (a.injective heq)
        have hi' : i.1 < k := (Finset.mem_filter.mp hi).2
        omega
      have hSsum_succ :
          (Ssum (k + 1)).card = (Ssum k).card + boundaryCard (Ssum k) (a ⟨k, hks⟩) := by
        dsimp [Ssum]
        rw [hPsucc]
        exact (subsetSum_insert_of_notMem hnotP).2
      have hRne : (R k).Nonempty := by
        rw [← Finset.card_pos, hR_card k (le_of_lt hks)]
        omega
      have hSsum_ne : (Ssum k).Nonempty := Finset.subsetSum_nonempty
      have hSsum_compl := subsetSum_ne_univ_and_card_le_compl hzsf (hP_sub k) (hR_sub k)
        (hPR_disj k) hRne
      have h0R : (0 : G) ∉ R k := by
        intro h0
        have h0S := hR_sub k h0
        have := hzsf {0} (Finset.singleton_subset_iff.mpr h0S) (Finset.singleton_nonempty 0)
        simp at this
      have hH_ge := hq_min k hk hkq
      obtain ⟨x, hxR, hx_bd⟩ := exists_boundaryCard_ge (Ssum k) (R k) hSsum_ne hSsum_compl.1 h0R hH_ge
      have hx_greedy : boundaryCard (Ssum k) x ≤ boundaryCard (Ssum k) (a ⟨k, hks⟩) := by
        have hx' : x ∈ S \ (L.take k).toFinset := by
          rw [← hP_take k (le_of_lt hks), ← hR_eq_sdiff k (le_of_lt hks)]
          exact hxR
        have hSsum_take : Ssum k = (L.take k).toFinset.subsetSum := by
          dsimp [Ssum]
          rw [hP_take k (le_of_lt hks)]
        rw [hSsum_take]
        exact hgreedy k hk hks (by rw [hlen]; exact hks) x hx'
      have hbd_le : (boundaryCard (Ssum k) x : ℝ) ≤ (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) :=
        Nat.cast_le.mpr hx_greedy
      have hRk_cast : ((R k).card : ℝ) = (S.card : ℝ) - (k : ℝ) := by
        rw [hR_card k (le_of_lt hks), Nat.cast_sub (le_of_lt hks)]
      have hcompl_le : ((R k).card : ℝ) ≤ ((Ssum k)ᶜ.card : ℝ) := Nat.cast_le.mpr hSsum_compl.2
      have hstep_min :
          min ((((Ssum k).card : ℝ) + 1) / 2) (((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) ≤
            min ((min ((Ssum k).card : ℝ) ((Ssum k)ᶜ.card : ℝ) + 1) / 2)
              ((((R k).card : ℝ) + 2) / 4) := by
        have hRk_eq : (((R k).card : ℝ) + 2) / 4 = ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4 := by
          rw [hRk_cast]
          ring
        rw [hRk_eq]
        by_cases hle : (Ssum k).card ≤ (Ssum k)ᶜ.card
        · have hmin_eq : min ((Ssum k).card : ℝ) ((Ssum k)ᶜ.card : ℝ) = ((Ssum k).card : ℝ) :=
            min_eq_left (Nat.cast_le.mpr hle)
          rw [hmin_eq]
        · have hle' : (Ssum k)ᶜ.card ≤ (Ssum k).card := Nat.le_of_not_ge hle
          have hmin_eq : min ((Ssum k).card : ℝ) ((Ssum k)ᶜ.card : ℝ) = ((Ssum k)ᶜ.card : ℝ) :=
            min_eq_right (Nat.cast_le.mpr hle')
          rw [hmin_eq]
          have hright : ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4 ≤ (((Ssum k)ᶜ.card : ℝ) + 1) / 2 := by
            linarith
          rw [min_eq_right hright]
          exact min_le_right _ _
      have hmin_final :
          min ((((Ssum k).card : ℝ) + 1) / 2) (((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) ≤
            (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) :=
        le_trans hstep_min (le_trans hx_bd hbd_le)
      have hih := ih (Nat.le_of_succ_le htq)
      have hmono := olsonY_step_mono (c := ((S.card : ℝ) - (k + 1 : ℝ) + 3) / 4) hih
      rw [olsonY_succ S.card k hk]
      have hcard_cast : ((Ssum (k + 1)).card : ℝ) =
          ((Ssum k).card : ℝ) + (boundaryCard (Ssum k) (a ⟨k, hks⟩) : ℝ) := by
        exact_mod_cast hSsum_succ
      linarith
  obtain ⟨Δ, hΔ_lt, hΔ_bound⟩ := olsonY_lower_bound hs
  refine ⟨a, q, Δ, haS, hq2, hqs, hΔ_lt, ?_, ?_⟩
  · intro t ht htq
    exact le_trans (hΔ_bound t ht (le_trans htq hqs)) (hgrowth t ht htq)
  · intro hq_lt
    have hQ : Q := by
      by_contra hnQ
      simp only [q, hnQ, ↓reduceDIte] at hq_lt
      exact lt_irrefl S.card hq_lt
    have hq_spec := Nat.find_spec hQ
    have hq_eq : q = Nat.find hQ := by simp only [q, hQ, ↓reduceDIte]
    rw [← hq_eq] at hq_spec
    have hH_lt : Nat.card (H q) < 2 * min (Ssum q).card (Ssum q)ᶜ.card := hq_spec.2.2
    have hcompl : (Ssum q).card + (Ssum q)ᶜ.card = Fintype.card G := Finset.card_add_card_compl _
    have hlt_G : Nat.card (H q) < Fintype.card G := by
      have : 2 * min (Ssum q).card (Ssum q)ᶜ.card ≤ (Ssum q).card + (Ssum q)ᶜ.card := by omega
      omega
    refine ⟨?_, hH_lt⟩
    intro htop
    change H q = ⊤ at htop
    have htop_card : Nat.card (H q) = Fintype.card G := by
      rw [htop, AddSubgroup.card_top, Nat.card_eq_fintype_card]
    omega

/- ### Section 4: Olson's quadratic bound and Erdős 131 (`elrss`) -/

/-- Subset sums of a disjoint union equal the pointwise sum of the subset sums, and when the
union is zero-sum-free, `0` has the unique representation `0 + 0` in `A.subsetSum + B.subsetSum`. -/
lemma subsetSum_union_and_unique_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hdisj : Disjoint A B) (hzsf : IsZeroSumFree (A ∪ B)) :
    (A ∪ B).subsetSum = A.subsetSum + B.subsetSum ∧
      ∀ a ∈ A.subsetSum, ∀ b ∈ B.subsetSum, a + b = 0 → a = 0 ∧ b = 0 := by
  sorry

/-- **Olson's quadratic subset-sum bound** (Olson 1975, Thm 3.2, zero-sum-free form):
for every nonempty zero-sum-free subset `S` of a finite abelian group `G`,
`|S.subsetSum| > 1 + |S|^2 / 9`. -/
lemma card_subsetSum_gt_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (hzsf : IsZeroSumFree S) (hS : 1 ≤ S.card) :
    (1 : ℝ) + (S.card : ℝ) ^ 2 / 9 < (S.subsetSum.card : ℝ) := by
  sorry

/-- **Olson's zero-sum-free cardinality bound** (Olson 1975, Corollary 3.2.1):
every zero-sum-free subset `S` of a finite abelian group `G` satisfies `|S| < 3 * √|G|`. -/
lemma card_lt_three_mul_sqrt_of_zeroSumFree {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {S : Finset G} (hzsf : IsZeroSumFree S) :
    (S.card : ℝ) < 3 * Real.sqrt (Fintype.card G) := by
  sorry

/-- Every non-dividing subset `A ⊆ {1, ..., N}` satisfies `|A| < 3 * √N + 1`. -/
lemma card_lt_three_mul_sqrt_add_one_of_nonDividing (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hnd : Erdos131.NonDividing A) :
    (A.card : ℝ) < 3 * Real.sqrt N + 1 := by
  sorry

/-- **Erdős Problem 131 (`elrss`)**: Erdős, Lev, Rauzy, Sándor, and Sárközy (1999) proved
`F(N) < 3 * √N + 1` for all `N : ℕ`. -/
theorem erdos_131_variants_elrss (N : ℕ) : (Erdos131.F N : ℝ) < 3 * Real.sqrt N + 1 := by
  obtain ⟨A, hA, hnd, hcard⟩ := Erdos131.exists_card_eq_F N
  rw [← hcard]
  exact card_lt_three_mul_sqrt_add_one_of_nonDividing N A hA hnd

end Erdos131Elrss
