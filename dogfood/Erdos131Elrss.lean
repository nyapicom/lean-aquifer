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

/-- Complement symmetry of boundary size: `|(Bᶜ + g) \ Bᶜ| = |(B + g) \ B|` in any finite
additive group. -/
lemma boundaryCard_compl {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (B : Finset G) (g : G) :
    boundaryCard Bᶜ g = boundaryCard B g := by
  sorry

/-- Subadditivity of boundary size: `λ_B(x + y) ≤ λ_B(x) + λ_B(y)`. -/
lemma boundaryCard_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (x y : G) :
    boundaryCard B (x + y) ≤ boundaryCard B x + boundaryCard B y := by
  sorry

/-- Erdős–Heilbronn double-counting lower bound (Olson 1975, eq. (32)): for any finite set `B`
and any `C` of cardinality `2 * |B| - 1` not containing `0`, `∑_{c ∈ C} λ_B(c) ≥ |B|^2`. -/
lemma sum_boundaryCard_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B C : Finset G) (h0 : (0 : G) ∉ C) (hC : C.card = 2 * B.card - 1) :
    B.card ^ 2 ≤ ∑ c ∈ C, boundaryCard B c := by
  sorry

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
  sorry

/- ### Section 3: Olson's recursion and greedy subset-sum growth (Olson Thm 3.1) -/

/-- The one-step map `x ↦ x + min((x + 1)/2, c)` of Olson's recursion is monotone in `x`. -/
lemma olsonY_step_mono {x y c : ℝ} (hxy : x ≤ y) :
    x + min ((x + 1) / 2) c ≤ y + min ((y + 1) / 2) c := by
  sorry

/-- **Closed-form lower bound for Olson's recursion** (Olson 1975, eq. (11)): for every `s ≥ 3`,
there exists `Δ < s^2 / 72` such that for all `2 ≤ t ≤ s`,
`olsonY s t ≥ 4 + [(s - 2)(s + 3) - (s - t)(s - t + 5)] / 8 - Δ`. -/
lemma olsonY_lower_bound {s : ℕ} (hs : 3 ≤ s) :
    ∃ Δ : ℝ, Δ < (s : ℝ) ^ 2 / 72 ∧
      ∀ t : ℕ, 2 ≤ t → t ≤ s →
        4 + (((s : ℝ) - 2) * ((s : ℝ) + 3) - ((s : ℝ) - t) * ((s : ℝ) - t + 5)) / 8 - Δ ≤
          olsonY s t := by
  sorry

/-- Pigeonhole full-coverage lemma: if `|B| + |C| > |G|` for subsets `B, C` of a finite
additive group `G`, then `B + C = Finset.univ`. -/
lemma add_eq_univ_of_card_lt_add {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B C : Finset G} (h : Fintype.card G < B.card + C.card) :
    B + C = Finset.univ := by
  sorry

/-- **Olson's greedy subset-sum growth theorem** (Olson 1975, Thm 3.1, zero-sum-free form):
for a zero-sum-free generating set `S` of a finite abelian group `G` with `|S| = s ≥ 3`, there
is an ordering `a : Fin s ↪ G` of `S`, an index `2 ≤ q ≤ s`, and `Δ < s^2 / 72` such that
`|Σ(a_0, ..., a_{t-1})| ≥ 4 + [(s - 2)(s + 3) - (s - t)(s - t + 5)] / 8 - Δ` for all
`2 ≤ t ≤ q`, and if `q < s` then `H = ⟨a_q, ..., a_{s-1}⟩` is a proper subgroup of `G` with
`|H| < 2 * min(|Σ(a_0, ..., a_{q-1})|, |Σ(a_0, ..., a_{q-1})ᶜ|)`. -/
lemma olson_greedy_growth {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (hs : 3 ≤ S.card) (hgen : AddSubgroup.closure (S : Set G) = ⊤)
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
  sorry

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
