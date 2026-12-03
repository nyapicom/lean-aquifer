/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.bnss23`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-bnss23.md).

次: Work 節 3（`lemma43`、論文 §4。方針はこのコメントの (4.3)）。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree

/-
Proof sketch (Bucić–Nguyen–Scott–Seymour, "Induced subgraph density. I. A loglog step towards
Erdős–Hajnal", arXiv:2301.10147v3; numbers below are the paper's). Everything happens inside a
fixed ambient graph `G` on `V` and finite sets `S ⊆ V` (as in `Erdos61EH.lean`).
`ind H G S` = number of embeddings `f : α ↪ V` into `S` with `H = G.comap f` (induced copies).
`SparseTo G x A B`: every vertex of `A` has `≤ x |B|` neighbours in `B` (paper: "A is x-sparse to
B"; for `Gᶜ` this counts non-neighbours, as `A`, `B` are disjoint where it is used).

(4.1) `exists_half_sparseTo`: `cross G A B ≤ c|A||B|` ⇒ some `A' ⊆ A`, `|A'| ≥ |A|/2`, is
    `2c`-sparse to `B` (Markov on degrees).
(4.2) `ind_ge_of_blowup`: a `(t, 1/k)`-blowup of `H` (`k = |H|`; disjoint `A_i` of size `t`, pairs
    `1/k`-sparse in `G` for non-edges and in `Gᶜ` for edges of `H`) gives `ind ≥ (t/k)^k`. Pick
    vertices one part at a time; each chosen vertex rules out `≤ t/k` of every later part.
(2.4) `thm24`: `H`, `g`, `H' = H - g`, `a = b + (1 + c)k`, `A, B` disjoint, every vertex of `A`
    has `≥ x|B|` non-neighbours in `B`. Then (i) some `B' ⊆ B`, `|B'| ≥ x|B|`, has few copies of
    `H'`; or (ii) `ind H ≥ x^a |A||B|^(k-1)` (with `g ↦ A`, rest `↦ B`); or (iii) `A' ⊆ A`,
    `B' ⊆ B` with `|A'| ≥ x^a|A|`, `|B'| ≥ x^a|B|`, `cross ≤ 2x^c|A'||B'|`. Proof (paper §3):
    list the neighbours `h_1..h_d` of `g` in `H`; `H_t` = `H` with `g` joined only to `h_1..h_t`;
    `τ_t` = copies of `H_t` with `g ↦ A`, rest `↦ B`. Not (i) ⇒ `τ_0 ≥ x^(b+k-1)|A||B|^(k-1)`
    (non-neighbourhood of each `a ∈ A`). Not (ii) ⇒ some `t` with `τ_t < x^c τ_{t-1}`. For each
    embedding `ψ` of `H - {g, h_t}` into `B`: `U(ψ) ⊆ A` (correct pattern as `g` of `H_{t-1}`),
    `V(ψ) ⊆ B` (correct pattern as `h_t`). Non-adjacent pairs of `U(ψ) × V(ψ)` are copies of
    `H_{t-1}`, adjacent pairs copies of `H_t`. Averaging over `ψ` with
    `|U||V| ≥ τ_{t-1}/(2|B|^(k-2))` gives `ψ` with `cross ≤ 2x^c|U||V|`: (iii).
(4.3) `lemma43`: constants `β, γ` (from `a₀`); for `0 < x ≤ 1/(8k)`: (1) `A ⊆ S`,
    `|A| ≥ x^β|S|`, few copies of `H - g` in `A`; or (2) `ind H ≥ x^γ |S|^k`; or (3) disjoint
    `A, B ⊆ S`, `|A| ≥ x^β|S|`, `|B| ≥ |S|/(2k)`, `B` `x`-sparse to `A` in `G` or `Gᶜ`.
    Proof (paper §4): `r_k = 0`, `r_i = a₀ + 2k + 1 + (k+1) r_{i+1}`, `β = r_1 + 3`,
    `γ = 2 r_1 + βk`, `t = ⌊x^(β-1)|S|⌋`, `t_i = x^(-r_i) t`, `q_i = x^(r_i)/k`. Take `J ⊊ H`
    induced, maximal with a `(t_|J|, q_|J|)`-blowup (`J = H` is excluded by 4.2 and not (2)).
    Pick `h ∉ J`. If many vertices outside the blowup have the wrong pattern to some `A_j`
    (`≤ x|A_j|` (non-)neighbours): (3). Otherwise apply 2.4 to `(Y, A_j)` for each `j` in turn
    (shrinking `Y` by `s = x^(r_k - r_{k+1})` each time; (i) of 2.4 gives (1), (ii) gives (2),
    (iii) and 4.1 give `C_j ⊆ A_j` and `X ⊆ Y`), and get a blowup of `J + h`: contradiction.
    (The paper first reduces to `1/x` an integer; use floors/ceilings instead if easier.)
(4.4) `thm44`: induction on `|H|`. Constants `k₁ = γ + 2dk`, `k₂ = k₂' + β + 2d`,
    `d = ⌈log (2k)⌉` (natural log here), `β, γ` from 4.3 with `a₀ = k₁'` of `H - g`. Take a
    restricted blockade `B_1..B_m` with `m` maximal, `|B_i| ≥ x^k₂|S|` (`i < m`),
    `|B_m| ≥ (2k)^(1-m)|S|`. If `m - 1 < 2 log(1/x)`, apply 4.3 to `B_m`: (2) is excluded by the
    hypothesis, (3) by maximality (split `B_m` into `A, B`), so (1): the induction hypothesis in
    `A` gives a restricted blockade, appended after `B_1..B_{m-1}`.
(5.1) `divisive`: from 4.4, for `H`-free `S`: a blockade of length `≥ log(1/x)` and width
    `⌊x^d|S|⌋`, sparse in `G` or in `Gᶜ` (keep the indices of the majority side of 4.4).
(5.2) `dp_step` (paper's claim (1) in 5.2), `dp_iter`, `thm52`: `DP m ε₁ ε₂ β` = every `H`-free
    `F` with `|F| ≥ m` has `T ⊆ F`, `|T| ≥ β|F|`, sparse (`ε₁`) in `G` or (`ε₂`) in `Gᶜ`.
    Step: blockade of length `L` with `p ≤ zL`, `2x ≤ (1-z)ε_i`, width `≥ 2η|F|`; build
    `C_L, …, C_1` backwards: `B_i' ⊆ B_i` (`≥ |B_i|/2`, `2x`-sparse to the union `D_i` of later
    `C`'s, by 4.1), `C_i ⊆ B_i'` from `DP (ηm) (pε₁) ε₂ γ₁` (if `Gᶜ`-sparse: done), trimmed to
    `⌈ηγ₁|F|⌉` (memo `exists_subset_card_eq_sparse`). `T = ⋃ C_i` is `ε₁`-sparse.
    Iterate `t` times with `p^t ε² ≥ 1` (`dp_one` at the bottom). Parameters: `z = 1/2`,
    `x = ε/4`, `L = ⌈log(4/ε)⌉₊`, `p = L/2`, `η = x^d/4`; `δ = x^d η^t / 2`.
(5.3) `final_bound`, `bnss23`: `ε = exp(-D √(log n log log n))` with `D² ≈ 1/(8C)`: `δ ≥ n^(-1/2)`,
    then the Turán-type memo `exists_indep_min_of_sparse` gives a clique or an independent set of
    size `≥ min(√n/4, 1/(8ε)) ≥ exp(c √(log n log log n))`.
-/

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61BNSSDogfood

open AquiferMemo

universe u

/-! ### Definitions -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- Induced copies of `H` in `G` inside `S` (counted as embeddings). -/
noncomputable def ind (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (univ.filter fun f : α ↪ V => (∀ a, f a ∈ S) ∧ H = G.comap f).card

/-- Every vertex of `A` has at most `x |B|` neighbours in `B` (paper: `A` is `x`-sparse to `B`). -/
def SparseTo (G : SimpleGraph V) (x : ℝ) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ x * B.card

/-- Ordered pairs `(a, b) ∈ A × B` with `a ~ b`. -/
noncomputable def cross (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card

/-- `H` with the vertex `g` deleted. -/
abbrev del (H : SimpleGraph α) (g : α) : SimpleGraph {a // a ≠ g} :=
  H.comap (Function.Embedding.subtype _)

/-- A `(t, q)`-blowup of `H[I]` in `S`: disjoint parts `A i` (`i ∈ I`) of size `t`; parts of
non-adjacent vertices are `q`-sparse in `G`, parts of adjacent vertices `q`-sparse in `Gᶜ`. -/
def IsBlowup (H : SimpleGraph α) (G : SimpleGraph V) (I : Finset α) (t : ℕ) (q : ℝ)
    (A : α → Finset V) (S : Finset V) : Prop :=
  (∀ i ∈ I, A i ⊆ S ∧ (A i).card = t) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) ∧
    (H.Adj i j → SparseTo Gᶜ q (A i) (A j)) ∧ (¬ H.Adj i j → SparseTo G q (A i) (A j))

/-- A blockade of length `L` and width `w` in `S`: disjoint blocks, later blocks `x`-sparse to
earlier ones. -/
def IsBlockade (G : SimpleGraph V) (x : ℝ) (L w : ℕ) (B : ℕ → Finset V) (S : Finset V) : Prop :=
  (∀ i < L, B i ⊆ S ∧ w ≤ (B i).card) ∧
  ∀ i j, i < j → j < L → Disjoint (B i) (B j) ∧ SparseTo G x (B j) (B i)

/-- An `x`-restricted blockade: for each `i`, the later blocks are `x`-sparse to `B i` in `G` or
all of them in `Gᶜ`. -/
def IsRestrictedBlockade (G : SimpleGraph V) (x : ℝ) (L w : ℕ) (B : ℕ → Finset V)
    (S : Finset V) : Prop :=
  (∀ i < L, B i ⊆ S ∧ w ≤ (B i).card) ∧
  (∀ i j, i < j → j < L → Disjoint (B i) (B j)) ∧
  ∀ i < L, (∀ j, i < j → j < L → SparseTo G x (B j) (B i)) ∨
    (∀ j, i < j → j < L → SparseTo Gᶜ x (B j) (B i))

/-- Every `H`-free `F` with `|F| ≥ m` has a subset of relative size `β` that is sparse in `G`
(density `ε₁`) or in `Gᶜ` (density `ε₂`). -/
def DP (H : SimpleGraph α) (G : SimpleGraph V) (m ε₁ ε₂ β : ℝ) : Prop :=
  ∀ F : Finset V, m ≤ F.card → FreeOn H G F →
    ∃ T ⊆ F, β * F.card ≤ T.card ∧ (Sparse G ε₁ T ∨ Sparse Gᶜ ε₂ T)

end Defs

/-- `H`-free sets have blockades of length `log (1/x)` and width `⌊x^d |S|⌋` (paper 5.1). -/
def Divisive {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (d : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W) (x : ℝ),
    0 < x → x ≤ 1 / (8 * Fintype.card α) → S.Nonempty → FreeOn H G S →
    ∃ L : ℕ, Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
      IsBlockade G x L ⌊x ^ d * S.card⌋₊ B S ∨ IsBlockade Gᶜ x L ⌊x ^ d * S.card⌋₊ B S

/-! ### Section 1: basics (4.1, 4.2) -/

section Basics

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

theorem ind_mono (H : SimpleGraph α) (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    ind H G S ≤ ind H G T := by
  unfold ind
  refine card_le_card fun f hf => ?_
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact ⟨fun a => h (hf.1 a), hf.2⟩

theorem freeOn_iff_ind_eq_zero (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) :
    FreeOn H G S ↔ ind H G S = 0 := by
  simp [FreeOn, ind, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `cross G A B` as the sum over `a ∈ A` of the number of neighbours of `a` in `B`. -/
theorem cross_eq_sum (G : SimpleGraph V) (A B : Finset V) :
    cross G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  unfold cross
  rw [Finset.card_filter, Finset.sum_product]
  exact sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

theorem cross_le_of_sparseTo {G : SimpleGraph V} {x : ℝ} {A B : Finset V}
    (h : SparseTo G x A B) : (cross G A B : ℝ) ≤ x * A.card * B.card := by
  rw [cross_eq_sum, Nat.cast_sum]
  calc ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ∑ _a ∈ A, x * B.card := sum_le_sum h
    _ = x * A.card * B.card := by rw [sum_const, nsmul_eq_mul]; ring

theorem cross_comm (G : SimpleGraph V) (A B : Finset V) : cross G A B = cross G B A := by
  unfold cross
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _; rfl
  · intro p _; rfl

/-- (4.1) Markov on degrees. -/
theorem exists_half_sparseTo (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (A B : Finset V)
    (h : (cross G A B : ℝ) ≤ c * A.card * B.card) :
    ∃ A' ⊆ A, (A.card : ℝ) ≤ 2 * A'.card ∧ SparseTo G (2 * c) A' B := by
  set P : V → Prop := fun a => ((B.filter (G.Adj a)).card : ℝ) ≤ 2 * c * B.card
  refine ⟨A.filter P, filter_subset _ _, ?_, fun a ha => (mem_filter.mp ha).2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) P
  have hA : (A.card : ℝ) = (A.filter P).card + (A.filter fun a => ¬ P a).card := by
    exact_mod_cast hsplit.symm
  rcases (A.filter fun a => ¬ P a).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero] at hA
    have : (0 : ℝ) ≤ (A.filter P).card := Nat.cast_nonneg _
    linarith
  have hcross : (cross G A B : ℝ) = ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) := by
    rw [cross_eq_sum, Nat.cast_sum]
  have h2 : ∑ a ∈ A.filter (fun a => ¬ P a), ((B.filter (G.Adj a)).card : ℝ) ≤
      ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h3 : ∑ _a ∈ A.filter (fun a => ¬ P a), (2 * c * B.card) <
      ∑ a ∈ A.filter (fun a => ¬ P a), ((B.filter (G.Adj a)).card : ℝ) :=
    sum_lt_sum_of_nonempty hne (fun a ha => lt_of_not_ge (mem_filter.mp ha).2)
  rw [sum_const, nsmul_eq_mul] at h3
  set m : ℝ := ((A.filter fun a => ¬ P a).card : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hX : 0 < c * B.card := by
    rcases (mul_nonneg hc hB).lt_or_eq with hX | hX
    · exact hX
    · have e : c * A.card * B.card = A.card * (c * B.card) := by ring
      rw [e, ← hX, mul_zero] at h
      have e2 : m * (2 * c * B.card) = 2 * m * (c * B.card) := by ring
      rw [e2, ← hX, mul_zero] at h3
      linarith
  have key : m * 2 * (c * B.card) < A.card * (c * B.card) := by nlinarith
  have := lt_of_mul_lt_mul_right key hX.le
  linarith

/-- In a `(t, 1/k)`-blowup, a partial choice `g` on `I` (`|I| < k`, `j ∉ I`) has at least `t/k`
extensions into `A j` with the right adjacencies to every chosen vertex. -/
theorem card_ext_ge {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) {I : Finset α} {j : α}
    (hj : j ∉ I) (g : (a : α) → a ∈ I → V) (hg : ∀ i (hi : i ∈ I), g i hi ∈ A i)
    (hk : I.card + 1 ≤ Fintype.card α) :
    (t : ℝ) / Fintype.card α ≤
      ((A j).filter fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)).card := by
  set k := Fintype.card α
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcard : (A j).card = t := (hA.1 j (mem_univ _)).2
  have hsub : (A j).filter (fun v => ¬ ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)) ⊆
      I.attach.biUnion fun i => (A j).filter fun v => ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j) := by
    intro v hv
    simp only [mem_filter, not_forall] at hv
    obtain ⟨hvA, i, hi, hne⟩ := hv
    exact mem_biUnion.mpr ⟨⟨i, hi⟩, mem_attach _ _, mem_filter.mpr ⟨hvA, hne⟩⟩
  have hbad : ∀ i ∈ I.attach,
      (((A j).filter fun v => ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) ≤ 1 / k * t := by
    rintro ⟨i, hi⟩ -
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨hdisj, hadj, hnadj⟩ := hA.2 i (mem_univ _) j (mem_univ _) hij
    have hne : ∀ v ∈ A j, g i hi ≠ v := fun v hv h =>
      Finset.disjoint_left.mp hdisj (hg i hi) (h ▸ hv)
    by_cases hH : H.Adj i j
    · have := hadj hH (g i hi) (hg i hi)
      rw [hcard] at this
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) this
      intro v hv
      simp only [mem_filter, hH, iff_true] at hv ⊢
      exact ⟨hv.1, (compl_adj G _ _).mpr ⟨hne v hv.1, hv.2⟩⟩
    · have := hnadj hH (g i hi) (hg i hi)
      rw [hcard] at this
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) this
      intro v hv
      simp only [mem_filter, hH, iff_false, not_not] at hv ⊢
      exact hv
  have hsplit := Finset.card_filter_add_card_filter_not (s := A j)
    (fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j))
  have hbadsum : (((A j).filter (fun v => ¬ ∀ i (hi : i ∈ I),
      (G.Adj (g i hi) v ↔ H.Adj i j))).card : ℝ) ≤ I.card * (1 / k * t) := by
    calc _ ≤ ((I.attach.biUnion fun i => (A j).filter fun v =>
          ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ i ∈ I.attach, (((A j).filter fun v =>
          ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ I.attach, 1 / k * (t : ℝ) := sum_le_sum hbad
      _ = I.card * (1 / k * t) := by rw [sum_const, card_attach, nsmul_eq_mul]
  have ht := congrArg (Nat.cast (R := ℝ)) hsplit
  push_cast at ht
  rw [hcard] at ht
  have hIk : (I.card : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((I.card + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at this; linarith
  have h1 : (I.card : ℝ) * (1 / k * t) ≤ ((k : ℝ) - 1) * (1 / k * t) :=
    mul_le_mul_of_nonneg_right hIk (by positivity)
  have h2 : ((k : ℝ) - 1) * (1 / k * t) = t - t / k := by field_simp
  linarith

/-- Partial choices on `I` with the right adjacencies: at least `(t/k)^|I|` of them. -/
theorem card_good_ge {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) (I : Finset α)
    (hI : I.card ≤ Fintype.card α) :
    ((t : ℝ) / Fintype.card α) ^ I.card ≤ ((I.pi A).filter fun f =>
      ∀ a (ha : a ∈ I) b (hb : b ∈ I), a ≠ b → (G.Adj (f a ha) (f b hb) ↔ H.Adj a b)).card := by
  induction I using Finset.induction_on with
  | empty => simp [Finset.pi_empty]
  | insert j I hj ih =>
    rw [card_insert_of_notMem hj] at hI ⊢
    set GoodI := (I.pi A).filter fun f =>
      ∀ a (ha : a ∈ I) b (hb : b ∈ I), a ≠ b → (G.Adj (f a ha) (f b hb) ↔ H.Adj a b)
    set Ext : ((a : α) → a ∈ I → V) → Finset V := fun g =>
      (A j).filter fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)
    set F : (Σ _ : ((a : α) → a ∈ I → V), V) → ((a : α) → a ∈ insert j I → V) :=
      fun p => Pi.cons I j p.2 p.1
    have hne : ∀ a ∈ I, j ≠ a := fun a ha h => hj (h ▸ ha)
    have hsub : (GoodI.sigma Ext).image F ⊆ ((insert j I).pi A).filter fun f =>
        ∀ a (ha : a ∈ insert j I) b (hb : b ∈ insert j I), a ≠ b →
          (G.Adj (f a ha) (f b hb) ↔ H.Adj a b) := by
      intro f hf
      obtain ⟨⟨g, v⟩, hp, rfl⟩ := mem_image.mp hf
      simp only [mem_sigma, GoodI, Ext, mem_filter, Finset.mem_pi] at hp
      obtain ⟨⟨hgA, hgood⟩, hvA, hv⟩ := hp
      simp only [mem_filter, Finset.mem_pi, F]
      constructor
      · intro a ha
        by_cases haj : a = j
        · subst haj; rw [Pi.cons_same]; exact hvA
        · rw [Pi.cons_ne (Ne.symm haj)]; exact hgA _ _
      · intro a ha b hb hab
        by_cases haj : a = j
        · subst haj
          have hbI : b ∈ I := (mem_insert.mp hb).resolve_left (Ne.symm hab)
          rw [Pi.cons_same, Pi.cons_ne hab, G.adj_comm, H.adj_comm]
          exact hv b hbI
        · have haI : a ∈ I := (mem_insert.mp ha).resolve_left haj
          rw [Pi.cons_ne (Ne.symm haj)]
          by_cases hbj : b = j
          · subst hbj; rw [Pi.cons_same]; exact hv a haI
          · have hbI : b ∈ I := (mem_insert.mp hb).resolve_left hbj
            rw [Pi.cons_ne (Ne.symm hbj)]
            exact hgood a haI b hbI hab
    have hinj : Set.InjOn F (GoodI.sigma Ext : Set _) := by
      rintro ⟨g, v⟩ - ⟨g', v'⟩ - h
      have hv : v = v' := by
        have := congr_fun (congr_fun h j) (mem_insert_self j I)
        simpa [F, Pi.cons_same] using this
      subst hv
      have hg : g = g' := Pi.cons_injective hj h
      subst hg; rfl
    have hgk : ∀ g ∈ GoodI, (t : ℝ) / Fintype.card α ≤ (Ext g).card := by
      intro g hg
      simp only [GoodI, mem_filter, Finset.mem_pi] at hg
      exact card_ext_ge hA hj g hg.1 hI
    calc ((t : ℝ) / Fintype.card α) ^ (I.card + 1)
        = ((t : ℝ) / Fintype.card α) ^ I.card * ((t : ℝ) / Fintype.card α) := pow_succ _ _
      _ ≤ GoodI.card * ((t : ℝ) / Fintype.card α) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = ∑ _g ∈ GoodI, ((t : ℝ) / Fintype.card α) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ GoodI, ((Ext g).card : ℝ) := sum_le_sum hgk
      _ = ((GoodI.sigma Ext).card : ℝ) := by rw [card_sigma]; push_cast; rfl
      _ = (((GoodI.sigma Ext).image F).card : ℝ) := by rw [card_image_of_injOn hinj]
      _ ≤ _ := by exact_mod_cast card_le_card hsub

/-- A full choice with the right adjacencies is an induced copy: `ind` is at least their number. -/
theorem card_good_le_ind {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} {q : ℝ} (hA : IsBlowup H G univ t q A S) :
    ((univ.pi A).filter fun f => ∀ i (hi : i ∈ (univ : Finset α)) j (hj : j ∈ (univ : Finset α)),
      i ≠ j → (G.Adj (f i hi) (f j hj) ↔ H.Adj i j)).card ≤ ind H G S := by
  set Good := (univ.pi A).filter fun f => ∀ i (hi : i ∈ (univ : Finset α)) j
    (hj : j ∈ (univ : Finset α)), i ≠ j → (G.Adj (f i hi) (f j hj) ↔ H.Adj i j)
  have hinj : ∀ f ∈ Good, Function.Injective (fun a => f a (mem_univ a)) := by
    intro f hf a b hab
    by_contra hne
    simp only [Good, mem_filter, Finset.mem_pi] at hf
    have hab' : f a (mem_univ a) = f b (mem_univ b) := hab
    have h1 := hf.1
    exact Finset.disjoint_left.mp (hA.2 a (mem_univ _) b (mem_univ _) hne).1
      (h1 a (mem_univ a)) (hab' ▸ h1 b (mem_univ b))
  rcases Good.eq_empty_or_nonempty with he | ⟨f0, hf0⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  let E : ((a : α) → a ∈ (univ : Finset α) → V) → (α ↪ V) := fun f =>
    if h : Function.Injective (fun a => f a (mem_univ a)) then ⟨_, h⟩ else ⟨_, hinj f0 hf0⟩
  unfold ind
  refine card_le_card_of_injOn E ?_ ?_
  · intro f hf
    have hf' := hf
    simp only [Good, coe_filter, Finset.mem_pi, Set.mem_setOf_eq] at hf'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, E, dif_pos (hinj f hf)]
    refine ⟨fun a => (hA.1 a (mem_univ a)).1 (hf'.1 a (mem_univ a)), ?_⟩
    ext a b
    simp only [comap_adj, Function.Embedding.coeFn_mk]
    by_cases hab : a = b
    · subst hab; simp
    · exact (hf'.2 a (mem_univ a) b (mem_univ b) hab).symm
  · intro f hf f' hf' h
    simp only [E, dif_pos (hinj f hf), dif_pos (hinj f' hf')] at h
    funext a ha
    exact congr_fun (congr_arg DFunLike.coe h) a

/-- (4.2) A `(t, 1/k)`-blowup of `H` gives `(t/k)^k` induced copies. -/
theorem ind_ge_of_blowup (H : SimpleGraph α) (G : SimpleGraph V) (t : ℕ) (A : α → Finset V)
    (S : Finset V) (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) :
    ((t : ℝ) / Fintype.card α) ^ Fintype.card α ≤ ind H G S := by
  have h := card_good_ge hA univ (by rw [card_univ])
  rw [card_univ] at h
  exact h.trans (by exact_mod_cast card_good_le_ind hA)

theorem IsBlockade.take {G : SimpleGraph V} {x : ℝ} {L L' w : ℕ} {B : ℕ → Finset V}
    {S : Finset V} (h : IsBlockade G x L w B S) (hL : L' ≤ L) : IsBlockade G x L' w B S :=
  ⟨fun i hi => h.1 i (by omega), fun i j hij hj => h.2 i j hij (by omega)⟩

end Basics

/-! ### Section 2: (2.4) the counting lemma -/

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- `H` with the edges `g j`, `j ∉ T`, removed (paper: `H_t` for `T = {h_1, …, h_t}`). -/
def HT (H : SimpleGraph α) (g : α) (T : Finset α) : SimpleGraph α where
  Adj a b := H.Adj a b ∧ (a = g → b ∈ T) ∧ (b = g → a ∈ T)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩

theorem HT_adj_of_ne {H : SimpleGraph α} {g : α} {T : Finset α} {a b : α} (ha : a ≠ g)
    (hb : b ≠ g) : (HT H g T).Adj a b ↔ H.Adj a b := by
  simp [HT, ha, hb]

theorem HT_adj_left {H : SimpleGraph α} {g : α} {T : Finset α} {b : α} :
    (HT H g T).Adj g b ↔ H.Adj g b ∧ b ∈ T := by
  simp only [HT]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun _ => h2, fun hb => ?_⟩
    subst hb; exact absurd h1 (H.irrefl)

theorem HT_neighborFinset (H : SimpleGraph α) (g : α) : HT H g (H.neighborFinset g) = H := by
  ext a b
  simp only [HT, mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun ha => ?_, fun hb => ?_⟩
    · subst ha; exact h
    · subst hb; exact h.symm

/-- Copies of `HT H g T` with `g ↦ A` and the other vertices `↦ B`, as injective maps
(paper: `τ_t`). -/
noncomputable def tau (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (A B : Finset V)
    (T : Finset α) : ℕ :=
  (univ.filter fun f : α → V => Function.Injective f ∧ f g ∈ A ∧ (∀ a, a ≠ g → f a ∈ B) ∧
    ∀ i j, (G.Adj (f i) (f j) ↔ (HT H g T).Adj i j)).card

/-- `τ` for all neighbours of `g` counts some induced copies of `H` in `A ∪ B`. -/
theorem tau_le_ind (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (A B : Finset V) :
    tau H g G A B (H.neighborFinset g) ≤ ind H G (A ∪ B) := by
  unfold tau ind
  rw [HT_neighborFinset]
  calc _ ≤ (Finset.image (fun e : α ↪ V => (⇑e : α → V))
        (univ.filter fun f : α ↪ V => (∀ a, f a ∈ A ∪ B) ∧ H = G.comap f)).card := by
        refine card_le_card fun f hf => ?_
        simp only [mem_filter, mem_univ, true_and] at hf
        obtain ⟨hinj, hg, hB, hadj⟩ := hf
        refine mem_image.mpr ⟨Function.Embedding.mk f hinj, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun a => ?_, ?_⟩
        · by_cases ha : a = g
          · subst ha; exact mem_union_left _ hg
          · exact mem_union_right _ (hB a ha)
        · ext i j
          simp [hadj]
    _ ≤ _ := card_image_le

/-- `e` on `α ∖ {g}` extended by `g ↦ a`. -/
def glue1 (g : α) (a : V) (e : {i // i ≠ g} → V) : α → V := fun i =>
  if hi : i = g then a else e ⟨i, hi⟩

theorem glue1_g {g : α} (a : V) (e : {i // i ≠ g} → V) : glue1 g a e g = a := dif_pos rfl

theorem glue1_j {g : α} (a : V) (e : {i // i ≠ g} → V) (j : {i // i ≠ g}) :
    glue1 g a e j = e j := dif_neg j.2

theorem ne_cases (g i : α) : g = i ∨ ∃ j : {a // a ≠ g}, (j : α) = i := by
  by_cases hi : i = g
  · exact Or.inl hi.symm
  · exact Or.inr ⟨⟨i, hi⟩, rfl⟩

/-- Not (i) of 2.4: each `a ∈ A` with a copy of `H - g` among its non-neighbours in `B` gives a
copy of `H` with `g` isolated, so `τ_∅ ≥ x^b (x|B|)^(k-1) |A|`. -/
theorem tau_empty_ge (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (b : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (A B : Finset V) (hAB : Disjoint A B)
    (hnon : ∀ a ∈ A, x * B.card ≤ ((B.filter fun v => ¬ G.Adj a v).card : ℝ))
    (hi : ∀ B' ⊆ B, x * B.card ≤ B'.card →
      x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1) ≤ ind (del H g) G B') :
    x ^ b * (x * B.card) ^ (Fintype.card α - 1) * A.card ≤ tau H g G A B ∅ := by
  set k := Fintype.card α
  set Ba : V → Finset V := fun a => B.filter fun v => ¬ G.Adj a v with hBa
  set I : V → Finset ({a // a ≠ g} ↪ V) := fun a =>
    univ.filter fun e => (∀ i, e i ∈ Ba a) ∧ del H g = G.comap e with hI
  have hIc : ∀ a, (I a).card = ind (del H g) G (Ba a) := fun a => rfl
  have hcard : (A.sigma I).card ≤ tau H g G A B ∅ := by
    unfold tau
    refine card_le_card_of_injOn (fun p : Σ _ : V, {a // a ≠ g} ↪ V => glue1 g p.1 p.2) ?_ ?_
    · rintro ⟨a, e⟩ hp
      simp only [mem_coe, mem_sigma, hI, hBa, mem_filter, mem_univ, true_and] at hp
      obtain ⟨haA, heB, hdel⟩ := hp
      have hne : ∀ i, e i ≠ a := fun i he =>
        Finset.disjoint_left.mp hAB haA (by rw [← he]; exact (heB i).1)
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨fun i j hij => ?_, by rw [glue1_g]; exact haA, fun i hi => ?_, fun i j => ?_⟩
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩ <;> rcases ne_cases g j with rfl | ⟨j, rfl⟩ <;>
          simp only [glue1_g, glue1_j] at hij
        · rfl
        · exact absurd hij.symm (hne j)
        · exact absurd hij (hne i)
        · exact congrArg Subtype.val (e.injective hij)
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩
        · exact absurd rfl hi
        · rw [glue1_j]; exact (heB i).1
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩ <;> rcases ne_cases g j with rfl | ⟨j, rfl⟩ <;>
          simp only [glue1_g, glue1_j]
        · simp
        · rw [HT_adj_left]; simp [(heB j).2]
        · rw [G.adj_comm, (HT H g ∅).adj_comm, HT_adj_left]; simp [(heB i).2]
        · rw [HT_adj_of_ne i.2 j.2]
          show G.Adj (e i) (e j) ↔ (del H g).Adj i j
          rw [hdel]; rfl
    · rintro ⟨a, e⟩ - ⟨a', e'⟩ - he
      simp only at he
      have ha : a = a' := by simpa [glue1_g] using congrFun he g
      subst ha
      have : e = e' := DFunLike.ext _ _ fun j => by simpa [glue1_j] using congrFun he j
      subst this; rfl
  rw [card_sigma] at hcard
  have hcard' : (∑ a ∈ A, ((I a).card : ℝ)) ≤ tau H g G A B ∅ := by exact_mod_cast hcard
  refine le_trans ?_ hcard'
  calc x ^ b * (x * B.card) ^ (k - 1) * A.card = ∑ _a ∈ A, x ^ b * (x * B.card) ^ (k - 1) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ A, ((I a).card : ℝ) := sum_le_sum fun a ha => ?_
  rw [hIc]
  refine le_trans ?_ (hi (Ba a) (filter_subset _ _) (hnon a ha))
  gcongr
  exact hnon a ha

/-- The vertices other than `g` and `h`. -/
abbrev J2 (g h : α) := {i : α // i ≠ g ∧ i ≠ h}

/-- Maps `ψ` of `α ∖ {g, h}` into `B` that are induced copies of `H` there. -/
noncomputable def Psi (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V) :
    Finset (J2 g h → V) :=
  univ.filter fun ψ => Function.Injective ψ ∧ (∀ j, ψ j ∈ B) ∧
    ∀ i j, (G.Adj (ψ i) (ψ j) ↔ H.Adj i j)

/-- Paper `U(ψ)`: vertices of `A` with the pattern of `g` in `HT H g T` towards `ψ`. -/
noncomputable def Uset (H : SimpleGraph α) (g h : α) (T : Finset α) (G : SimpleGraph V)
    (A : Finset V) (ψ : J2 g h → V) : Finset V :=
  A.filter fun u => ∀ j, (G.Adj u (ψ j) ↔ H.Adj g j ∧ j.1 ∈ T)

/-- Paper `V(ψ)`: vertices of `B` outside `ψ` with the pattern of `h` towards `ψ`. -/
noncomputable def Vset (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V)
    (ψ : J2 g h → V) : Finset V :=
  B.filter fun v => (∀ j, ψ j ≠ v) ∧ ∀ j, (G.Adj v (ψ j) ↔ H.Adj h j)

/-- `ψ` extended by `g ↦ u`, `h ↦ v`. -/
def glue (g h : α) (ψ : J2 g h → V) (u v : V) : α → V := fun i =>
  if hg : i = g then u else if hh : i = h then v else ψ ⟨i, hg, hh⟩

theorem glue_g {g h : α} (ψ : J2 g h → V) (u v : V) : glue g h ψ u v g = u := dif_pos rfl

theorem glue_h {g h : α} (hgh : g ≠ h) (ψ : J2 g h → V) (u v : V) : glue g h ψ u v h = v := by
  unfold glue; rw [dif_neg (Ne.symm hgh), dif_pos rfl]

theorem glue_j {g h : α} (ψ : J2 g h → V) (u v : V) (j : J2 g h) : glue g h ψ u v j = ψ j := by
  unfold glue; rw [dif_neg j.2.1, dif_neg j.2.2]

theorem J2_cases (g h i : α) : g = i ∨ h = i ∨ ∃ j : J2 g h, (j : α) = i := by
  by_cases hg : i = g
  · exact Or.inl hg.symm
  by_cases hh : i = h
  · exact Or.inr (Or.inl hh.symm)
  exact Or.inr (Or.inr ⟨⟨i, hg, hh⟩, rfl⟩)

theorem glue_injective {g h : α} (hgh : g ≠ h) {ψ : J2 g h → V} {u v : V}
    (hψ : Function.Injective ψ) (hu : ∀ j, ψ j ≠ u) (hv : ∀ j, ψ j ≠ v) (huv : u ≠ v) :
    Function.Injective (glue g h ψ u v) := by
  intro i j e
  rcases J2_cases g h i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases J2_cases g h j with rfl | rfl | ⟨j, rfl⟩ <;>
    simp only [glue_g, glue_h hgh, glue_j] at e
  all_goals first
    | rfl
    | exact absurd e huv
    | exact absurd e.symm huv
    | exact absurd e (hu _)
    | exact absurd e.symm (hu _)
    | exact absurd e (hv _)
    | exact absurd e.symm (hv _)
    | exact congrArg Subtype.val (hψ e)

theorem glue_adj {g h : α} (hgh : g ≠ h) {G : SimpleGraph V} {K : SimpleGraph α}
    {ψ : J2 g h → V} {u v : V} (hψ : ∀ i j : J2 g h, G.Adj (ψ i) (ψ j) ↔ K.Adj i j)
    (hu : ∀ j : J2 g h, G.Adj u (ψ j) ↔ K.Adj g j) (hv : ∀ j : J2 g h, G.Adj v (ψ j) ↔ K.Adj h j)
    (huv : G.Adj u v ↔ K.Adj g h) (i j : α) :
    G.Adj (glue g h ψ u v i) (glue g h ψ u v j) ↔ K.Adj i j := by
  rcases J2_cases g h i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases J2_cases g h j with rfl | rfl | ⟨j, rfl⟩ <;>
    simp only [glue_g, glue_h hgh, glue_j]
  all_goals first
    | exact huv
    | (rw [G.adj_comm, K.adj_comm]; exact huv)
    | exact hu _
    | (rw [G.adj_comm, K.adj_comm]; exact hu _)
    | exact hv _
    | (rw [G.adj_comm, K.adj_comm]; exact hv _)
    | exact hψ _ _
    | simp

/-- Adjacent pairs of `U(ψ) × V(ψ)` give copies of `H_{T + h}`. -/
theorem sum_cross_le_tau (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (T : Finset α) (hgh : H.Adj g h) :
    ∑ ψ ∈ Psi H g h G B, cross G (Uset H g h T G A ψ) (Vset H g h G B ψ) ≤
      tau H g G A B (insert h T) := by
  have hne : g ≠ h := H.ne_of_adj hgh
  have hS : ∑ ψ ∈ Psi H g h G B, cross G (Uset H g h T G A ψ) (Vset H g h G B ψ) =
      ((Psi H g h G B).sigma fun ψ => (Uset H g h T G A ψ ×ˢ Vset H g h G B ψ).filter
        fun p => G.Adj p.1 p.2).card := by
    rw [card_sigma]; rfl
  rw [hS]
  unfold tau
  refine card_le_card_of_injOn (fun p => glue g h p.1 p.2.1 p.2.2) ?_ ?_
  · rintro ⟨ψ, u, v⟩ hp
    simp only [mem_coe, mem_sigma, mem_filter, mem_product, Psi, Uset, Vset, mem_univ,
      true_and] at hp
    obtain ⟨⟨hψi, hψB, hψa⟩, ⟨⟨huA, hua⟩, hvB, hvψ, hva⟩, huv⟩ := hp
    have hψu : ∀ j, ψ j ≠ u := fun j e =>
      Finset.disjoint_left.mp hAB huA (by rw [← e]; exact hψB j)
    have hvu : u ≠ v := fun e => Finset.disjoint_left.mp hAB huA (by rw [e]; exact hvB)
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨glue_injective hne hψi hψu hvψ hvu, by rw [glue_g]; exact huA, fun a ha => ?_,
      glue_adj hne ?_ ?_ ?_ ?_⟩
    · rcases J2_cases g h a with rfl | rfl | ⟨j, rfl⟩
      · exact absurd rfl ha
      · rw [glue_h hne]; exact hvB
      · rw [glue_j]; exact hψB j
    · intro i j; rw [hψa, HT_adj_of_ne i.2.1 j.2.1]
    · intro j; rw [hua, HT_adj_left, mem_insert, or_iff_right j.2.2]
    · intro j; rw [hva, HT_adj_of_ne (Ne.symm hne) j.2.1]
    · rw [HT_adj_left]; exact iff_of_true huv ⟨hgh, mem_insert_self _ _⟩
  · rintro ⟨ψ, u, v⟩ - ⟨ψ', u', v'⟩ - e
    simp only at e
    have hu : u = u' := by simpa [glue_g] using congrFun e g
    have hv : v = v' := by simpa [glue_h hne] using congrFun e h
    have hψ : ψ = ψ' := funext fun j => by simpa [glue_j] using congrFun e j
    subst hu hv hψ; rfl

/-- Every copy of `H_T` comes from a triple `(ψ, u, v)` with `u ∈ U(ψ)`, `v ∈ V(ψ)`. -/
theorem tau_le_sum (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (T : Finset α) (hgh : g ≠ h) :
    tau H g G A B T ≤
      ∑ ψ ∈ Psi H g h G B, (Uset H g h T G A ψ).card * (Vset H g h G B ψ).card := by
  have hS : ∑ ψ ∈ Psi H g h G B, (Uset H g h T G A ψ).card * (Vset H g h G B ψ).card =
      ((Psi H g h G B).sigma fun ψ => Uset H g h T G A ψ ×ˢ Vset H g h G B ψ).card := by
    rw [card_sigma]; simp_rw [card_product]
  rw [hS]
  unfold tau
  refine card_le_card_of_injOn
    (fun f => (⟨fun j => f j, (f g, f h)⟩ : Σ _ : J2 g h → V, V × V)) ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    obtain ⟨hinj, hgA, hB, hadj⟩ := hf
    simp only [mem_coe, mem_sigma, mem_product, Psi, Uset, Vset, mem_filter, mem_univ, true_and]
    refine ⟨⟨fun i j e => Subtype.ext (hinj e), fun j => hB _ j.2.1, fun i j => ?_⟩,
      ⟨hgA, fun j => ?_⟩, hB h (Ne.symm hgh), fun j he => ?_, fun j => ?_⟩
    · rw [hadj, HT_adj_of_ne i.2.1 j.2.1]
    · rw [hadj, HT_adj_left]
    · exact j.2.2 (hinj he)
    · rw [hadj, HT_adj_of_ne (Ne.symm hgh) j.2.1]
  · intro f _ f' _ e
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    funext i
    rcases J2_cases g h i with rfl | rfl | ⟨j, rfl⟩
    · exact e2
    · exact e3
    · exact congrFun e1 j

theorem card_Psi_mul_le (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V)
    (hgh : g ≠ h) : (Psi H g h G B).card * B.card ≤ B.card ^ (Fintype.card α - 1) := by
  have hsub : Psi H g h G B ⊆ Fintype.piFinset fun _ : J2 g h => B := by
    intro ψ hψ
    rw [Fintype.mem_piFinset]
    exact (mem_filter.1 hψ).2.2.1
  have hc : Fintype.card (J2 g h) + 1 = Fintype.card α - 1 := by
    rw [Fintype.card_subtype]
    have e : (univ.filter fun i : α => i ≠ g ∧ i ≠ h) = (univ.erase g).erase h := by
      ext i; simp [and_comm]
    rw [e, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hgh, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ]
    have h2 := card_le_univ ({g, h} : Finset α)
    rw [card_pair hgh] at h2
    omega
  calc (Psi H g h G B).card * B.card ≤ B.card ^ Fintype.card (J2 g h) * B.card := by
        gcongr
        calc _ ≤ _ := card_le_card hsub
          _ = _ := by rw [Fintype.card_piFinset, prod_const, card_univ]
    _ = _ := by rw [← pow_succ, hc]

/-- Averaging: if `∑ R < y ∑ P` and the bad indices carry at most half of `∑ P`, some good index
has `R ≤ 2 y P`. -/
theorem exists_good_of_sum {ι : Type*} (s : Finset ι) (P R : ι → ℝ) (good : ι → Prop) {y : ℝ}
    (hy : 0 ≤ y) (hlt : ∑ i ∈ s, R i < y * ∑ i ∈ s, P i) (hR : ∀ i ∈ s, 0 ≤ R i)
    (hbad : 2 * ∑ i ∈ s.filter (fun i => ¬ good i), P i ≤ ∑ i ∈ s, P i) :
    ∃ i ∈ s, good i ∧ R i ≤ 2 * y * P i := by
  by_contra hcon
  push_neg at hcon
  have hsplit := sum_filter_add_sum_filter_not s good P
  have hRs : ∑ i ∈ s.filter good, R i ≤ ∑ i ∈ s, R i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hR i hi)
  have hgood : ∑ i ∈ s.filter good, 2 * y * P i ≤ ∑ i ∈ s.filter good, R i :=
    sum_le_sum fun i hi => (hcon i (mem_filter.1 hi).1 (mem_filter.1 hi).2).le
  rw [← mul_sum] at hgood
  nlinarith [mul_nonneg hy (show 0 ≤ 2 * ∑ i ∈ s.filter good, P i - ∑ i ∈ s, P i by linarith)]

/-- Not (ii) and the first `t` with `τ_t < y τ_{t-1}` along a chain of subsets. -/
theorem chain_step {ι : Type*} [DecidableEq ι] (f : Finset ι → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (S : Finset ι) :
    y ^ S.card * f ∅ ≤ f S ∨ ∃ T w, w ∉ T ∧ insert w T ⊆ S ∧ f (insert w T) < y * f T ∧
      y ^ T.card * f ∅ ≤ f T := by
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert w0 S0 hw0 ih =>
    rcases ih with ih | ⟨T, w, hT, hsub, hlt, hge⟩
    · by_cases hc : y * f S0 ≤ f (insert w0 S0)
      · left
        rw [card_insert_of_notMem hw0, pow_succ]
        calc y ^ S0.card * y * f ∅ = y * (y ^ S0.card * f ∅) := by ring
          _ ≤ y * f S0 := mul_le_mul_of_nonneg_left ih hy
          _ ≤ _ := hc
      · exact Or.inr ⟨S0, w0, hw0, subset_refl _, lt_of_not_ge hc, ih⟩
    · exact Or.inr ⟨T, w, hT, hsub.trans (subset_insert _ _), hlt, hge⟩

/-- The step `τ(T + h) < y τ(T)` with `τ(T) ≥ 2 z |A| |B|^(k-1)` gives (iii) of 2.4. -/
theorem step_iii (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (T : Finset α) (hgh : H.Adj g h) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hlt : (tau H g G A B (insert h T) : ℝ) < y * tau H g G A B T)
    (hbig : 2 * (z * A.card * (B.card : ℝ) ^ (Fintype.card α - 1)) ≤ tau H g G A B T) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, z * A.card ≤ A'.card ∧ z * B.card ≤ B'.card ∧
      (cross G A' B' : ℝ) ≤ 2 * y * A'.card * B'.card := by
  have hne : g ≠ h := H.ne_of_adj hgh
  set Ψ := Psi H g h G B
  set U := Uset H g h T G A
  set W := Vset H g h G B
  set P : (J2 g h → V) → ℝ := fun ψ => ((U ψ).card : ℝ) * (W ψ).card with hP
  set R : (J2 g h → V) → ℝ := fun ψ => (cross G (U ψ) (W ψ) : ℝ) with hR
  have h1 : ∑ ψ ∈ Ψ, R ψ ≤ tau H g G A B (insert h T) := by
    simp only [hR]; exact_mod_cast sum_cross_le_tau H g h G A B hAB T hgh
  have h2 : (tau H g G A B T : ℝ) ≤ ∑ ψ ∈ Ψ, P ψ := by
    simp only [hP]; exact_mod_cast tau_le_sum H g h G A B T hne
  have h3 : (Ψ.card : ℝ) * B.card ≤ (B.card : ℝ) ^ (Fintype.card α - 1) := by
    exact_mod_cast card_Psi_mul_le H g h G B hne
  set good : (J2 g h → V) → Prop := fun ψ => z * A.card ≤ (U ψ).card ∧ z * B.card ≤ (W ψ).card
  have hbadP : ∀ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ z * A.card * B.card := by
    intro ψ hψ
    have hb := (mem_filter.1 hψ).2
    have hU : ((U ψ).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have hW : ((W ψ).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (filter_subset _ _)
    simp only [good, not_and_or, not_le] at hb
    simp only [hP]
    rcases hb with hb | hb
    · calc ((U ψ).card : ℝ) * (W ψ).card ≤ (z * A.card) * B.card :=
            mul_le_mul hb.le hW (Nat.cast_nonneg _) (by positivity)
        _ = _ := rfl
    · calc ((U ψ).card : ℝ) * (W ψ).card ≤ A.card * (z * B.card) :=
            mul_le_mul hU hb.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = z * A.card * B.card := by ring
  have hbad : 2 * ∑ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ ∑ ψ ∈ Ψ, P ψ := by
    have hs : ∑ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ Ψ.card * (z * A.card * B.card) := by
      calc _ ≤ ∑ _ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), z * A.card * B.card := sum_le_sum hbadP
        _ = (Ψ.filter (fun ψ => ¬ good ψ)).card * (z * A.card * B.card) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ Ψ.card * (z * A.card * B.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
            (by positivity)
    have : (Ψ.card : ℝ) * (z * A.card * B.card) ≤ z * A.card * (B.card : ℝ) ^ (Fintype.card α - 1) := by
      calc (Ψ.card : ℝ) * (z * A.card * B.card) = z * A.card * (Ψ.card * B.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hlt' : ∑ ψ ∈ Ψ, R ψ < y * ∑ ψ ∈ Ψ, P ψ :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h2 hy))
  obtain ⟨ψ, -, hg, hRψ⟩ := exists_good_of_sum Ψ P R good hy hlt'
    (fun ψ _ => Nat.cast_nonneg _) (by convert hbad)
  refine ⟨U ψ, filter_subset _ _, W ψ, filter_subset _ _, hg.1, hg.2, ?_⟩
  simpa [hR, hP, mul_assoc] using hRψ

/-- (2.4) Paper §3. The exponent `b + (1 + c) k` may be enlarged if the proof needs it (only
`lemma43` uses this). -/
theorem thm24 (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (b c : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ 1 / 2) (A B : Finset V) (hAB : Disjoint A B)
    (hnon : ∀ a ∈ A, x * B.card ≤ ((B.filter fun v => ¬ G.Adj a v).card : ℝ)) :
    (∃ B' ⊆ B, x * B.card ≤ B'.card ∧
        (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1)) ∨
    x ^ (b + (1 + c) * Fintype.card α) * A.card * (B.card : ℝ) ^ (Fintype.card α - 1) ≤
        ind H G (A ∪ B) ∨
    (∃ A' ⊆ A, ∃ B' ⊆ B, x ^ (b + (1 + c) * Fintype.card α) * A.card ≤ A'.card ∧
        x ^ (b + (1 + c) * Fintype.card α) * B.card ≤ B'.card ∧
        (cross G A' B' : ℝ) ≤ 2 * x ^ c * A'.card * B'.card) := by
  set k := Fintype.card α with hk
  have hx1 : x ≤ 1 := by linarith
  by_cases hi : ∃ B' ⊆ B, x * B.card ≤ B'.card ∧
      (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (k - 1)
  · exact Or.inl hi
  push_neg at hi
  by_cases hii : x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1) ≤ ind H G (A ∪ B)
  · exact Or.inr (Or.inl hii)
  right; right
  push_neg at hii
  have h0 := tau_empty_ge H g G b hx0.le A B hAB hnon hi
  set M : ℝ := x ^ (b + (k - 1)) * A.card * (B.card : ℝ) ^ (k - 1) with hM
  have hMe : M = x ^ b * (x * B.card) ^ (k - 1) * A.card := by rw [hM, mul_pow, pow_add]; ring
  have hM0 : 0 ≤ M := by positivity
  have h0' : M ≤ tau H g G A B ∅ := by rw [hMe]; exact h0
  set f : Finset α → ℝ := fun T => (tau H g G A B T : ℝ) with hf
  have hxc : 0 ≤ x ^ c := by positivity
  -- `x^a |A| |B|^(k-1) ≤ (x^c)^n M / x` for `n ≤ k`
  have hpow : ∀ n : ℕ, n ≤ k → x ^ (b + (1 + c) * k) ≤ x ^ (b + (k - 1)) * (x ^ c) ^ n * x := by
    intro n hn
    have e : x ^ (b + (k - 1)) * (x ^ c) ^ n * x = x ^ (b + (k - 1) + c * n + 1) := by
      rw [← pow_mul, ← pow_add, ← pow_succ]
    rw [e]
    refine pow_le_pow_of_le_one hx0.le hx1 ?_
    have : c * n ≤ c * k := Nat.mul_le_mul_left c hn
    have : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨g⟩
    have : (1 + c) * k = k + c * k := by ring
    omega
  rcases chain_step f hxc (H.neighborFinset g) with hN | ⟨T, w, hwT, hsub, hlt, hge⟩
  · exfalso
    have hNk : (H.neighborFinset g).card ≤ k := card_le_univ _
    have h1 : x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1) ≤
        (x ^ c) ^ (H.neighborFinset g).card * M := by
      have := hpow _ hNk
      have hA : (0 : ℝ) ≤ A.card * (B.card : ℝ) ^ (k - 1) := by positivity
      calc _ = x ^ (b + (1 + c) * k) * (A.card * (B.card : ℝ) ^ (k - 1)) := by ring
        _ ≤ x ^ (b + (k - 1)) * (x ^ c) ^ (H.neighborFinset g).card * x *
            (A.card * (B.card : ℝ) ^ (k - 1)) := mul_le_mul_of_nonneg_right this hA
        _ = x * ((x ^ c) ^ (H.neighborFinset g).card * M) := by rw [hM]; ring
        _ ≤ 1 * ((x ^ c) ^ (H.neighborFinset g).card * M) :=
          mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = _ := one_mul _
    have h2 : (x ^ c) ^ (H.neighborFinset g).card * M ≤ f ∅ * (x ^ c) ^ (H.neighborFinset g).card := by
      rw [mul_comm (f ∅)]; exact mul_le_mul_of_nonneg_left h0' (by positivity)
    have h3 : (f (H.neighborFinset g) : ℝ) ≤ ind H G (A ∪ B) := by
      simp only [hf]; exact_mod_cast tau_le_ind H g G A B
    have : (x ^ c) ^ (H.neighborFinset g).card * f ∅ ≤ f (H.neighborFinset g) := hN
    nlinarith
  · have hgw : H.Adj g w := (mem_neighborFinset _ _ _).mp (hsub (mem_insert_self _ _))
    have hTk : T.card ≤ k := card_le_univ _
    refine step_iii H g w G A B hAB T hgw hxc (by positivity) hlt ?_
    have := hpow _ hTk
    have hA : (0 : ℝ) ≤ A.card * (B.card : ℝ) ^ (k - 1) := by positivity
    have hTM : (x ^ c) ^ T.card * M ≤ f T := by
      refine le_trans ?_ hge
      exact mul_le_mul_of_nonneg_left h0' (by positivity)
    calc 2 * (x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1))
        = 2 * (x ^ (b + (1 + c) * k) * (A.card * (B.card : ℝ) ^ (k - 1))) := by ring
      _ ≤ 2 * (x ^ (b + (k - 1)) * (x ^ c) ^ T.card * x * (A.card * (B.card : ℝ) ^ (k - 1))) := by
        gcongr
      _ = (2 * x) * ((x ^ c) ^ T.card * M) := by rw [hM]; ring
      _ ≤ 1 * ((x ^ c) ^ T.card * M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (x ^ c) ^ T.card * M := one_mul _
      _ ≤ f T := hTM

end Counting

/-! ### Section 3: (4.3) and (4.4) blockades -/

/-- (4.3) -/
theorem lemma43 {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (g : α) (a₀ : ℕ) :
    ∃ β γ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W)
      (x : ℝ), 0 < x → x ≤ 1 / (8 * Fintype.card α) → 2 ≤ S.card →
      (∃ A ⊆ S, x ^ β * S.card ≤ A.card ∧
          (ind (del H g) G A : ℝ) < x ^ a₀ * (A.card : ℝ) ^ (Fintype.card α - 1)) ∨
      x ^ γ * (S.card : ℝ) ^ Fintype.card α ≤ ind H G S ∨
      (∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ x ^ β * S.card ≤ A.card ∧
          (S.card : ℝ) ≤ 2 * Fintype.card α * B.card ∧
          (SparseTo G x B A ∨ SparseTo Gᶜ x B A)) := by
  sorry

/-- (4.4) -/
theorem thm44 {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ k₁ k₂ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W)
      (x : ℝ), 0 < x → x ≤ 1 / (8 * Fintype.card α) →
      (ind H G S : ℝ) < x ^ k₁ * (S.card : ℝ) ^ Fintype.card α →
      ∃ L : ℕ, 2 * Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
        IsRestrictedBlockade G x L ⌊x ^ k₂ * S.card⌋₊ B S := by
  sorry

/-- (5.1) -/
theorem divisive {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ d : ℕ, 0 < d ∧ Divisive H d := by
  sorry

/-! ### Section 4: (5.2) density increment -/

section Increment

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

theorem dp_one (H : SimpleGraph α) (G : SimpleGraph V) {m ε₁ ε₂ : ℝ} (h : 1 ≤ ε₁ ∨ 1 ≤ ε₂) :
    DP H G m ε₁ ε₂ 1 := by
  sorry

/-- (5.2, claim (1)) One step of the density increment. -/
theorem dp_step (H : SimpleGraph α) (G : SimpleGraph V) {L : ℕ} {x η p z m ε₁ ε₂ γ₁ γ₂ : ℝ}
    (hblk : ∀ F : Finset V, m ≤ F.card → FreeOn H G F → ∃ B : ℕ → Finset V, ∃ w : ℕ,
      2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F))
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x)
    (hx1 : 2 * x ≤ (1 - z) * ε₁) (hx2 : 2 * x ≤ (1 - z) * ε₂) (hη : 0 < η)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h₁ : DP H G (η * m) (p * ε₁) ε₂ γ₁) (h₂ : DP H G (η * m) ε₁ (p * ε₂) γ₂) :
    DP H G m ε₁ ε₂ (η * min γ₁ γ₂) := by
  sorry

/-- (5.2) Iterating `dp_step` `t` times. -/
theorem dp_iter (H : SimpleGraph α) (G : SimpleGraph V) {L t : ℕ} {x η p z n ε : ℝ}
    (hblk : ∀ F : Finset V, η ^ t * n ≤ F.card → FreeOn H G F → ∃ B : ℕ → Finset V, ∃ w : ℕ,
      2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F))
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x)
    (hx : 2 * x ≤ (1 - z) * ε) (hη : 0 < η) (hη1 : η ≤ 1) (hn : 0 ≤ n)
    (hpt : 1 ≤ p ^ t * ε ^ 2) :
    DP H G n ε ε (η ^ t) := by
  sorry

/-- (5.2) with the parameters `z = 1/2`, `x = ε/4`, `L = ⌈log (4/ε)⌉₊`, `p = L/2`,
`η = x^d/4`. -/
theorem thm52_comb {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) {d : ℕ}
    (hd : Divisive H d) {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (hG : FreeOn H G univ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / (2 * Fintype.card α))
    (hL : 2 ≤ Real.log (4 / ε)) (t : ℕ) (ht : 1 ≤ ((⌈Real.log (4 / ε)⌉₊ : ℝ) / 2) ^ t * ε ^ 2) :
    ∃ T : Finset W, (ε / 4) ^ d * ((ε / 4) ^ d / 4) ^ t / 2 * Fintype.card W ≤ T.card ∧
      (Sparse G ε T ∨ Sparse Gᶜ ε T) := by
  sorry

end Increment

/-- (5.2, analytic part) The `δ` of `thm52_comb` is at least `exp (-C log² (1/ε) / log log (1/ε))`
for a suitable `t`. -/
theorem thm52_bound (k d : ℕ) (hk : 1 ≤ k) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ε ≤ 1 / (2 * k) ∧ 2 ≤ Real.log (4 / ε) ∧ ∃ t : ℕ,
      1 ≤ ((⌈Real.log (4 / ε)⌉₊ : ℝ) / 2) ^ t * ε ^ 2 ∧
      exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) ≤
        (ε / 4) ^ d * ((ε / 4) ^ d / 4) ^ t / 2 := by
  sorry

/-- (5.2) -/
theorem thm52 {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      (ε : ℝ), 0 < ε → ε < ε₀ → FreeOn H G univ →
      ∃ T : Finset W,
        exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * Fintype.card W ≤
          T.card ∧ (Sparse G ε T ∨ Sparse Gᶜ ε T) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hk | hk
  · -- `H` is empty: no graph is `H`-free
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hk
    refine ⟨1, 1, one_pos, one_pos, fun G ε _ _ hG => absurd ?_ hG⟩
    exact ⟨Function.Embedding.ofIsEmpty, fun a => isEmptyElim a, by ext a; exact isEmptyElim a⟩
  obtain ⟨d, -, hd⟩ := divisive H
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := thm52_bound (Fintype.card α) d hk
  refine ⟨C, ε₀, hC, hε₀, fun G ε hε0 hε hG => ?_⟩
  obtain ⟨h1, h2, t, ht, hδ⟩ := h ε hε0 hε
  obtain ⟨T, hT, hs⟩ := thm52_comb H hd G hG hε0 h1 h2 t ht
  exact ⟨T, (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hT, hs⟩

/-! ### Section 5: (5.3) the conclusion -/

/-- (5.3, analytic part) -/
theorem final_bound (C ε₀ : ℝ) (hC : 0 < C) (hε₀ : 0 < ε₀) : ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      exp (c * sqrt (Real.log n * Real.log (Real.log n))) ≤
        min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
          (1 / (8 * ε)) := by
  sorry

theorem bnss23 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (Real.log n * Real.log (Real.log n)))) := by
  intro α _ _ H
  obtain ⟨C, ε₀, hC, hε₀, h52⟩ := thm52 H
  obtain ⟨c, hc, hev⟩ := final_bound C ε₀ hC hε₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n ⟨ε, hε0, hε, hb⟩ G hG
  have hF : FreeOn H G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  obtain ⟨T, hTc, hT⟩ := h52 G ε hε0 hε hF
  rw [Fintype.card_fin] at hTc
  have key : min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
      (1 / (8 * ε)) ≤ min ((T.card : ℝ) / 4) (1 / (8 * ε)) :=
    min_le_min (by linarith) le_rfl
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    rw [← indepNum_compl]
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))

end Erdos61BNSSDogfood
