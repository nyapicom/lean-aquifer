/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.bnss23`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-bnss23.md).

次: Work 節 2（`thm24`、論文 §3。方針はこのコメントの (2.4)）。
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
  sorry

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
