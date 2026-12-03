/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.bnss23`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-bnss23.md).

次: Work 節 1（基本: `ind`・`cross` の補題、4.1 `exists_half_sparseTo`、4.2 `ind_ge_of_blowup`、
blockade の切り詰め）。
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
  sorry

theorem freeOn_iff_ind_eq_zero (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) :
    FreeOn H G S ↔ ind H G S = 0 := by
  sorry

theorem cross_le_of_sparseTo {G : SimpleGraph V} {x : ℝ} {A B : Finset V}
    (h : SparseTo G x A B) : (cross G A B : ℝ) ≤ x * A.card * B.card := by
  sorry

theorem cross_comm (G : SimpleGraph V) (A B : Finset V) : cross G A B = cross G B A := by
  sorry

/-- (4.1) Markov on degrees. -/
theorem exists_half_sparseTo (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (A B : Finset V)
    (h : (cross G A B : ℝ) ≤ c * A.card * B.card) :
    ∃ A' ⊆ A, (A.card : ℝ) ≤ 2 * A'.card ∧ SparseTo G (2 * c) A' B := by
  sorry

/-- (4.2) A `(t, 1/k)`-blowup of `H` gives `(t/k)^k` induced copies. -/
theorem ind_ge_of_blowup (H : SimpleGraph α) (G : SimpleGraph V) (t : ℕ) (A : α → Finset V)
    (S : Finset V) (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) :
    ((t : ℝ) / Fintype.card α) ^ Fintype.card α ≤ ind H G S := by
  sorry

theorem IsBlockade.take {G : SimpleGraph V} {x : ℝ} {L L' w : ℕ} {B : ℕ → Finset V}
    {S : Finset V} (h : IsBlockade G x L w B S) (hL : L' ≤ L) : IsBlockade G x L' w B S := by
  sorry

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
