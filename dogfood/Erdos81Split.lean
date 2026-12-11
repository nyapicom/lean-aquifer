/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/81.lean (Apache-2.0):
`Erdos81.erdos_81.variants.split`, the edges of every split graph on `n` vertices can be
partitioned into `3 n² / 16 + O(n)` cliques (Chen–Erdős–Ordman 1994; the paper was not
available, the argument below is our own, checked numerically in the Plan).

Proof plan (`S` the clique side, `k = #S`, `m = #Sᶜ`, `d v` the degree of `v ∉ S`,
`D = ∑ d v`, `e v = 2 d v - k` truncated, `T = ∑ e v`; then `2 D ≤ m k + T`, `T ≤ m k`):
1. Setup: a `Finset` clique side from `IsSplitGraph`.
2. Frame: big cliques `𝒦` inside `S` (pairwise sharing ≤ 1 vertex), the other pairs of `S`
   ("loose") grouped by involutions `π i` (a loose pair in at most one class); `J ⊆ Sᶜ` gets
   class `φ v` injectively. Parts: the cliques of `𝒦`, each loose pair `{a, π a}` as a triangle
   with the `v ∈ J` whose class it is when `a, π a ∈ N(v)` (else the pair), the remaining
   edges `{v, s}`. `#P + ∑_J e ≤ #𝒦 + L + D + ∑_J fix(φ v)` since `π` is injective.
3. Instances: A (`𝒦 = {S}`): `#P ≤ 1 + D`. B (halves `X'`, `Y` as cliques, cross pairs by
   `x_i ↔ y_{r - i}` over `Fin h`, `h = k / 2`): `#P + ∑_J e ≤ 2 + k²/4 + k + D` for `#J ≤ h`.
   C (`𝒦 = ∅`, classes `x ↦ c - x` over `Fin k`): `#P + ∑_J e ≤ k²/2 + k + D` for `#J ≤ k`.
4. Averaging: a `J ⊆ s` with `#J = j` and `j ∑_s w ≤ #s ∑_J w`.
5. Arithmetic: one of A, B (`#J = min h m`), C (`#J = min k m`) is `≤ 3n²/16 + n + 2`
   (cases `m ≤ h`, `h < m ≤ k`, `k < m ≤ 2k`, `m > 2k`; convex combinations cancel `T`).
6. Assembly: `n + 2 ≤ 3 n` for `n ≥ 1`, `P = ∅` for `n = 0`.

Next: section 3 (instances A, B, C: choose `𝒦`, `π`, `φ` and apply `frame`), then 4–6 in order,
one subagent each (rule 5a); sections 1 and 2 are done.
-/
import FormalConjectures.ErdosProblems.«81»

open SimpleGraph Finset

namespace Erdos81Split

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: setup -/

/-- Degree of `v` into the clique side `S`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  #{a ∈ S | G.Adj v a}

/-- The excess `2 d v - k` (truncated) of `v` over half the clique side. -/
def ex (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  2 * deg G S v - #S

/-- A split graph has a clique side as a `Finset`: the rest is independent. -/
theorem exists_split_finset (G : SimpleGraph V) (hG : G.IsSplitGraph) :
    ∃ S : Finset V, G.IsClique (S : Set V) ∧ ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v := by
  classical
  obtain ⟨S, hS, hI⟩ := hG
  refine ⟨S.toFinset, by simpa using hS, fun u hu v hv huv => ?_⟩
  have hu' : u ∈ Sᶜ := by simpa using hu
  have hv' : v ∈ Sᶜ := by simpa using hv
  exact hI hu' hv' huv.ne huv

/-! ### Section 2: the frame construction -/

/-- Number of fixed points of `π i` in `S`. -/
def fix {ι : Type*} (π : ι → V → V) (S : Finset V) (i : ι) : ℕ := #{a ∈ S | π i a = a}

/-- Pairs of `S` not inside any big clique of `𝒦`. -/
def loose (S : Finset V) (𝒦 : Finset (Finset V)) : Finset (Sym2 V) :=
  {p ∈ S.sym2 | ¬ p.IsDiag ∧ ∀ K ∈ 𝒦, p ∉ K.sym2}

/-- A family of cliques with at least two vertices each, covering every edge, in which two parts
sharing an edge are equal, is a clique edge partition. -/
theorem isCliqueEdgePartition_of {G : SimpleGraph V} {P : Finset (Finset V)}
    (h1 : ∀ s ∈ P, 2 ≤ #s ∧ G.IsClique (s : Set V))
    (h2 : ∀ u v, G.Adj u v → ∃ s ∈ P, u ∈ s ∧ v ∈ s)
    (h3 : ∀ u v, G.Adj u v → ∀ s ∈ P, ∀ t ∈ P, u ∈ s → v ∈ s → u ∈ t → v ∈ t → s = t) :
    G.IsCliqueEdgePartition P := by
  refine ⟨h1, fun u v huv => ?_⟩
  obtain ⟨s, hs, hu, hv⟩ := h2 u v huv
  exact ⟨s, ⟨hs, hu, hv⟩, fun t ⟨ht, hu', hv'⟩ => h3 u v huv t ht s hs hu' hv' hu hv⟩

/-- An involution `σ` of `s` leaves at most `#s - #N` points of `N ⊆ s` with partner outside `N`,
so the points of `N` that are fixed or unpaired in `N` number at most `#N + fix - (2 #N - #s)`. -/
theorem card_unpaired_add {α : Type*} [DecidableEq α] (s N : Finset α) (hN : N ⊆ s)
    (σ : α → α) (hσ : ∀ a, σ (σ a) = a) (hσs : ∀ a ∈ s, σ a ∈ s) :
    #{a ∈ N | σ a = a ∨ σ a ∉ N} + (2 * #N - #s) ≤ #N + #{a ∈ s | σ a = a} := by
  have h1 : #{a ∈ N | σ a = a} ≤ #{a ∈ s | σ a = a} :=
    card_le_card (filter_subset_filter _ hN)
  have h2 : #{a ∈ N | σ a ∉ N} ≤ #(s \ N) := by
    have hinj : Set.InjOn σ ({a ∈ N | σ a ∉ N} : Finset α) := fun a _ b _ h => by
      rw [← hσ a, h, hσ b]
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro x hx
    simp only [mem_image, mem_filter] at hx
    obtain ⟨a, ⟨haN, hσa⟩, rfl⟩ := hx
    exact mem_sdiff.2 ⟨hσs a (hN haN), hσa⟩
  have h3 : #{a ∈ N | σ a = a ∨ σ a ∉ N} ≤ #{a ∈ N | σ a = a} + #{a ∈ N | σ a ∉ N} := by
    rw [filter_or]; exact card_union_le _ _
  have h4 : #(s \ N) = #s - #N := card_sdiff_of_subset hN
  have h5 : #N ≤ #s := card_le_card hN
  have h6 : #{a ∈ N | σ a = a ∨ σ a ∉ N} ≤ #N := card_filter_le _ _
  omega

/-- `v ∈ J` covers its edge to `a` by a triangle: `a ≠ π (φ v) a` are both neighbours of `v`. -/
def cov (G : SimpleGraph V) {ι : Type*} (π : ι → V → V) (J : Finset V) (φ : V → ι)
    (v a : V) : Prop :=
  v ∈ J ∧ π (φ v) a ≠ a ∧ G.Adj v a ∧ G.Adj v (π (φ v) a)

instance (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type*} (π : ι → V → V) (J : Finset V)
    (φ : V → ι) (v a : V) : Decidable (cov G π J φ v a) := by
  unfold cov; infer_instance

/-- The pair `p` is a triangle with `v`: `p = s(a, π (φ v) a)` for an `a` covered by `v`. -/
def tri (G : SimpleGraph V) {ι : Type*} (π : ι → V → V) (J : Finset V) (φ : V → ι) (v : V)
    (p : Sym2 V) : Prop :=
  ∃ a, cov G π J φ v a ∧ p = s(a, π (φ v) a)

open Classical in
/-- The part of a loose pair `p`: the triangle with its vertex, if there is one, else the pair. -/
noncomputable def part (G : SimpleGraph V) {ι : Type*} (π : ι → V → V) (J : Finset V)
    (φ : V → ι) (S : Finset V) (p : Sym2 V) : Finset V :=
  if h : ∃ v, tri G π J φ v p then insert h.choose {x ∈ S | x ∈ p} else {x ∈ S | x ∈ p}

/-- The frame's parts: the big cliques, the parts of the loose pairs, the uncovered edges. -/
noncomputable def frameP (G : SimpleGraph V) [DecidableRel G.Adj] {ι : Type*} (π : ι → V → V)
    (J : Finset V) (φ : V → ι) (S : Finset V) (𝒦 : Finset (Finset V)) : Finset (Finset V) :=
  {K ∈ 𝒦 | 2 ≤ #K} ∪ (loose S 𝒦).image (part G π J φ S) ∪
    Sᶜ.biUnion fun v => {a ∈ S | G.Adj v a ∧ ¬ cov G π J φ v a}.image fun a => {v, a}

section frame_lemmas
variable {G : SimpleGraph V} {ι : Type*} {π : ι → V → V} {J : Finset V} {φ : V → ι}

/-- A triangle at `v` through a point `b` of `p` is the triangle of `b`. -/
theorem tri_mem (hπ : ∀ i a, π i (π i a) = a) {v : V} {p : Sym2 V}
    (h : tri G π J φ v p) {b : V} (hb : b ∈ p) : cov G π J φ v b ∧ p = s(b, π (φ v) b) := by
  obtain ⟨a, ⟨hJ, hne, h1, h2⟩, rfl⟩ := h
  rcases Sym2.mem_iff.1 hb with rfl | rfl
  · exact ⟨⟨hJ, hne, h1, h2⟩, rfl⟩
  · refine ⟨⟨hJ, ?_, h2, ?_⟩, ?_⟩
    · rw [hπ]; exact hne.symm
    · rw [hπ]; exact h1
    · rw [hπ]; exact Sym2.eq_swap

/-- At most one vertex of `J` makes a given pair a triangle. -/
theorem tri_unique (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    {v w : V} {p : Sym2 V} (hv : tri G π J φ v p) (hw : tri G π J φ w p) : v = w := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨hb, he⟩ := tri_mem hπ hw (Sym2.mem_mk_left a _)
  have h' : π (φ v) a = π (φ w) a := by
    rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h ha.2.1
  exact hφ ha.1 hb.1 (hdisj _ _ a h' ha.2.1)

/-- Membership in the part of `p`: the points of `p` in `S`, and the vertex making it a triangle. -/
theorem mem_part {S : Finset V} (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {p : Sym2 V} {x : V} :
    x ∈ part G π J φ S p ↔ (x ∈ S ∧ x ∈ p) ∨ (x ∉ S ∧ tri G π J φ x p) := by
  unfold part
  split_ifs with h
  · have hc := h.choose_spec
    have hcS : h.choose ∉ S := hJ _ (by obtain ⟨a, ha, -⟩ := hc; exact ha.1)
    rw [mem_insert, mem_filter]
    constructor
    · rintro (hx | hx)
      · exact Or.inr ⟨hx ▸ hcS, hx ▸ hc⟩
      · exact Or.inl hx
    · rintro (hx | ⟨-, hx⟩)
      · exact Or.inr hx
      · exact Or.inl (tri_unique hπ hdisj hφ hx hc)
  · rw [mem_filter]
    constructor
    · exact Or.inl
    · rintro (hx | ⟨-, hx⟩)
      · exact hx
      · exact absurd ⟨x, hx⟩ h

/-- A covered pair `s(a, π (φ v) a)` is loose. -/
theorem mem_loose_of_cov {S : Finset V} {𝒦 : Finset (Finset V)}
    (hπS : ∀ i, ∀ a ∈ S, π i a ∈ S)
    (hloose : ∀ i, ∀ a ∈ S, π i a ≠ a → ∀ K ∈ 𝒦, ¬ (a ∈ K ∧ π i a ∈ K)) {v a : V} (ha : a ∈ S)
    (h : cov G π J φ v a) : s(a, π (φ v) a) ∈ loose S 𝒦 := by
  simp only [loose, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
  exact ⟨⟨ha, hπS _ a ha⟩, fun e => h.2.1 e.symm, fun K hK => hloose _ a ha h.2.1 K hK⟩

/-- A loose pair is not inside a big clique. -/
theorem not_mem_of_loose {S : Finset V} {𝒦 : Finset (Finset V)} {u v : V}
    (h : s(u, v) ∈ loose S 𝒦) {K : Finset V} (hK : K ∈ 𝒦) (hu : u ∈ K) (hv : v ∈ K) : False := by
  simp only [loose, mem_filter] at h
  exact h.2.2 K hK (mk_mem_sym2_iff.2 ⟨hu, hv⟩)

/-- Membership in the frame: a big clique, the part of a loose pair, or an uncovered edge. -/
theorem mem_frameP [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)} {s : Finset V} :
    s ∈ frameP G π J φ S 𝒦 ↔ (s ∈ 𝒦 ∧ 2 ≤ #s) ∨ (∃ p ∈ loose S 𝒦, part G π J φ S p = s) ∨
      ∃ v ∉ S, ∃ a ∈ S, (G.Adj v a ∧ ¬ cov G π J φ v a) ∧ {v, a} = s := by
  simp [frameP, and_assoc]

/-- A part through two points `u ≠ v` of `S` is a big clique or the part of their loose pair. -/
theorem frameP_inS [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)}
    (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {s : Finset V} (hs : s ∈ frameP G π J φ S 𝒦) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hus : u ∈ s) (hvs : v ∈ s) :
    s ∈ 𝒦 ∨ (s(u, v) ∈ loose S 𝒦 ∧ s = part G π J φ S s(u, v)) := by
  rcases mem_frameP.1 hs with ⟨hK, -⟩ | ⟨p, hp, rfl⟩ | ⟨w, hw, a, ha, -, rfl⟩
  · exact Or.inl hK
  · have hup : u ∈ p := by
      rcases (mem_part hπ hdisj hφ hJ).1 hus with h | h
      exacts [h.2, absurd hu h.1]
    have hvp : v ∈ p := by
      rcases (mem_part hπ hdisj hφ hJ).1 hvs with h | h
      exacts [h.2, absurd hv h.1]
    have := (Sym2.mem_and_mem_iff huv).1 ⟨hup, hvp⟩
    subst this
    exact Or.inr ⟨hp, rfl⟩
  · exfalso
    simp only [mem_insert, mem_singleton] at hus hvs
    rcases hus with rfl | rfl
    · exact hw hu
    rcases hvs with rfl | rfl
    · exact hw hv
    · exact huv rfl

/-- A part through `u ∉ S` and `v ∈ S` is the triangle of `v` at `u`, or the edge `{u, v}`. -/
theorem frameP_out [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)}
    (h𝒦S : ∀ K ∈ 𝒦, K ⊆ S) (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {s : Finset V} (hs : s ∈ frameP G π J φ S 𝒦) {u v : V}
    (hu : u ∉ S) (hv : v ∈ S) (hus : u ∈ s) (hvs : v ∈ s) :
    (cov G π J φ u v ∧ s = part G π J φ S s(v, π (φ u) v)) ∨
      (¬ cov G π J φ u v ∧ s = {u, v}) := by
  rcases mem_frameP.1 hs with ⟨hK, -⟩ | ⟨p, hp, rfl⟩ | ⟨w, hw, a, ha, ⟨-, hc⟩, rfl⟩
  · exact absurd (h𝒦S s hK hus) hu
  · have hu' : tri G π J φ u p := by
      rcases (mem_part hπ hdisj hφ hJ).1 hus with h | h
      exacts [absurd h.1 hu, h.2]
    have hvp : v ∈ p := by
      rcases (mem_part hπ hdisj hφ hJ).1 hvs with h | h
      exacts [h.2, absurd hv h.1]
    obtain ⟨hc, rfl⟩ := tri_mem hπ hu' hvp
    exact Or.inl ⟨hc, rfl⟩
  · simp only [mem_insert, mem_singleton] at hus hvs
    rcases hus with rfl | rfl
    · rcases hvs with rfl | rfl
      · exact absurd hv hw
      · exact Or.inr ⟨hc, rfl⟩
    · exact absurd ha hu

/-- Every part of the frame has at least two vertices and is a clique. -/
theorem frameP_clique [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)}
    (hS : G.IsClique (S : Set V)) (h𝒦S : ∀ K ∈ 𝒦, K ⊆ S) (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {s : Finset V} (hs : s ∈ frameP G π J φ S 𝒦) :
    2 ≤ #s ∧ G.IsClique (s : Set V) := by
  rcases mem_frameP.1 hs with ⟨hK, h2⟩ | ⟨p, hp, rfl⟩ | ⟨w, hw, a, ha, ⟨hwa, -⟩, rfl⟩
  · exact ⟨h2, hS.subset (by exact_mod_cast h𝒦S s hK)⟩
  · induction p using Sym2.ind with
    | h a b =>
    have hp' := hp
    simp only [loose, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hp'
    obtain ⟨⟨ha, hb⟩, hab, -⟩ := hp'
    have hm := fun {x : V} => mem_part (G := G) (S := S) hπ hdisj hφ hJ (p := s(a, b)) (x := x)
    refine ⟨one_lt_card.2 ⟨a, hm.2 (Or.inl ⟨ha, Sym2.mem_mk_left _ _⟩), b,
      hm.2 (Or.inl ⟨hb, Sym2.mem_mk_right _ _⟩), hab⟩, ?_⟩
    intro x hx y hy hxy
    rcases hm.1 hx with ⟨hxS, hxp⟩ | ⟨hxS, hxt⟩ <;>
      rcases hm.1 hy with ⟨hyS, hyp⟩ | ⟨hyS, hyt⟩
    · exact hS hxS hyS hxy
    · exact ((tri_mem hπ hyt hxp).1.2.2.1).symm
    · exact (tri_mem hπ hxt hyp).1.2.2.1
    · exact absurd (tri_unique hπ hdisj hφ hxt hyt) hxy
  · have hne : w ≠ a := fun h => hw (h ▸ ha)
    refine ⟨(card_pair hne).ge, ?_⟩
    rw [coe_pair]
    exact isClique_pair.2 fun _ => hwa

/-- Every edge lies in some part of the frame. -/
theorem frameP_cover [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)}
    (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hπ : ∀ i a, π i (π i a) = a)
    (hπS : ∀ i, ∀ a ∈ S, π i a ∈ S)
    (hloose : ∀ i, ∀ a ∈ S, π i a ≠ a → ∀ K ∈ 𝒦, ¬ (a ∈ K ∧ π i a ∈ K))
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {u v : V} (huv : G.Adj u v) :
    ∃ s ∈ frameP G π J φ S 𝒦, u ∈ s ∧ v ∈ s := by
  have hm := fun {p : Sym2 V} {x : V} =>
    mem_part (G := G) (S := S) hπ hdisj hφ hJ (p := p) (x := x)
  have hout : ∀ x y, x ∉ S → y ∈ S → G.Adj x y →
      ∃ s ∈ frameP G π J φ S 𝒦, x ∈ s ∧ y ∈ s := by
    intro x y hx hy hxy
    by_cases hc : cov G π J φ x y
    · exact ⟨_, mem_frameP.2 (Or.inr (Or.inl ⟨_, mem_loose_of_cov hπS hloose hy hc, rfl⟩)),
        hm.2 (Or.inr ⟨hx, y, hc, rfl⟩), hm.2 (Or.inl ⟨hy, Sym2.mem_mk_left _ _⟩)⟩
    · exact ⟨_, mem_frameP.2 (Or.inr (Or.inr ⟨x, hx, y, hy, ⟨hxy, hc⟩, rfl⟩)),
        mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · by_cases hK : ∃ K ∈ 𝒦, u ∈ K ∧ v ∈ K
    · obtain ⟨K, hK, huK, hvK⟩ := hK
      exact ⟨K, mem_frameP.2 (Or.inl ⟨hK, one_lt_card.2 ⟨u, huK, v, hvK, huv.ne⟩⟩), huK, hvK⟩
    · have hl : s(u, v) ∈ loose S 𝒦 := by
        simp only [loose, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
        exact ⟨⟨hu, hv⟩, huv.ne, fun K hK' h => hK ⟨K, hK', h⟩⟩
      exact ⟨_, mem_frameP.2 (Or.inr (Or.inl ⟨_, hl, rfl⟩)),
        hm.2 (Or.inl ⟨hu, Sym2.mem_mk_left _ _⟩), hm.2 (Or.inl ⟨hv, Sym2.mem_mk_right _ _⟩)⟩
  · obtain ⟨s, hs, h1, h2⟩ := hout v u hv hu huv.symm
    exact ⟨s, hs, h2, h1⟩
  · exact hout u v hu hv huv
  · exact absurd huv (hI u hu v hv)

/-- Two parts of the frame through the same edge are equal. -/
theorem frameP_unique [DecidableRel G.Adj] {S : Finset V} {𝒦 : Finset (Finset V)}
    (h𝒦S : ∀ K ∈ 𝒦, K ⊆ S) (h𝒦 : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → #(K ∩ K') ≤ 1)
    (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hπ : ∀ i a, π i (π i a) = a)
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j) (hφ : Set.InjOn φ J)
    (hJ : ∀ v ∈ J, v ∉ S) {u v : V} (huv : G.Adj u v) {s t : Finset V}
    (hs : s ∈ frameP G π J φ S 𝒦) (ht : t ∈ frameP G π J φ S 𝒦)
    (hus : u ∈ s) (hvs : v ∈ s) (hut : u ∈ t) (hvt : v ∈ t) : s = t := by
  have hout : ∀ x y, x ∉ S → y ∈ S → x ∈ s → y ∈ s → x ∈ t → y ∈ t → s = t := by
    intro x y hx hy hxs hys hxt hyt
    rcases frameP_out h𝒦S hπ hdisj hφ hJ hs hx hy hxs hys with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
      rcases frameP_out h𝒦S hπ hdisj hφ hJ ht hx hy hxt hyt with ⟨hc', rfl⟩ | ⟨hc', rfl⟩
    · rfl
    · exact absurd hc hc'
    · exact absurd hc' hc
    · rfl
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hne := huv.ne
    rcases frameP_inS hπ hdisj hφ hJ hs hu hv hne hus hvs with hK | ⟨hl, rfl⟩ <;>
      rcases frameP_inS hπ hdisj hφ hJ ht hu hv hne hut hvt with hK' | ⟨hl', rfl⟩
    · by_contra hst
      have h1 := h𝒦 s hK t hK' hst
      have h2 : 1 < #(s ∩ t) :=
        one_lt_card.2 ⟨u, mem_inter.2 ⟨hus, hut⟩, v, mem_inter.2 ⟨hvs, hvt⟩, hne⟩
      omega
    · exact (not_mem_of_loose hl' hK hus hvs).elim
    · exact (not_mem_of_loose hl hK' hut hvt).elim
    · rfl
  · exact hout v u hv hu hvs hus hvt hut
  · exact hout u v hu hv hus hvs hut hvt
  · exact absurd huv (hI u hu v hv)

/-- The number of parts: big cliques, loose pairs, and the uncovered edges at each `v ∉ S`. -/
theorem card_frameP_le [DecidableRel G.Adj] (S : Finset V) (𝒦 : Finset (Finset V)) :
    #(frameP G π J φ S 𝒦) ≤
      #𝒦 + #(loose S 𝒦) + ∑ v ∈ Sᶜ, #{a ∈ S | G.Adj v a ∧ ¬ cov G π J φ v a} := by
  unfold frameP
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
    (add_le_add (card_le_card (filter_subset _ _)) card_image_le)) ?_)
  exact card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)

/-- At `v ∈ J`, the uncovered edges plus the excess are at most the degree plus the fixed
points of `π (φ v)`: neighbours whose partner is not a neighbour inject into `S \ N(v)`. -/
theorem uncov_add_ex [DecidableRel G.Adj] {S : Finset V} (hπ : ∀ i a, π i (π i a) = a)
    (hπS : ∀ i, ∀ a ∈ S, π i a ∈ S) {v : V} (hv : v ∈ J) :
    #{a ∈ S | G.Adj v a ∧ ¬ cov G π J φ v a} + ex G S v ≤ deg G S v + fix π S (φ v) := by
  have h := card_unpaired_add S {a ∈ S | G.Adj v a} (filter_subset _ _) (π (φ v)) (hπ _)
    (hπS _)
  have hsub : {a ∈ S | G.Adj v a ∧ ¬ cov G π J φ v a} ⊆
      {a ∈ {a ∈ S | G.Adj v a} | π (φ v) a = a ∨ π (φ v) a ∉ {a ∈ S | G.Adj v a}} := by
    intro a ha
    simp only [mem_filter] at ha ⊢
    obtain ⟨haS, hva, hc⟩ := ha
    unfold cov at hc
    refine ⟨⟨haS, hva⟩, ?_⟩
    by_cases h1 : π (φ v) a = a
    · exact Or.inl h1
    · exact Or.inr fun h2 => hc ⟨hv, h1, hva, h2.2⟩
  have := card_le_card hsub
  unfold ex deg fix
  omega

end frame_lemmas

theorem frame (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (𝒦 : Finset (Finset V)) (h𝒦S : ∀ K ∈ 𝒦, K ⊆ S)
    (h𝒦 : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → #(K ∩ K') ≤ 1)
    {ι : Type*} [DecidableEq ι] (π : ι → V → V) (hπ : ∀ i a, π i (π i a) = a)
    (hπS : ∀ i, ∀ a ∈ S, π i a ∈ S)
    (hloose : ∀ i, ∀ a ∈ S, π i a ≠ a → ∀ K ∈ 𝒦, ¬ (a ∈ K ∧ π i a ∈ K))
    (hdisj : ∀ i j a, π i a = π j a → π i a ≠ a → i = j)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (φ : V → ι) (hφ : Set.InjOn φ J) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      #P + ∑ v ∈ J, ex G S v ≤
        #𝒦 + #(loose S 𝒦) + ∑ v ∈ Sᶜ, deg G S v + ∑ v ∈ J, fix π S (φ v) := by
  refine ⟨frameP G π J φ S 𝒦, isCliqueEdgePartition_of
    (fun s hs => frameP_clique hS h𝒦S hπ hdisj hφ hJ hs)
    (fun u v huv => frameP_cover hI hπ hπS hloose hdisj hφ hJ huv)
    (fun u v huv s hs t ht => frameP_unique h𝒦S h𝒦 hI hπ hdisj hφ hJ huv hs ht), ?_⟩
  have hc := card_frameP_le (G := G) (π := π) (J := J) (φ := φ) S 𝒦
  have hJS : J ⊆ Sᶜ := fun v hv => mem_compl.2 (hJ v hv)
  have key : ∑ v ∈ Sᶜ, (#{a ∈ S | G.Adj v a ∧ ¬ cov G π J φ v a} +
      if v ∈ J then ex G S v else 0) ≤
      ∑ v ∈ Sᶜ, (deg G S v + if v ∈ J then fix π S (φ v) else 0) := by
    apply sum_le_sum
    intro v _
    split_ifs with hv
    · exact uncov_add_ex hπ hπS hv
    · simp only [add_zero, deg]
      exact card_le_card fun a ha => by
        simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 hJS] at key
  omega

/-! ### Section 3: the three instances -/

theorem instA (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      #P ≤ 1 + ∑ v ∈ Sᶜ, deg G S v := by
  sorry

theorem instB (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (hJk : #J ≤ #S / 2) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      4 * (#P + ∑ v ∈ J, ex G S v) ≤ 8 + #S ^ 2 + 4 * #S + 4 * ∑ v ∈ Sᶜ, deg G S v := by
  sorry

theorem instC (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (hJk : #J ≤ #S) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      2 * (#P + ∑ v ∈ J, ex G S v) ≤ #S ^ 2 + 2 * #S + 2 * ∑ v ∈ Sᶜ, deg G S v := by
  sorry

/-! ### Section 4: averaging -/

/-- A `j`-subset carrying at least its share `j / #s` of the total weight. -/
theorem exists_subset_avg {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℕ) (j : ℕ)
    (hj : j ≤ #s) : ∃ J ⊆ s, #J = j ∧ j * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ J, w x := by
  sorry

/-! ### Section 5: arithmetic -/

theorem arith (k m : ℕ) (D T : ℝ) (hD : 2 * D ≤ m * k + T) (hT0 : 0 ≤ T) (hT : T ≤ m * k) :
    let b : ℝ := 3 * ((k : ℝ) + m) ^ 2 / 16 + ((k : ℝ) + m) + 2
    1 + D ≤ b ∨
      2 + (k : ℝ) ^ 2 / 4 + k + D - ((min (k / 2) m : ℕ) : ℝ) / m * T ≤ b ∨
      (k : ℝ) ^ 2 / 2 + k + D - ((min k m : ℕ) : ℝ) / m * T ≤ b := by
  sorry

/-! ### Section 6: assembly -/

theorem erdos_81_split : ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsSplitGraph →
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      (P.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 / 16 + C * n := by
  sorry

example : type_of% @erdos_81_split = type_of% @Erdos81.erdos_81.variants.split := rfl

end Erdos81Split
