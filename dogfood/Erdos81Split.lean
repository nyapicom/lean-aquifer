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

Next: Finish (verify, memo, log, Palomar check)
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

open Classical in
/-- Transport of a family of maps `σ i` on `α` to `V` along an embedding `e`: points outside the
range of `e` are fixed. -/
noncomputable def tr {α ι : Type*} (e : α ↪ V) (σ : ι → α → α) (i : ι) (v : V) : V :=
  if h : ∃ a, e a = v then e (σ i h.choose) else v

section tr_lemmas
variable {α ι : Type*} (e : α ↪ V) (σ : ι → α → α)

/-- On the range of `e` the transported map is `σ i`. -/
theorem tr_apply (i : ι) (a : α) : tr e σ i (e a) = e (σ i a) := by
  unfold tr
  split_ifs with h
  · rw [e.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

/-- Off the range of `e` the transported map is the identity. -/
theorem tr_of_not {i : ι} {v : V} (h : ¬ ∃ a, e a = v) : tr e σ i v = v := by
  unfold tr
  split_ifs
  rfl

/-- The transported maps are involutions if the `σ i` are. -/
theorem tr_invol (hσ : ∀ i a, σ i (σ i a) = a) (i : ι) (v : V) :
    tr e σ i (tr e σ i v) = v := by
  by_cases h : ∃ a, e a = v
  · obtain ⟨a, rfl⟩ := h
    rw [tr_apply, tr_apply, hσ]
  · rw [tr_of_not e σ h, tr_of_not e σ h]

/-- The transported maps keep `S ⊇ range e`. -/
theorem tr_mem {S : Finset V} (heS : ∀ a, e a ∈ S) (i : ι) {v : V} (hv : v ∈ S) :
    tr e σ i v ∈ S := by
  by_cases h : ∃ a, e a = v
  · obtain ⟨a, rfl⟩ := h
    rw [tr_apply]; exact heS _
  · rw [tr_of_not e σ h]; exact hv

/-- Two transported maps moving a point to the same place are equal if this holds for `σ`. -/
theorem tr_disj (hσd : ∀ i j a, σ i a = σ j a → σ i a ≠ a → i = j) (i j : ι) (v : V)
    (h1 : tr e σ i v = tr e σ j v) (h2 : tr e σ i v ≠ v) : i = j := by
  by_cases h : ∃ a, e a = v
  · obtain ⟨a, rfl⟩ := h
    rw [tr_apply, tr_apply] at h1
    rw [tr_apply] at h2
    exact hσd i j a (e.injective h1) (fun h => h2 (congrArg e h))
  · exact absurd (tr_of_not e σ h) h2

/-- Fixed points of a transported map in `S ⊇ range e`: those outside the range, plus those
of `σ i`. -/
theorem fix_tr_le [Fintype α] [DecidableEq α] {S : Finset V} (heS : ∀ a, e a ∈ S) (i : ι) :
    fix (tr e σ) S i ≤ #S - Fintype.card α + #{a | σ i a = a} := by
  have hsub : {v ∈ S | tr e σ i v = v} ⊆
      (S \ univ.map e) ∪ ({a | σ i a = a} : Finset α).map e := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_sdiff, mem_map, mem_map]
    by_cases h : ∃ a, e a = v
    · obtain ⟨a, rfl⟩ := h
      rw [tr_apply] at hv
      exact Or.inr ⟨a, mem_filter.2 ⟨mem_univ _, e.injective hv.2⟩, rfl⟩
    · exact Or.inl ⟨hv.1, fun ⟨a, _, ha⟩ => h ⟨a, ha⟩⟩
  have hm : univ.map e ⊆ S := fun v hv => by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hv; exact heS a
  unfold fix
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ = _ := by rw [card_sdiff_of_subset hm, card_map, card_map, card_univ]

end tr_lemmas

/-- `frame` with the classes transported from `σ` on `α` along an embedding `e` into `S`. -/
theorem frame_emb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (𝒦 : Finset (Finset V)) (h𝒦S : ∀ K ∈ 𝒦, K ⊆ S)
    (h𝒦 : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → #(K ∩ K') ≤ 1)
    {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] (e : α ↪ V)
    (heS : ∀ a, e a ∈ S) (σ : ι → α → α) (hσ : ∀ i a, σ i (σ i a) = a)
    (hσd : ∀ i j a, σ i a = σ j a → σ i a ≠ a → i = j)
    (hloose : ∀ i a, σ i a ≠ a → ∀ K ∈ 𝒦, ¬ (e a ∈ K ∧ e (σ i a) ∈ K))
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (φ : V → ι) (hφ : Set.InjOn φ J) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      #P + ∑ v ∈ J, ex G S v ≤ #𝒦 + #(loose S 𝒦) + ∑ v ∈ Sᶜ, deg G S v +
        ∑ v ∈ J, (#S - Fintype.card α + #{a | σ (φ v) a = a}) := by
  have hl : ∀ i, ∀ v ∈ S, tr e σ i v ≠ v → ∀ K ∈ 𝒦, ¬ (v ∈ K ∧ tr e σ i v ∈ K) := by
    intro i v _ hne K hK
    by_cases h : ∃ a, e a = v
    · obtain ⟨a, rfl⟩ := h
      rw [tr_apply] at hne ⊢
      exact hloose i a (fun h => hne (congrArg e h)) K hK
    · exact absurd (tr_of_not e σ h) hne
  obtain ⟨P, hP, hb⟩ := frame G S hS hI 𝒦 h𝒦S h𝒦 (tr e σ) (tr_invol e σ hσ)
    (fun i a ha => tr_mem e σ heS i ha) hl (tr_disj e σ hσd) J hJ φ hφ
  exact ⟨P, hP, hb.trans (Nat.add_le_add_left (sum_le_sum fun v _ => fix_tr_le e σ heS _) _)⟩

/-- An injective labelling of `J` by `some` of `Fin n` when `#J ≤ n`. -/
theorem exists_label (J : Finset V) {n : ℕ} (h : #J ≤ n) :
    ∃ φ : V → Option (Fin n), Set.InjOn φ J ∧ ∀ v ∈ J, φ v ≠ none := by
  refine ⟨fun v => if hv : v ∈ J then some (Fin.castLE h (J.equivFin ⟨v, hv⟩)) else none,
    ?_, ?_⟩
  · intro v hv w hw hvw
    simp only [mem_coe.1 hv, mem_coe.1 hw, dite_true, Option.some_inj] at hvw
    exact congrArg Subtype.val (J.equivFin.injective (Fin.castLE_injective h hvw))
  · intro v hv; simp [hv]

/-- `x ↦ c - x` is an involution of `Fin n` (any `n`, including `0`). -/
theorem fin_sub_sub {n : ℕ} (c x : Fin n) : c - (c - x) = x := by
  cases n
  · exact x.elim0
  · exact sub_sub_cancel c x

/-- Cancellation `c - x = c' - x ↔ c = c'` in `Fin n` (any `n`). -/
@[simp] theorem fin_sub_left_inj {n : ℕ} (c c' x : Fin n) : c - x = c' - x ↔ c = c' := by
  cases n
  · exact x.elim0
  · exact sub_left_inj

/-- `∑ c, #{x | c - x = x} = n` on `Fin n`: each `x` is fixed by exactly `c = x + x`. -/
theorem sum_card_fix_sub (n : ℕ) : ∑ c : Fin n, #{x : Fin n | c - x = x} = n := by
  cases n
  · simp
  · simp only [card_filter]
    rw [sum_comm]
    simp [sub_eq_iff_eq_add]

/-- Classes `x ↦ c - x` on `Fin n` (instance C), with `none` the identity. -/
def cRefl (n : ℕ) : Option (Fin n) → Fin n → Fin n
  | none, x => x
  | some c, x => c - x

/-- Each class `cRefl n i` is an involution. -/
theorem cRefl_invol {n : ℕ} : ∀ i x, cRefl n i (cRefl n i x) = x := by
  rintro (_ | c) x
  · rfl
  · exact fin_sub_sub c x

/-- Distinct classes `cRefl` never move a point to the same place. -/
theorem cRefl_disj {n : ℕ} : ∀ i j x, cRefl n i x = cRefl n j x → cRefl n i x ≠ x → i = j := by
  rintro (_ | c) (_ | c') x h1 h2
  · rfl
  · exact absurd rfl h2
  · exact absurd h1 h2
  · exact congrArg some ((fin_sub_left_inj c c' x).1 h1)

/-- Under an injective labelling by `some`, the classes `x ↦ c - x` fix at most `n` points in
total. -/
theorem sum_fix_cRefl_le {n : ℕ} (J : Finset V) (φ : V → Option (Fin n)) (hφ : Set.InjOn φ J)
    (hs : ∀ v ∈ J, φ v ≠ none) : ∑ v ∈ J, #{x | cRefl n (φ v) x = x} ≤ n := by
  rw [← sum_image (f := fun o => #{x | cRefl n o x = x}) hφ]
  calc _ ≤ ∑ o ∈ univ.image some, #{x | cRefl n o x = x} := by
        apply sum_le_sum_of_subset
        intro o ho
        obtain ⟨v, hv, rfl⟩ := mem_image.1 ho
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hs v hv)
        rw [hc]; exact mem_image_of_mem _ (mem_univ _)
    _ = ∑ c : Fin n, #{x : Fin n | c - x = x} := by
        rw [sum_image (fun _ _ _ _ h => Option.some_injective _ h)]; rfl
    _ = n := sum_card_fix_sub n

/-- Without big cliques the loose pairs are the `#S (#S - 1) / 2` non-diagonal pairs of `S`. -/
theorem card_loose_empty (S : Finset V) : 2 * #(loose S ∅) + #S ≤ #S ^ 2 := by
  have h1 : #(loose S ∅) ≤ (#S).choose 2 := by
    rw [← Sym2.card_image_offDiag]
    apply card_le_card
    intro p hp
    induction p using Sym2.ind with
    | h a b =>
    simp only [loose, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hp
    exact mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨hp.1.1, hp.1.2, hp.2.1⟩, rfl⟩
  have h2 : 2 * (#S).choose 2 = #S * (#S - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  rcases hk : #S with _ | k
  · rw [hk] at h1
    have : (0 : ℕ).choose 2 = 0 := rfl
    omega
  · rw [hk] at h1 h2
    have : (k + 1) * (k + 1 - 1) + (k + 1) = (k + 1) ^ 2 := by
      rw [Nat.add_sub_cancel]; ring
    omega

/-- Pairs of `S` inside neither `X` nor `S \ X` cross between them. -/
theorem card_loose_halves (S X : Finset V) : #(loose S {X, S \ X}) ≤ #X * #(S \ X) := by
  have hsub : loose S {X, S \ X} ⊆ (X ×ˢ (S \ X)).image (Function.uncurry Sym2.mk) := by
    intro p hp
    induction p using Sym2.ind with
    | h a b =>
    simp only [loose, mem_filter, mk_mem_sym2_iff, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq] at hp
    obtain ⟨⟨ha, hb⟩, -, hX', hY'⟩ := hp
    rw [mem_image]
    by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
    · exact absurd ⟨haX, hbX⟩ hX'
    · exact ⟨(a, b), mem_product.2 ⟨haX, mem_sdiff.2 ⟨hb, hbX⟩⟩, rfl⟩
    · exact ⟨(b, a), mem_product.2 ⟨hbX, mem_sdiff.2 ⟨ha, haX⟩⟩, Sym2.eq_swap⟩
    · exact absurd ⟨mem_sdiff.2 ⟨ha, haX⟩, mem_sdiff.2 ⟨hb, hbX⟩⟩ hY'
  calc #(loose S {X, S \ X})
    _ ≤ #((X ×ˢ (S \ X)).image (Function.uncurry Sym2.mk)) := card_le_card hsub
    _ ≤ #(X ×ˢ (S \ X)) := card_image_le
    _ = _ := card_product _ _

/-- Classes for two halves (instance B): `inl i ↔ inr (r - i)`, with `none` the identity. -/
def bSwap (h : ℕ) : Option (Fin h) → Fin h ⊕ Fin h → Fin h ⊕ Fin h
  | none, a => a
  | some r, Sum.inl i => Sum.inr (r - i)
  | some r, Sum.inr j => Sum.inl (r - j)

/-- Each class `bSwap h i` is an involution. -/
theorem bSwap_invol {h : ℕ} : ∀ i a, bSwap h i (bSwap h i a) = a := by
  rintro (_ | r) (i | j) <;> simp [bSwap, fin_sub_sub]

/-- Distinct classes `bSwap` never move a point to the same place. -/
theorem bSwap_disj {h : ℕ} :
    ∀ i j a, bSwap h i a = bSwap h j a → bSwap h i a ≠ a → i = j := by
  rintro (_ | r) (_ | r') (i | j) h1 h2 <;> simp_all [bSwap]

/-- The frame with halves `X = e (inl _)` and `S \ X` as big cliques and the classes `bSwap`. -/
theorem frame_halves (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) {h : ℕ}
    (e : Fin h ⊕ Fin h ↪ V) (heS : ∀ a, e a ∈ S)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (hJh : #J ≤ h) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      #P + ∑ v ∈ J, ex G S v ≤
        2 + h * (#S - h) + ∑ v ∈ Sᶜ, deg G S v + #J * (#S - 2 * h) := by
  set X : Finset V := univ.map (Function.Embedding.inl.trans e) with hXdef
  have hmem : ∀ a, e a ∈ X ↔ a.isLeft := by
    intro a
    rw [hXdef, mem_map]
    cases a <;> simp
  have hXS : X ⊆ S := fun v hv => by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hv; exact heS _
  have hXc : #X = h := by rw [hXdef, card_map, card_univ, Fintype.card_fin]
  obtain ⟨φ, hφ, hs⟩ := exists_label J hJh
  obtain ⟨P, hP, hb⟩ := frame_emb G S hS hI {X, S \ X} (by
      simp only [mem_insert, mem_singleton]
      rintro K (rfl | rfl)
      exacts [hXS, sdiff_subset]) (by
      simp only [mem_insert, mem_singleton]
      rintro K (rfl | rfl) K' (rfl | rfl) hne <;> simp_all)
    e heS (bSwap h) bSwap_invol bSwap_disj (by
      rintro (_ | r) a hne K hK
      · exact absurd rfl hne
      simp only [mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl <;> cases a <;> simp [bSwap, hmem, heS]) J hJ φ hφ
  refine ⟨P, hP, hb.trans ?_⟩
  have h1 : #({X, S \ X} : Finset (Finset V)) ≤ 2 := card_le_two
  have h2 := card_loose_halves S X
  have h3 : ∑ v ∈ J, (#S - Fintype.card (Fin h ⊕ Fin h) + #{a | bSwap h (φ v) a = a}) =
      #J * (#S - 2 * h) := by
    rw [sum_congr rfl fun v hv => ?_, sum_const, smul_eq_mul]
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (hs v hv)
    have : ({a | bSwap h (φ v) a = a} : Finset (Fin h ⊕ Fin h)) = ∅ := by
      ext a; cases a <;> simp [hr, bSwap]
    rw [this, card_empty, add_zero, Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [card_sdiff_of_subset hXS, hXc] at h2
  rw [h3]
  omega

/-- Instance A: `S` as one big clique, no classes. -/
theorem instA (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      #P ≤ 1 + ∑ v ∈ Sᶜ, deg G S v := by
  obtain ⟨P, hP, hb⟩ := frame G S hS hI {S} (by simp) (by simp) (fun (_ : Unit) => id)
    (fun _ _ => rfl) (fun _ _ ha => ha) (fun _ _ _ h => absurd rfl h) (fun _ _ _ _ h => absurd rfl h)
    ∅ (by simp) (fun _ => ()) (by simp)
  have hl : loose S {S} = ∅ := by
    ext p
    simp only [loose, mem_filter, mem_singleton, forall_eq, notMem_empty, iff_false]
    exact fun h => h.2.2 h.1
  refine ⟨P, hP, ?_⟩
  simpa [hl] using hb

/-- Instance B: halves of `S` as big cliques, cross pairs `x_i ↔ y_{r - i}` over `Fin (#S / 2)`. -/
theorem instB (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (hJk : #J ≤ #S / 2) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      4 * (#P + ∑ v ∈ J, ex G S v) ≤ 8 + #S ^ 2 + 4 * #S + 4 * ∑ v ∈ Sᶜ, deg G S v := by
  have hle : #S / 2 + #S / 2 ≤ #S := by omega
  let e : Fin (#S / 2) ⊕ Fin (#S / 2) ↪ V :=
    (finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb hle)).trans
      (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  obtain ⟨P, hP, hb⟩ := frame_halves G S hS hI e (fun a => (S.equivFin.symm _).2) J hJ hJk
  refine ⟨P, hP, ?_⟩
  set k := #S
  set h := k / 2
  have hJ1 : #J * (k - 2 * h) ≤ h :=
    (Nat.mul_le_mul_left _ (show k - 2 * h ≤ 1 by omega)).trans (by simpa using hJk)
  have hsq : 4 * (h * (k - h)) ≤ k ^ 2 := by
    obtain ⟨r, hr, hk⟩ : ∃ r, r ≤ 1 ∧ k = 2 * h + r := ⟨k % 2, by omega, by omega⟩
    rw [show k - h = h + r by omega, hk]
    nlinarith [Nat.zero_le (r * r)]
  omega

/-- Instance C: no big cliques, classes `x ↦ c - x` over `Fin #S`. -/
theorem instC (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (J : Finset V) (hJ : ∀ v ∈ J, v ∉ S) (hJk : #J ≤ #S) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      2 * (#P + ∑ v ∈ J, ex G S v) ≤ #S ^ 2 + 2 * #S + 2 * ∑ v ∈ Sᶜ, deg G S v := by
  obtain ⟨φ, hφ, hs⟩ := exists_label J hJk
  obtain ⟨P, hP, hb⟩ := frame_emb G S hS hI ∅ (by simp) (by simp)
    (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
    (fun a => (S.equivFin.symm a).2) (cRefl #S) cRefl_invol cRefl_disj (by simp) J hJ φ hφ
  refine ⟨P, hP, ?_⟩
  have h1 := sum_fix_cRefl_le J φ hφ hs
  have h2 := card_loose_empty S
  simp only [Fintype.card_fin, Nat.sub_self, zero_add, card_empty] at hb
  omega

/-! ### Section 4: averaging -/

/-- A minimum-weight point `x` of a nonempty `J`: the rest of `J` weighs at least `(#J - 1) w x`. -/
theorem exists_erase_avg {α : Type*} [DecidableEq α] (J : Finset α) (w : α → ℕ)
    (hJ : J.Nonempty) : ∃ x ∈ J, (#J - 1) * w x ≤ ∑ y ∈ J.erase x, w y := by
  obtain ⟨x, hx, hmin⟩ := J.exists_min_image w hJ
  refine ⟨x, hx, ?_⟩
  have := Finset.card_nsmul_le_sum (J.erase x) w (w x)
    (fun y hy => hmin y (Finset.mem_of_mem_erase hy))
  rwa [card_erase_of_mem hx, smul_eq_mul] at this

/-- A `j`-subset carrying at least its share `j / #s` of the total weight. -/
theorem exists_subset_avg {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℕ) (j : ℕ)
    (hj : j ≤ #s) : ∃ J ⊆ s, #J = j ∧ j * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ J, w x := by
  -- downward from `J = s`, dropping a minimum-weight point each time
  suffices h : ∀ i ≤ #s, ∃ J ⊆ s, #J = #s - i ∧ (#s - i) * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ J, w x by
    obtain ⟨J, hJs, hJ, h⟩ := h (#s - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at hJ h
    exact ⟨J, hJs, hJ, h⟩
  intro i
  induction i with
  | zero => exact fun _ => ⟨s, subset_refl _, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨J, hJs, hJ, hle⟩ := ih (by omega)
    obtain ⟨x, hx, hxw⟩ := exists_erase_avg J w (card_pos.mp (by omega))
    refine ⟨J.erase x, (erase_subset _ _).trans hJs, by rw [card_erase_of_mem hx]; omega, ?_⟩
    have hsum := add_sum_erase J w hx
    set j := #s - (i + 1)
    have hj1 : #s - i = j + 1 := by omega
    rw [hJ, hj1, Nat.add_sub_cancel] at hxw
    rw [hj1] at hle
    -- `(j + 1) ∑_{J - x} ≥ j ∑_J`, so `(j + 1) j W ≤ j #s ∑_J ≤ (j + 1) #s ∑_{J - x}`
    have key : j * ∑ y ∈ J, w y ≤ (j + 1) * ∑ y ∈ J.erase x, w y := by
      rw [← hsum]; nlinarith
    have : (j + 1) * (j * ∑ x ∈ s, w x) ≤ (j + 1) * (#s * ∑ y ∈ J.erase x, w y) := by
      calc (j + 1) * (j * ∑ x ∈ s, w x) = j * ((j + 1) * ∑ x ∈ s, w x) := by ring
        _ ≤ j * (#s * ∑ y ∈ J, w y) := Nat.mul_le_mul_left _ hle
        _ = #s * (j * ∑ y ∈ J, w y) := by ring
        _ ≤ #s * ((j + 1) * ∑ y ∈ J.erase x, w y) := Nat.mul_le_mul_left _ key
        _ = (j + 1) * (#s * ∑ y ∈ J.erase x, w y) := by ring
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos j)

/-! ### Section 5: arithmetic -/

/-- Section 5, case `m ≤ h` (`h = k / 2`, so `#J = m` in B): `A + B` cancels `T`;
with `2 D ≤ m k + T`, one of A, B is at most `3 (k + m)² / 16 + (k + m) + 2`. -/
theorem arith_case1 (k m D T : ℝ) (hk : 0 ≤ k) (hm : 0 ≤ m) (hD : 2 * D ≤ m * k + T) :
    1 + D ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 ∨
      2 + k ^ 2 / 4 + k + D - T ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 := by
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (k - m)]

/-- Section 5, case `h < m ≤ 2 h` (`#J = h` in B, `y = h T / m`): `(2h - m) A + m B`
cancels `T`; the rest is `(3h/8)(2h - m)² + …` for `2 h ≤ k ≤ 2 h + 1`. -/
theorem arith_case2 (k h m D T y : ℝ) (hh : 1 ≤ h) (hk1 : 2 * h ≤ k) (hk2 : k ≤ 2 * h + 1)
    (hm : 0 < m) (hm2 : m ≤ 2 * h) (hy : m * y = h * T) (hD : 2 * D ≤ m * k + T) :
    1 + D ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 ∨
      2 + k ^ 2 / 4 + k + D - y ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left hA.le (by linarith : (0:ℝ) ≤ 2 * h - m)
  have e2 := mul_lt_mul_of_pos_left hB hm
  have e3 := mul_le_mul_of_nonneg_left hD (by linarith : (0:ℝ) ≤ h)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ h) (sq_nonneg (2 * h - m)),
    mul_nonneg (by linarith : (0:ℝ) ≤ k - 2 * h) (by linarith : (0:ℝ) ≤ h),
    mul_nonneg (by linarith : (0:ℝ) ≤ k - 2 * h) (by linarith : (0:ℝ) ≤ m),
    mul_nonneg (by linarith : (0:ℝ) ≤ 2 * h + 1 - k) (by linarith : (0:ℝ) ≤ h),
    mul_nonneg (by linarith : (0:ℝ) ≤ k - 2 * h) (by linarith : (0:ℝ) ≤ 2 * h - m),
    mul_nonneg (by linarith : (0:ℝ) ≤ h) (by linarith : (0:ℝ) ≤ 2 * h - m)]

/-- Section 5, case `k ≤ m ≤ 2 k` (`#J = k` in C, `z = k T / m`): `(2k - m) A + m C`
cancels `T`; the rest is `(3k/16)(k - m)² + …`. -/
theorem arith_case3 (k m D T z : ℝ) (hk : 0 ≤ k) (hm1 : k ≤ m) (hm2 : m ≤ 2 * k) (hm : 0 < m)
    (hz : m * z = k * T) (hD : 2 * D ≤ m * k + T) :
    1 + D ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 ∨
      k ^ 2 / 2 + k + D - z ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨hA, hC⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left hA.le (by linarith : (0:ℝ) ≤ 2 * k - m)
  have e2 := mul_lt_mul_of_pos_left hC hm
  have e3 := mul_le_mul_of_nonneg_left hD hk
  nlinarith [mul_nonneg hk (sq_nonneg (k - m)), mul_nonneg hk hm.le]

/-- Section 5, case `m > 2 k` (`#J = k` in C, `z = k T / m`): C increases in `T`, so its
value at `T = m k` bounds it: `k + m k - k²/2 ≤ 3 (k + m)² / 16 + (k + m) + 2`. -/
theorem arith_case4 (k m D T z : ℝ) (hk : 0 ≤ k) (hm : 2 * k < m) (hT : T ≤ m * k)
    (hz : m * z = k * T) (hD : 2 * D ≤ m * k + T) :
    k ^ 2 / 2 + k + D - z ≤ 3 * (k + m) ^ 2 / 16 + (k + m) + 2 := by
  have hm0 : 0 < m := by linarith
  have e := mul_le_mul_of_nonneg_right hT (by linarith : (0:ℝ) ≤ m - 2 * k)
  rw [← mul_le_mul_iff_of_pos_left hm0]
  nlinarith [mul_nonneg hm0.le (sq_nonneg (3 * m - 5 * k)), mul_nonneg hm0.le (sq_nonneg k)]

theorem arith (k m : ℕ) (D T : ℝ) (hD : 2 * D ≤ m * k + T) (hT0 : 0 ≤ T) (hT : T ≤ m * k) :
    let b : ℝ := 3 * ((k : ℝ) + m) ^ 2 / 16 + ((k : ℝ) + m) + 2
    1 + D ≤ b ∨
      2 + (k : ℝ) ^ 2 / 4 + k + D - ((min (k / 2) m : ℕ) : ℝ) / m * T ≤ b ∨
      (k : ℝ) ^ 2 / 2 + k + D - ((min k m : ℕ) : ℝ) / m * T ≤ b := by
  intro b
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · left
    simp only [Nat.cast_zero, zero_mul, zero_add] at hD hT
    simp only [b]
    nlinarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set h := k / 2 with hh
  have hk1 : 2 * h ≤ k := by omega
  have hk2 : k ≤ 2 * h + 1 := by omega
  have hk1R : 2 * (h : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2R : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hk2
  rcases le_or_gt m h with c1 | c1
  · rw [min_eq_right c1, min_eq_right (by omega : m ≤ k), div_self hmR.ne', one_mul]
    rcases arith_case1 k m D T hk0 hmR.le hD with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  rcases le_or_gt m (2 * h) with c2 | c2
  · rw [min_eq_left c1.le]
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have c2R : (m : ℝ) ≤ 2 * h := by exact_mod_cast c2
    rcases arith_case2 k h m D T ((h : ℝ) / m * T) hh1 hk1R hk2R hmR c2R
      (by field_simp) hD with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  rw [min_eq_left (by omega : k ≤ m)]
  have hz : (m : ℝ) * ((k : ℝ) / m * T) = k * T := by field_simp
  rcases le_or_gt m (2 * k) with c3 | c3
  · have c3a : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    have c3b : (m : ℝ) ≤ 2 * k := by exact_mod_cast c3
    rcases arith_case3 k m D T _ hk0 c3a c3b hmR hz hD with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · have c4 : 2 * (k : ℝ) < m := by exact_mod_cast c3
    exact Or.inr (Or.inr (arith_case4 k m D T _ hk0 c4 hT hz hD))

/-! ### Section 6: assembly -/

/-- The degree into `S` is at most `#S`. -/
theorem deg_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    deg G S v ≤ #S := card_filter_le _ _

/-- The excess is at most `#S`. -/
theorem ex_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    ex G S v ≤ #S := by
  have := deg_le G S v
  unfold ex; omega

/-- Twice the degree is at most `#S` plus the excess. -/
theorem two_deg_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    2 * deg G S v ≤ #S + ex G S v := by
  unfold ex; omega

/-- A split graph with clique side `S` on `N` vertices has a clique edge partition with at most
`3 N² / 16 + N + 2` parts (the best of instances A, B, C, with `J` chosen by averaging). -/
theorem split_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : G.IsClique (S : Set V)) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    ∃ P : Finset (Finset V), G.IsCliqueEdgePartition P ∧
      (#P : ℝ) ≤ 3 * (Fintype.card V : ℝ) ^ 2 / 16 + Fintype.card V + 2 := by
  have hkm : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  set k := #S
  set m := #Sᶜ
  set D : ℝ := ∑ v ∈ Sᶜ, (deg G S v : ℝ) with hDdef
  set T : ℝ := ∑ v ∈ Sᶜ, (ex G S v : ℝ) with hTdef
  have hD : 2 * D ≤ m * k + T := by
    have : ∑ v ∈ Sᶜ, (2 * (deg G S v : ℝ)) ≤ ∑ v ∈ Sᶜ, ((k : ℝ) + ex G S v) :=
      sum_le_sum fun v _ => by exact_mod_cast two_deg_le G S v
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at this
    linarith
  have hT0 : 0 ≤ T := sum_nonneg fun v _ => Nat.cast_nonneg _
  have hT : T ≤ m * k := by
    have : T ≤ ∑ v ∈ Sᶜ, (k : ℝ) := sum_le_sum fun v _ => by exact_mod_cast ex_le G S v
    rwa [sum_const, nsmul_eq_mul] at this
  have hcard : ((Fintype.card V : ℕ) : ℝ) = k + m := by rw [← hkm]; push_cast; ring
  rw [hcard]
  have hJavg : ∀ j, j ≤ m → ∃ J ⊆ Sᶜ, #J = j ∧
      (j : ℝ) / m * T ≤ ∑ v ∈ J, (ex G S v : ℝ) := by
    intro j hj
    obtain ⟨J, hJs, hJc, hJw⟩ := exists_subset_avg Sᶜ (ex G S) j hj
    refine ⟨J, hJs, hJc, ?_⟩
    have hw : (j : ℝ) * T ≤ m * ∑ v ∈ J, (ex G S v : ℝ) := by
      rw [hTdef]; exact_mod_cast hJw
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · rw [h0, Nat.cast_zero, div_zero, zero_mul]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]; linarith
  have h := arith k m D T hD hT0 hT
  dsimp only at h
  rcases h with hA | hB | hC
  · obtain ⟨P, hP, hb⟩ := instA G S hS hI
    refine ⟨P, hP, ?_⟩
    have : (#P : ℝ) ≤ 1 + D := by rw [hDdef]; exact_mod_cast hb
    linarith
  · obtain ⟨J, hJs, hJc, hJw⟩ := hJavg (min (k / 2) m) (min_le_right _ _)
    obtain ⟨P, hP, hb⟩ := instB G S hS hI J (fun v hv => mem_compl.1 (hJs hv))
      (by rw [hJc]; exact min_le_left _ _)
    refine ⟨P, hP, ?_⟩
    have hb' : 4 * ((#P : ℝ) + ∑ v ∈ J, (ex G S v : ℝ)) ≤ 8 + (k : ℝ) ^ 2 + 4 * k + 4 * D := by
      rw [hDdef]; exact_mod_cast hb
    linarith
  · obtain ⟨J, hJs, hJc, hJw⟩ := hJavg (min k m) (min_le_right _ _)
    obtain ⟨P, hP, hb⟩ := instC G S hS hI J (fun v hv => mem_compl.1 (hJs hv))
      (by rw [hJc]; exact min_le_left _ _)
    refine ⟨P, hP, ?_⟩
    have hb' : 2 * ((#P : ℝ) + ∑ v ∈ J, (ex G S v : ℝ)) ≤ (k : ℝ) ^ 2 + 2 * k + 2 * D := by
      rw [hDdef]; exact_mod_cast hb
    linarith

theorem erdos_81_split : ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), G.IsSplitGraph →
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      (P.card : ℝ) ≤ 3 * (n : ℝ) ^ 2 / 16 + C * n := by
  refine ⟨3, fun n G hG => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, isCliqueEdgePartition_of (by simp) (fun u => u.elim0) (by simp), by simp⟩
  obtain ⟨S, hS, hI⟩ := exists_split_finset G hG
  obtain ⟨P, hP, hb⟩ := split_bound G S hS hI
  refine ⟨P, hP, ?_⟩
  rw [Fintype.card_fin] at hb
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

example : type_of% @erdos_81_split = type_of% @Erdos81.erdos_81.variants.split := rfl

end Erdos81Split
