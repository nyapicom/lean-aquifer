/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/65.lean (Apache-2.0).
Proof plan following Gyárfás–Komlós–Szemerédi (1984), §§2–5, Theorem 4′.

Pass to a nonempty induced subgraph of minimum degree at least the edge density,
by deleting low-degree vertices while preserving the density lower bound.
For a graph of large minimum degree d, use the longest-path parameter p(G, ε)
and the BFS-tree constructions of Theorems 1 and 2 to control cycle lengths.
Theorem 3 either gives logarithmic reciprocal mass or supplies a smaller
subgraph with minimum degree at least a fixed fraction of d.
Corollary 1 gives constant reciprocal mass above the smaller graph's order.
Iterate on the order, adding the contributions on disjoint length bands.
The accumulated mass or the terminal graph's bound yields Ω(log d).

次: Prove the §2 three-quarter-tree level-growth bounds and construct maximal trees.
These are inputs to the crown lemmas underlying gks_descent_step.
-/
import FormalConjectures.ErdosProblems.«65»
import AquiferMemo.CycleLengths
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A logarithmic lower bound for the reciprocal sum of distinct cycle lengths. -/

open Filter SimpleGraph
open scoped Classical

namespace Erdos65CycleLengths

/-- Pruning vertices of degree below the edge density leaves a nonempty induced core. -/
lemma density_to_minDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℝ) (_hk : 0 < k) (hV : 0 < Fintype.card V)
    (hE : k * Fintype.card V ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ S : Set V, S.Nonempty ∧ k ≤ ((G.induce S).minDegree : ℝ) := by
  exact AquiferMemo.density_to_minDegree G k hV hE

/-- An induced subgraph realizes only cycle lengths already realized in the original graph. -/
lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  exact AquiferMemo.cycleLengths_induce_subset G S

/-- The number of vertices in a longest simple path, with value zero for an empty graph. -/
noncomputable def longestPathOrder {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = n}

/-- The GKS parameter: minimize longest-path order over nonempty subgraphs of the given
relative minimum degree. This uses arbitrary subgraphs, since edges may be discarded. -/
noncomputable def gksPathOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  sInf {n | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧ longestPathOrder H.coe = n}

/-- Every simple path has at most as many vertices as the longest simple path. -/
lemma path_order_le_longestPathOrder {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length + 1 ≤ longestPathOrder G := by
  unfold longestPathOrder
  apply le_csSup
  · refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨x, y, q, hq, rfl⟩
    exact hq.length_lt_natCard
  · exact ⟨u, v, p, hp, rfl⟩

/-- A finite nonempty graph has a simple path attaining its longest-path order. -/
lemma longestPathOrder_attained {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = longestPathOrder G := by
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u, v, p, hp, le_antisymm (path_order_le_longestPathOrder hp) ?_⟩
  unfold longestPathOrder
  apply csSup_le
  · exact ⟨p.length + 1, u, v, p, hp, rfl⟩
  · rintro _ ⟨x, y, q, hq, rfl⟩
    exact Nat.succ_le_succ (hmax x y q hq)

/-- Any eligible subgraph bounds the relative longest-path parameter from above. -/
lemma gksPathOrder_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    gksPathOrder G ε ≤ longestPathOrder H.coe := by
  exact Nat.sInf_le ⟨H, hH, hdeg, rfl⟩

/-- If an eligible subgraph exists, the minimum in the GKS path parameter is attained. -/
lemma gksPathOrder_attained {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (H : G.Subgraph) (hH : H.verts.Nonempty)
    (hdeg : ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ)) :
    ∃ K : G.Subgraph, K.verts.Nonempty ∧
      ε * (G.minDegree : ℝ) ≤ (K.coe.minDegree : ℝ) ∧
      longestPathOrder K.coe = gksPathOrder G ε := by
  change _ ∈ {n | ∃ K : G.Subgraph, K.verts.Nonempty ∧
    ε * (G.minDegree : ℝ) ≤ (K.coe.minDegree : ℝ) ∧ longestPathOrder K.coe = n}
  apply Nat.sInf_mem
  exact ⟨longestPathOrder H.coe, H, hH, hdeg, rfl⟩

/-- A rooted tree contained in the ambient graph. The tree need not be induced. -/
structure GksRootedTree {V : Type*} (G : SimpleGraph V) where
  graph : G.Subgraph
  isTree : graph.coe.IsTree
  root : graph.verts

namespace GksRootedTree

variable {V : Type*} {G : SimpleGraph V} (T : GksRootedTree G)

/-- Depth is measured in the tree, even when the ambient graph has shortcuts. -/
noncomputable def depth (v : T.graph.verts) : ℕ :=
  T.graph.coe.dist T.root v

/-- The vertices at a given distance from the root. -/
def level (i : ℕ) : Set T.graph.verts := {v | T.depth v = i}

/-- The greatest depth attained by a vertex of the tree. -/
noncomputable def height : ℕ := sSup (Set.range T.depth)

/-- The last level of the tree, as a set of ambient vertices. -/
noncomputable def top : Set V := Subtype.val '' T.level T.height

/-- The children of a vertex are its tree neighbors at the next level. -/
def children (v : T.graph.verts) : Set T.graph.verts :=
  {w | T.graph.coe.Adj v w ∧ T.depth w = T.depth v + 1}

/-- The cone of a vertex consists of descendants, including the vertex itself. -/
def cone (v : T.graph.verts) : Set T.graph.verts :=
  {w | ∃ p : T.graph.coe.Walk T.root w, p.IsPath ∧ v ∈ p.support}

/-- Cone height is measured relative to the cone's own root. -/
noncomputable def coneHeight (v : T.graph.verts) : ℕ :=
  sSup {n | ∃ w ∈ T.cone v, T.depth w - T.depth v = n}

/-- Section 2 measures cone distance by the least height of a common cone. -/
noncomputable def coneDistance (v w : T.graph.verts) : ℕ :=
  sInf {n | ∃ u : T.graph.verts, v ∈ T.cone u ∧ w ∈ T.cone u ∧ T.coneHeight u = n}

/-- In a three-quarter tree, at least three quarters of the vertices on every nonterminal level branch. -/
def IsThreeQuarterTree : Prop :=
  0 < T.height ∧ ∀ i < T.height,
    3 * (T.level i).ncard ≤ 4 * {v ∈ T.level i | 2 ≤ (T.children v).ncard}.ncard

/-- In a binary tree, a vertex has at most two children. -/
def IsBinary : Prop := ∀ v, (T.children v).ncard ≤ 2

/-- A saturated tree contains all ambient vertices out to its height, with the same levels.
Reachability excludes vertices in other connected components from the zero level. -/
def IsSaturated : Prop :=
  ∀ i ≤ T.height, Subtype.val '' T.level i =
    {v | G.Reachable T.root.val v ∧ G.dist T.root.val v = i}

/-- An extension by one level keeps the root and all old edges and adds edges only
between the old top and new vertices. -/
def ExtendsOneLevel (U : GksRootedTree G) : Prop :=
  T.root.val = U.root.val ∧ T.graph ≤ U.graph ∧ U.height = T.height + 1 ∧
    ∀ v w, U.graph.Adj v w → ¬T.graph.Adj v w →
      (v ∈ T.top ∧ w ∉ T.graph.verts) ∨ (w ∈ T.top ∧ v ∉ T.graph.verts)

/-- Maximality in Section 2 forbids a one-level extension that is again a three-quarter tree. -/
def IsMaximalThreeQuarterTree : Prop :=
  T.IsThreeQuarterTree ∧ ∀ U, T.ExtendsOneLevel U → ¬U.IsThreeQuarterTree

/-- The root is the sole vertex at level zero. -/
lemma level_zero : T.level 0 = {T.root} := by
  ext v
  exact T.isTree.connected.dist_eq_zero_iff.trans eq_comm

/-- The cone rooted at the root contains the entire tree. -/
lemma cone_root : T.cone T.root = Set.univ := by
  ext v
  obtain ⟨p, hp, _⟩ := T.isTree.existsUnique_path T.root v
  exact iff_true_intro ⟨p, hp, p.start_mem_support⟩

/-- A vertex of a finite tree cannot lie above its height. -/
lemma depth_le_height [Finite V] (v : T.graph.verts) :
    T.depth v ≤ T.height := by
  exact le_csSup (Finite.bddAbove_range T.depth) ⟨v, rfl⟩

/-- The top level of a finite rooted tree contains a vertex. -/
lemma top_nonempty [Finite V] : T.top.Nonempty := by
  have h : (Set.range T.depth).Nonempty := ⟨T.depth T.root, T.root, rfl⟩
  obtain ⟨v, hv⟩ := Nat.sSup_mem h (Finite.bddAbove_range T.depth)
  exact ⟨v.val, v, hv, rfl⟩

end GksRootedTree

private structure DescentGraph where
  Vertex : Type
  finite : Fintype Vertex
  graph : SimpleGraph Vertex

attribute [instance] DescentGraph.finite

private noncomputable def DescentGraph.degree (G : DescentGraph) : ℝ := G.graph.minDegree

private noncomputable def DescentGraph.lengths (G : DescentGraph) : Finset ℕ :=
  (AquiferMemo.cycleLengths_finite G.graph).toFinset

/-- Combine a terminal logarithmic bound or a degree-preserving descent with a
fixed reciprocal contribution outside the smaller graph's cycle lengths. -/
lemma reciprocal_cycleLengths_of_descent
    (c b ε mass : ℝ) (hc : 0 < c) (hb : 1 ≤ b) (hε : 0 < ε) (hε' : ε < 1)
    (hmass : 0 < mass)
    (step : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), b < (G.minDegree : ℝ) →
      c * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
        ∃ H : G.Subgraph, ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
          mass ≤ ∑ᶠ a ∈ G.cycleLengths \ H.coe.cycleLengths, (1 : ℝ) / a) :
    ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ k ≥ b,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        k ≤ (G.minDegree : ℝ) →
          c * Real.log k ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  let loss := -Real.log ε
  have hloss : 0 < loss := neg_pos.mpr (Real.log_neg hε hε')
  let slope := min c (mass / loss)
  have hslope : 0 < slope := lt_min hc (div_pos hmass hloss)
  have hcost : slope * loss ≤ mass :=
    (le_div_iff₀ hloss).mp (min_le_right _ _)
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have bound (x : DescentGraph) :
      slope * (Real.log x.degree - Real.log b) ≤ ∑ a ∈ x.lengths, (1 : ℝ) / a := by
    apply AquiferMemo.weight_ge_of_finset_descent DescentGraph.lengths (fun a => (1 : ℝ) / a)
      (Real.log ∘ DescentGraph.degree) slope (Real.log b) loss hslope.le
    · intro a
      positivity
    intro x hx
    change Real.log b < Real.log x.degree at hx
    have hxdegree : 0 < x.degree := by
      have hnonneg : 0 ≤ x.degree := Nat.cast_nonneg _
      by_contra! h
      have heq := le_antisymm h hnonneg
      simp [heq, not_lt.mpr hlogb] at hx
    have hlarge := (Real.log_lt_log_iff (by linarith : 0 < b) hxdegree).mp hx
    rcases step x.Vertex x.graph hlarge with hterminal | ⟨H, hdegree, hband⟩
    · left
      have hsmall : slope * (Real.log x.degree - Real.log b) ≤
          c * Real.log x.degree :=
        calc
          _ ≤ slope * Real.log x.degree := by
            apply mul_le_mul_of_nonneg_left _ hslope.le
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (hlogb.trans hx.le)
      exact hsmall.trans (by
        simpa only [DescentGraph.degree, DescentGraph.lengths,
          finsum_mem_eq_finite_toFinset_sum _ (AquiferMemo.cycleLengths_finite x.graph)]
          using hterminal)
    · right
      let y : DescentGraph := ⟨H.verts, inferInstance, H.coe⟩
      have hsubset : y.lengths ⊆ x.lengths := by
        intro a ha
        have ha' : a ∈ H.coe.cycleLengths := by simpa [DescentGraph.lengths, y] using ha
        simpa [DescentGraph.lengths] using
          AquiferMemo.cycleLengths_subset_of_injective_hom H.hom Subtype.val_injective ha'
      have hband' : mass ≤ ∑ a ∈ x.lengths \ y.lengths, (1 : ℝ) / a := by
        have hfinite : (x.graph.cycleLengths \ H.coe.cycleLengths).Finite :=
          (AquiferMemo.cycleLengths_finite x.graph).sdiff
        rw [finsum_mem_eq_finite_toFinset_sum _ hfinite] at hband
        convert hband using 2
        ext a
        simp [DescentGraph.lengths, y]
      have hstrict : y.lengths ⊂ x.lengths := by
        refine lt_of_le_of_ne hsubset ?_
        intro heq
        simp [heq, not_le.mpr hmass] at hband'
      refine ⟨y, hstrict, ?_, hcost.trans hband'⟩
      have hpos : 0 < ε * x.degree := mul_pos hε hxdegree
      change Real.log x.degree - loss ≤ Real.log y.degree
      rw [show Real.log x.degree - loss = Real.log (ε * x.degree) by
        rw [Real.log_mul hε.ne' hxdegree.ne']
        dsimp [loss]
        ring]
      exact Real.log_le_log hpos hdegree
  refine ⟨slope / 2, by positivity, Real.exp (2 * Real.log b), ?_⟩
  intro k hk V _ G hdegree
  let x : DescentGraph := ⟨V, inferInstance, G⟩
  have hkpos := (Real.exp_pos _).trans_le hk
  have hlogk : 2 * Real.log b ≤ Real.log k := (Real.le_log_iff_exp_le hkpos).2 hk
  have hlogdegree := Real.log_le_log hkpos hdegree
  have hscale : slope / 2 * Real.log k ≤ slope * (Real.log x.degree - Real.log b) := by
    change Real.log k ≤ Real.log x.degree at hlogdegree
    calc
      _ = slope * (Real.log k / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hslope.le
  exact hscale.trans (by
    simpa only [DescentGraph.lengths,
      finsum_mem_eq_finite_toFinset_sum _ (AquiferMemo.cycleLengths_finite G)]
      using bound x)

/-- Theorem 3 and Corollary 1 of GKS give either the logarithmic bound
directly or a smaller subgraph and a fixed reciprocal contribution above its order. -/
lemma gks_descent_step :
    ∃ c > (0 : ℝ), ∃ b ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ε < 1 ∧ ∃ mass > (0 : ℝ),
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), b < (G.minDegree : ℝ) →
        c * Real.log (G.minDegree : ℝ) ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a ∨
          ∃ H : G.Subgraph, ε * (G.minDegree : ℝ) ≤ (H.coe.minDegree : ℝ) ∧
            mass ≤ ∑ᶠ a ∈ G.cycleLengths \ H.coe.cycleLengths, (1 : ℝ) / a := by
  sorry

/-- GKS Theorem 4, in a form uniform in real lower bounds on the minimum degree. -/
lemma reciprocal_cycleLengths_lower_bound :
    ∃ c > (0 : ℝ), ∃ b : ℝ, ∀ k ≥ b,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → k ≤ (G.minDegree : ℝ) →
          c * Real.log k ≤ ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  obtain ⟨c, hc, b, hb, ε, hε, hε', mass, hmass, hstep⟩ := gks_descent_step
  obtain ⟨c', hc', b', hbound⟩ :=
    reciprocal_cycleLengths_of_descent c b ε mass hc hb hε hε' hmass hstep
  refine ⟨c', hc', b', ?_⟩
  intro k hk V _ G dec _ hdegree
  have hdec : dec = (fun a b => Classical.propDecidable (G.Adj a b)) :=
    Subsingleton.elim _ _
  subst dec
  exact hbound k hk V G hdegree

/-- The reciprocal sum is monotone under passing from an induced subgraph to the graph. -/
lemma reciprocal_cycleLengths_induce_le {V : Type} [Fintype V]
    (G : SimpleGraph V) (S : Set V) :
    (∑ᶠ a ∈ (G.induce S).cycleLengths, (1 : ℝ) / a) ≤
      ∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a := by
  have h := cycleLengths_induce_subset G S
  rw [finsum_mem_eq_finite_toFinset_sum _ (AquiferMemo.cycleLengths_finite (G.induce S)),
    finsum_mem_eq_finite_toFinset_sum _ (AquiferMemo.cycleLengths_finite G)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by
      have ha' : a ∈ (G.induce S).cycleLengths := by simpa using ha
      simpa using h ha')
    (fun _ _ _ => by positivity)

theorem erdos_65_parts_i : ∃ c > (0 : ℝ), ∀ᶠ k : ℝ in atTop,
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ c * Real.log k := by
  classical
  obtain ⟨c, hc, b, hb⟩ := reciprocal_cycleLengths_lower_bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop (0 : ℝ)] with k hkb hk
  intro n V _ G hn hV hE
  obtain ⟨S, hS, hdegree⟩ := density_to_minDegree G k hk (hV ▸ hn) (by rw [hV, hE])
  exact (hb k hkb S (G.induce S) hS.to_subtype hdegree).trans
    (reciprocal_cycleLengths_induce_le G S)

end Erdos65CycleLengths
