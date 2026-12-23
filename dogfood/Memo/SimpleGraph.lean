/-
Memo entries on simple graphs (Aquifer dogfooding, 2026-12).
From Erdős 91 n = 8 (dogfood/Erdos91Eight.lean), Erdős 110 de Bruijn–Erdős
(dogfood/Erdos110DeBruijnErdos.lean), Erdős 111 lower bound
(dogfood/Erdos111LowerBound.lean), Erdős 111 upper bound
(dogfood/Erdos111UpperBound.lean), and Erdős 133 lower bound
(dogfood/Erdos133LowerBound.lean). Apache-2.0.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-! General lemmas on simple graphs: leaf existence, independent sets in acyclic graphs,
finite subgraph colorability and chromatic number, bipartite edge-deletion bounds for
2-shift graphs, and diameter-2 bounds (Moore bound and star graphs). -/

namespace AquiferMemo

/-- In a nonempty finite vertex subset `S` containing no cycle of length `≥ 3` in `G`, there exists
a vertex `v ∈ S` with at most one neighbor in `S`. Use for inductive proofs on finite forests or
acyclic induced subgraphs. -/
theorem forest_exists_deg_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hS : S.Nonempty)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ v ∈ S, ∀ u₁ ∈ S, ∀ u₂ ∈ S, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ p : Fin m → V, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      (∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
  have hP1 : P 1 := by
    obtain ⟨x₀, hx₀⟩ := hS
    refine ⟨fun _ => x₀, ?_, fun _ => hx₀, fun i hi => by omega⟩
    intro a b _; fin_cases a; fin_cases b; rfl
  have hPle : ∀ m, P m → m ≤ S.card := by
    rintro m ⟨p, hinj, hmem, _⟩
    have hsub : Finset.univ.image p ⊆ S := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hmem i
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  let T : Finset ℕ := (Finset.range (S.card + 1)).filter P
  have h1T : 1 ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.Nonempty.card_pos hS), hP1⟩
  have hTne : T.Nonempty := ⟨1, h1T⟩
  set m := T.max' hTne
  have hmT : m ∈ T := Finset.max'_mem T hTne
  have hm1 : 1 ≤ m := Finset.le_max' T 1 h1T
  have hPm : P m := (Finset.mem_filter.mp hmT).2
  have hnotPm1 : ¬ P (m + 1) := by
    intro hPm1
    have hle : m + 1 ≤ S.card := hPle (m + 1) hPm1
    have hmem : m + 1 ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hPm1⟩
    have := Finset.le_max' T (m + 1) hmem
    omega
  obtain ⟨p, hinj, hmem, hadj⟩ := hPm
  refine ⟨p ⟨m - 1, by omega⟩, hmem _, ?_⟩
  have huniq : ∀ u ∈ S, G.Adj (p ⟨m - 1, by omega⟩) u →
      ∃ (hm2 : 2 ≤ m), u = p ⟨m - 2, by omega⟩ := by
    intro u hu hvu
    by_cases hrange : ∃ j : Fin m, p j = u
    · obtain ⟨j, rfl⟩ := hrange
      have hj_ne_last : j.1 ≠ m - 1 := by
        intro hjeq
        have hjfin : j = ⟨m - 1, by omega⟩ := Fin.ext hjeq
        rw [hjfin] at hvu
        exact G.loopless.irrefl _ hvu
      by_cases hj_penult : j.1 + 1 = m - 1
      · refine ⟨by omega, ?_⟩
        congr 1; ext; dsimp; omega
      · exfalso
        set n := m - j.1
        have hn3 : 3 ≤ n := by omega
        let c : Fin n → V := fun t => p ⟨j.1 + t.1, by omega⟩
        refine hacyc n hn3 c ?_ (fun t => hmem _) ?_
        · intro a b hab
          have := congrArg Fin.val (hinj hab)
          ext; dsimp at this; omega
        · intro t
          by_cases ht : t.1 + 1 < n
          · have hmod : (t.1 + 1) % n = t.1 + 1 := Nat.mod_eq_of_lt ht
            have h := hadj (j.1 + t.1) (by omega)
            have h1 : (⟨j.1 + t.1 + 1, by omega⟩ : Fin m) =
                ⟨j.1 + (t.1 + 1) % n, by omega⟩ := by
              ext; dsimp; omega
            rw [h1] at h
            exact h
          · have htlast : t.1 + 1 = n := by omega
            have hmod : (t.1 + 1) % n = 0 := by rw [htlast, Nat.mod_self]
            have h1 : (⟨j.1 + t.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext; dsimp; omega
            have h2 : (⟨j.1 + (t.1 + 1) % n, by omega⟩ : Fin m) = j := by
              ext; dsimp; omega
            dsimp only [c]
            rw [h1, h2]
            exact hvu
    · exfalso
      push Not at hrange
      let p' : Fin (m + 1) → V := fun i =>
        if hi : i.1 < m then p ⟨i.1, hi⟩ else u
      refine hnotPm1 ⟨p', ?_, ?_, ?_⟩
      · intro a b hab
        dsimp only [p'] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hinj hab)
          ext; exact this
        · exact absurd hab (hrange _)
        · exact absurd hab.symm (hrange _)
        · ext; omega
      · intro i
        dsimp only [p']
        split_ifs with hi
        · exact hmem _
        · exact hu
      · intro i hi
        dsimp only [p']
        by_cases hi1 : i + 1 < m
        · have hi0 : i < m := by omega
          simp only [hi0, hi1, ↓reduceDIte]
          exact hadj i hi1
        · have hi0 : i < m := by omega
          have hi_eq : i = m - 1 := by omega
          have hnot : ¬ (i + 1 < m) := hi1
          simp only [hi0, hnot, ↓reduceDIte]
          have hfin : (⟨i, hi0⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
          rw [hfin]
          exact hvu
  intro u₁ hu₁ u₂ hu₂ h₁ h₂
  obtain ⟨_, rfl⟩ := huniq u₁ hu₁ h₁
  obtain ⟨_, rfl⟩ := huniq u₂ hu₂ h₂
  rfl

/-- Every acyclic simple graph on a finite set `S` (no cycle of length `≥ 3` inside `S`) has an
independent set `I ⊆ S` with `S.card ≤ 2 * I.card` (size at least `⌈|S|/2⌉`). Use when bounding
the independence number of a cycle-free subgraph on a finite vertex set. -/
theorem forest_exists_indep_half {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hacyc : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
      Function.Injective c → (∀ i, c i ∈ S) →
        (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) :
    ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ S : Finset V, S.card = N →
      (∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
        Function.Injective c → (∀ i, c i ∈ S) →
          (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False) →
      ∃ I ⊆ S, S.card ≤ 2 * I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y from
    hmain S.card S rfl hacyc
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro S hcard hacycS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, Finset.empty_subset _, by simp, fun _ h => by simp at h⟩
    · obtain ⟨v, hvS, hvdeg⟩ := forest_exists_deg_le_one G S hSne hacycS
      by_cases hnbr : ∃ u ∈ S, G.Adj v u
      · obtain ⟨u, huS, hvu⟩ := hnbr
        have huv : u ≠ v := (G.ne_of_adj hvu).symm
        let S' := (S.erase v).erase u
        have hS'sub : S' ⊆ S :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hu_in : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, huS⟩
        have hS'card : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase v).card := Finset.card_erase_add_one hu_in
          have h2 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
          omega
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => by
          have h1 := hI'sub h
          simp only [S', Finset.mem_erase] at h1
          exact h1.2.1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · intro hadj
            have hyS' := hI'sub hy
            simp only [S', Finset.mem_erase] at hyS'
            exact hyS'.1 (hvdeg y hyS'.2.2 u huS hadj hvu)
          · intro hadj
            have hxS' := hI'sub hx
            simp only [S', Finset.mem_erase] at hxS'
            exact hxS'.1 (hvdeg x hxS'.2.2 u huS (G.symm.symm _ _ hadj) hvu)
          · exact hI'ind x hx y hy
      · push Not at hnbr
        let S' := S.erase v
        have hS'sub : S' ⊆ S := Finset.erase_subset _ _
        have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hvS
        have hacycS' : ∀ (n : ℕ) (_hn : 3 ≤ n) (c : Fin n → V),
            Function.Injective c → (∀ i, c i ∈ S') →
              (∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) → False :=
          fun n hn c hc hmem hadj => hacycS n hn c hc (fun i => hS'sub (hmem i)) hadj
        obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S'.card (by omega) S' rfl hacycS'
        have hv_not : v ∉ I' := fun h => (Finset.mem_erase.mp (hI'sub h)).1 rfl
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, Finset.Subset.trans hI'sub hS'sub⟩,
          ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not]; omega
        · intro x hx y hy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact G.loopless.irrefl _
          · exact hnbr y (hS'sub (hI'sub hy))
          · intro hadj; exact hnbr x (hS'sub (hI'sub hx)) (G.symm.symm _ _ hadj)
          · exact hI'ind x hx y hy

/-- If a simple graph `G` is not `k`-colorable, then `G` contains a finite subgraph `H` whose
coercion `H.coe` is not `k`-colorable (de Bruijn–Erdős compactness). Use to reduce a lower bound
on chromatic number or non-colorability of an infinite graph to a finite subgraph. -/
theorem exists_finite_subgraph_not_colorable {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hG : ¬ G.Colorable k) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ ¬ H.coe.Colorable k := by
  by_contra hall
  push Not at hall
  have hcol : G.Colorable k :=
    SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom (F := SimpleGraph.completeGraph (Fin k))
      fun H hH => (hall H hH).some
  exact hG hcol

/-- If deleting a single vertex `v` from a subgraph `H` leaves a `k`-colorable subgraph
`(H.deleteVerts {v}).coe`, then `H.coe` is `(k + 1)`-colorable. Use in vertex-deletion or minimal
non-`k`-colorable subgraph arguments to bound the chromatic number by `k + 1`. -/
theorem colorable_succ_of_deleteVerts_singleton {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) (k : ℕ)
    (hc : (H.deleteVerts {v}).coe.Colorable k) :
    H.coe.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := hc
  refine ⟨⟨fun x =>
    if hx : (x : V) = v then Fin.last k
    else (c ⟨x.1, by simp [x.2, hx]⟩).castSucc, ?_⟩⟩
  intro x y hxy
  have hne : (x : V) ≠ (y : V) := fun h => H.coe.loopless.irrefl x (Subtype.ext h ▸ hxy)
  by_cases hx : (x : V) = v
  · have hy : (y : V) ≠ v := fun hy => hne (hx.trans hy.symm)
    simp only [hx, hy, ↓reduceDIte]
    exact (Fin.castSucc_ne_last _).symm
  · by_cases hy : (y : V) = v
    · simp only [hx, hy, ↓reduceDIte]
      exact Fin.castSucc_ne_last _
    · simp only [hx, hy, ↓reduceDIte]
      have hadj : (H.deleteVerts {v}).coe.Adj
          ⟨x.1, by simp [x.2, hx]⟩
          ⟨y.1, by simp [y.2, hy]⟩ := by
        simpa [SimpleGraph.Subgraph.deleteVerts_adj, x.2, y.2, hx, hy] using hxy
      exact (Fin.castSucc_injective k).ne (c.map_rel hadj)

/-- If a simple graph `G` is not `k`-colorable, then `G` contains a finite subgraph `H` with
`H.coe.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)`. Use to extract finite subgraphs of prescribed exact
chromatic number `n ≥ 1` from a graph with infinite or sufficiently large chromatic number. -/
theorem exists_finite_subgraph_chromaticNumber_eq {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (hG : ¬ G.Colorable k) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
  classical
  have hex : ∃ m : ℕ, ∃ H : G.Subgraph,
      H.verts.Finite ∧ H.verts.ncard = m ∧ ¬ H.coe.Colorable k := by
    obtain ⟨H, hfin, hnc⟩ := exists_finite_subgraph_not_colorable G k hG
    exact ⟨H.verts.ncard, H, hfin, rfl, hnc⟩
  obtain ⟨H, hfin, hcard, hnc⟩ := Nat.find_spec hex
  have hne : H.verts.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty H.verts := by rw [hemp]; infer_instance
    exact hnc (SimpleGraph.Colorable.of_isEmpty k)
  obtain ⟨v, hv⟩ := hne
  let H' := H.deleteVerts {v}
  have hfin' : H'.verts.Finite := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts]
    exact hfin.sdiff
  have hlt : H'.verts.ncard < Nat.find hex := by
    rw [← hcard, SimpleGraph.Subgraph.deleteVerts_verts]
    exact Set.ncard_sdiff_singleton_lt_of_mem hv hfin
  have hcol' : H'.coe.Colorable k := by
    by_contra hnc'
    exact Nat.find_min hex hlt ⟨H', hfin', rfl, hnc'⟩
  have hcol : H.coe.Colorable (k + 1) :=
    colorable_succ_of_deleteVerts_singleton H v k hcol'
  refine ⟨H, hfin, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcol, hnc⟩

/-- If a vertex subset `U : Set V` is countable and the induced subgraph `G.induce Uᶜ` admits a
coloring by a countable type `α`, then `G` admits a `ℕ`-coloring (`Nonempty (G.Coloring ℕ)`).
Use to show a graph is countably colorable (or has `chromaticCardinal ≤ ℵ₀`) by covering a
countable set of vertices with distinct colors and coloring the complement with countably many
colors (e.g., `Fin k`). -/
theorem coloring_nat_of_countable_compl {V : Type*} (G : SimpleGraph V)
    (U : Set V) (hU : U.Countable) {α : Type*} [Countable α]
    (hcol : Nonempty ((G.induce Uᶜ).Coloring α)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  have : Countable U := hU.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (U ⊕ α)
  obtain ⟨c⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => e (if hv : v ∈ U then Sum.inl ⟨v, hv⟩ else Sum.inr (c ⟨v, hv⟩)))
    (fun {u v} huv => ?_)⟩
  apply he.ne
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Sum.inl.injEq, Subtype.mk.injEq]
    exact G.ne_of_adj huv
  · simp [hu, hv]
  · simp [hu, hv]
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Sum.inr.injEq]
    exact c.valid huv

/-- If a simple graph `G` is not countably colorable (`¬ Nonempty (G.Coloring ℕ)`), then for
every `k : ℕ` there exists `m > 0` such that for every `q : ℕ` there are `q` pairwise disjoint
finite vertex subsets of cardinality `m`, each inducing a subgraph that is not `k`-colorable.
Use in Ramsey/Erdős–Hajnal–Szemerédi arguments to extract arbitrarily many disjoint copies of
non-`k`-colorable (e.g., non-bipartite for `k = 2`) induced subgraphs of uniform finite size. -/
theorem exists_arbitrarily_many_disjoint_not_colorable {V : Type*} (G : SimpleGraph V)
    (hG : ¬ Nonempty (G.Coloring ℕ)) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, ∃ f : Fin q → Finset V,
      (∀ i, (f i).card = m) ∧
      (∀ i, ¬ (G.induce (f i : Set V)).Colorable k) ∧
      Pairwise (Function.onFun Disjoint f) := by
  classical
  let P (m q : ℕ) : Prop :=
    ∃ f : Fin q → Finset V,
      (∀ i, (f i).card = m) ∧
      (∀ i, ¬ (G.induce (f i : Set V)).Colorable k) ∧
      Pairwise (Function.onFun Disjoint f)
  have hP0 : ∀ m, P m 0 := fun m =>
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hex : ∃ m : ℕ, ∀ q : ℕ, P m q := by
    by_contra hall
    push Not at hall
    let q : ℕ → ℕ := fun m => Nat.find (hall m)
    have hq_spec : ∀ m, ¬ P m (q m) := fun m => Nat.find_spec (hall m)
    have hq_pos : ∀ m, 0 < q m := fun m =>
      Nat.pos_of_ne_zero (fun h0 => hq_spec m (h0 ▸ hP0 m))
    have hP_prev : ∀ m, P m (q m - 1) := fun m =>
      of_not_not (Nat.find_min (hall m) (Nat.sub_lt (hq_pos m) Nat.one_pos))
    choose F hFcard hFnc hFdisj using hP_prev
    let U : Set V := ⋃ m : ℕ, ⋃ i : Fin (q m - 1), (F m i : Set V)
    have hU : U.Countable :=
      Set.countable_iUnion fun m => Set.countable_iUnion fun i => (F m i).finite_toSet.countable
    have hcol : (G.induce Uᶜ).Colorable k := by
      by_contra hnot
      obtain ⟨H, hHfin, hHnot⟩ :=
        exists_finite_subgraph_not_colorable (G.induce Uᶜ) k hnot
      let A : Finset V := hHfin.toFinset.image Subtype.val
      have hAsub : (A : Set V) ⊆ Uᶜ := by
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
        exact y.2
      have hAnc : ¬ (G.induce (A : Set V)).Colorable k := by
        rintro ⟨c⟩
        refine hHnot ⟨SimpleGraph.Coloring.mk
          (fun x => c ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨x.1, hHfin.mem_toFinset.mpr x.2, rfl⟩)⟩)
          (fun {x y} hxy => c.valid (H.adj_sub hxy))⟩
      let m := A.card
      have hAdisj : ∀ j : Fin (q m - 1), Disjoint (F m j) A := by
        intro j
        rw [Finset.disjoint_left]
        intro x hxj hxA
        exact hAsub hxA (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j, hxj⟩⟩)
      let g : Fin (q m) → Finset V := fun i =>
        if hi : i.1 < q m - 1 then F m ⟨i.1, hi⟩ else A
      refine hq_spec m ⟨g, ?_, ?_, ?_⟩
      · intro i
        dsimp only [g]
        split_ifs with hi
        · exact hFcard m ⟨i.1, hi⟩
        · rfl
      · intro i
        by_cases hi : i.1 < q m - 1
        · have hgi : g i = F m ⟨i.1, hi⟩ := by simp [g, hi]
          rw [hgi]
          exact hFnc m ⟨i.1, hi⟩
        · have hgi : g i = A := by simp [g, hi]
          rw [hgi]
          exact hAnc
      · intro i j hij
        change Disjoint (g i) (g j)
        dsimp only [g]
        by_cases hi : i.1 < q m - 1 <;> by_cases hj : j.1 < q m - 1
        · simp only [hi, hj, ↓reduceDIte]
          exact hFdisj m (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · simp only [hi, hj, ↓reduceDIte]
          exact hAdisj ⟨i.1, hi⟩
        · simp only [hi, hj, ↓reduceDIte]
          exact (hAdisj ⟨j.1, hj⟩).symm
        · exfalso
          apply hij
          exact Fin.ext (by omega)
    exact hG (coloring_nat_of_countable_compl G U hU hcol)
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, ?_, hm⟩
  by_contra hm0
  have hmz : m = 0 := by omega
  obtain ⟨f, hcard, hnc, _⟩ := hm 1
  have hf0 : f 0 = ∅ := Finset.card_eq_zero.mp (by rw [hcard 0, hmz])
  have hx0 : ∀ x : (f 0 : Set V), False := fun ⟨v, hv⟩ => by
    rw [hf0] at hv
    simp at hv
  exact hnc 0 ⟨SimpleGraph.Coloring.mk (fun x => (hx0 x).elim) (fun {x} => (hx0 x).elim)⟩

/-- Any subgraph of a 2-shift graph on a finite vertex subset `S` (admitting an injective
projection `proj : W → α × α` such that every edge satisfies `(proj u).2 = (proj v).1` in some
orientation) contains a bipartite spanning subgraph `H ≤ G.induce S` obtained by deleting at most
`t * S.ncard + 2 * (2 * S.ncard / t) * S.ncard` edges, for any threshold `t > 0`.
Use to bound the bipartite distance (number of edges to delete to make an induced subgraph
bipartite) of 2-shift graphs and their subgraphs (e.g., `O(n^(3/2))` by choosing
`t = Nat.sqrt n + 1`). -/
theorem exists_bipartite_subgraph_ncard_sdiff_le_of_shift_proj {α : Type*} {W : Type*}
    (G : SimpleGraph W) (proj : W → α × α) (hinj : Function.Injective proj)
    (hadj : ∀ u v : W, G.Adj u v → (proj u).2 = (proj v).1 ∨ (proj v).2 = (proj u).1)
    {S : Set W} (hS : S.Finite) {t : ℕ} (ht : 0 < t) :
    ∃ H : SimpleGraph S, H ≤ G.induce S ∧ H.IsBipartite ∧
      ((G.induce S).edgeSet \ H.edgeSet).ncard ≤
        t * S.ncard + 2 * (2 * S.ncard / t) * S.ncard := by
  classical
  let F : Finset W := hS.toFinset
  have hFcard : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  let n := F.card
  let X_S : Finset α := F.image (fun v => (proj v).1) ∪ F.image (fun v => (proj v).2)
  let d_in : α → ℕ := fun x => (F.filter (fun v => (proj v).2 = x)).card
  let d_out : α → ℕ := fun x => (F.filter (fun v => (proj v).1 = x)).card
  let deg : α → ℕ := fun x => d_in x + d_out x
  have hd_in_sum : ∑ x ∈ X_S, d_in x = n := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
  have hd_out_sum : ∑ x ∈ X_S, d_out x = n := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
  have hdeg_sum : ∑ x ∈ X_S, deg x = 2 * n := by
    simp only [deg, Finset.sum_add_distrib, hd_in_sum, hd_out_sum]
    ring
  let A : Finset α := X_S.filter (fun x => t ≤ deg x)
  have hA_card : A.card ≤ 2 * n / t := by
    rw [Nat.le_div_iff_mul_le ht]
    calc
      A.card * t = ∑ _ ∈ A, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ A, deg x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ X_S, deg x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * n := hdeg_sum
  let isV1Minus : W → Prop := fun u => (proj u).1 ∉ A ∧ (proj u).2 ∈ A
  let isV1Plus : W → Prop := fun u => (proj u).1 ∈ A ∧ (proj u).2 ∉ A
  let H : SimpleGraph S := {
    Adj := fun u v => (G.induce S).Adj u v ∧
      (isV1Minus u.1 ∧ isV1Plus v.1 ∨ isV1Plus u.1 ∧ isV1Minus v.1)
    symm := ⟨fun _ _ ⟨h1, h2⟩ =>
      ⟨h1.symm, h2.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => (G.induce S).loopless.irrefl _ h1⟩
  }
  have hH_le : H ≤ G.induce S := fun _ _ h => h.1
  have hH_bip : H.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u : S => if isV1Minus u.1 then (0 : Fin 2) else 1) ?_⟩
    intro u v ⟨_, huv⟩
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hnv : ¬ isV1Minus v.1 := fun h => h.1 hv.1
      simp [hu, hnv]
    · have hnu : ¬ isV1Minus u.1 := fun h => h.1 hu.1
      simp [hnu, hv]
  let Bad : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ ¬ (isV1Minus p.1 ∧ isV1Plus p.2))
  let edgeMap : W × W → Sym2 W := fun p => s(p.1, p.2)
  have hsubset_img :
      Sym2.map (Subtype.val : S → W) '' ((G.induce S).edgeSet \ H.edgeSet) ⊆
        edgeMap '' (Bad : Set (W × W)) := by
    rintro e' ⟨e, ⟨heG, heH⟩, rfl⟩
    induction e using Sym2.ind with
    | h u v =>
      have hGuv : G.Adj u.1 v.1 := heG
      have hnot : ¬ (isV1Minus u.1 ∧ isV1Plus v.1 ∨ isV1Plus u.1 ∧ isV1Minus v.1) :=
        fun h => heH ⟨hGuv, h⟩
      have huF : u.1 ∈ F := hS.mem_toFinset.mpr u.2
      have hvF : v.1 ∈ F := hS.mem_toFinset.mpr v.2
      rcases hadj u.1 v.1 hGuv with huv | hvu
      · refine ⟨(u.1, v.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huF, hvF⟩, huv, fun h => hnot (Or.inl h)⟩), ?_⟩
        rfl
      · refine ⟨(v.1, u.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvF, huF⟩, hvu, fun h => hnot (Or.inr ⟨h.2, h.1⟩)⟩), ?_⟩
        simp [edgeMap, Sym2.eq_swap]
  have hncard_le_Bad : ((G.induce S).edgeSet \ H.edgeSet).ncard ≤ Bad.card := by
    calc
      ((G.induce S).edgeSet \ H.edgeSet).ncard
        = (Sym2.map (Subtype.val : S → W) '' ((G.induce S).edgeSet \ H.edgeSet)).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ (edgeMap '' (Bad : Set (W × W))).ncard :=
          Set.ncard_le_ncard hsubset_img (Bad.finite_toSet.image edgeMap)
      _ ≤ (Bad : Set (W × W)).ncard := Set.ncard_image_le Bad.finite_toSet
      _ = Bad.card := Set.ncard_coe_finset Bad
  let Bad₁ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.1).2 ∉ A)
  let Bad₂ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.1).1 ∈ A)
  let Bad₃ : Finset (W × W) :=
    (F ×ˢ F).filter (fun p => (proj p.1).2 = (proj p.2).1 ∧ (proj p.2).2 ∈ A)
  have hBad_sub : Bad ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hmid, hnot⟩
    by_cases h1 : (proj p.1).2 ∉ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h1⟩))
    · by_cases h2 : (proj p.1).1 ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h2⟩))
      · by_cases h3 : (proj p.2).2 ∈ A
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hmid, h3⟩)
        · exfalso
          apply hnot
          refine ⟨⟨h2, not_not.mp h1⟩, ⟨?_, h3⟩⟩
          rw [← hmid]
          exact not_not.mp h1
  have hBad₁_le : Bad₁.card ≤ t * n := by
    have hfib : Bad₁.card = ∑ x ∈ X_S, (Bad₁.filter (fun p => (proj p.1).2 = x)).card := by
      refine Finset.card_eq_sum_card_fiberwise (fun p hp => ?_)
      simp only [Finset.mem_coe, Bad₁, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp.1.1)
    rw [hfib]
    calc
      ∑ x ∈ X_S, (Bad₁.filter (fun p => (proj p.1).2 = x)).card
        ≤ ∑ x ∈ X_S, t * d_out x := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          by_cases hxA : x ∈ A
          · have hempty : Bad₁.filter (fun p => (proj p.1).2 = x) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p hp hp2
              simp only [Bad₁, Finset.mem_filter] at hp
              exact hp.2.2 (hp2 ▸ hxA)
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          · have hdeg_lt : deg x < t := by
              by_contra hge
              exact hxA (Finset.mem_filter.mpr ⟨hx, not_lt.mp hge⟩)
            have hdin_le : d_in x ≤ t := le_trans (Nat.le_add_right _ _) hdeg_lt.le
            have hsub : Bad₁.filter (fun p => (proj p.1).2 = x) ⊆
                F.filter (fun u => (proj u).2 = x) ×ˢ F.filter (fun v => (proj v).1 = x) := by
              intro p hp
              simp only [Finset.mem_filter, Bad₁, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.1.1, hp.2⟩, ⟨hp.1.1.2, hp.1.2.1.symm.trans hp.2⟩⟩
            calc
              (Bad₁.filter (fun p => (proj p.1).2 = x)).card
                ≤ (F.filter (fun u => (proj u).2 = x) ×ˢ
                    F.filter (fun v => (proj v).1 = x)).card := Finset.card_le_card hsub
              _ = d_in x * d_out x := Finset.card_product _ _
              _ ≤ t * d_out x := Nat.mul_le_mul_right _ hdin_le
      _ = t * ∑ x ∈ X_S, d_out x := (Finset.mul_sum X_S d_out t).symm
      _ = t * n := by rw [hd_out_sum]
  have hBad₂_le : Bad₂.card ≤ A.card * n := by
    let f₂ : W × W → α × W := fun p => ((proj p.1).1, p.2)
    have hmap : Set.MapsTo f₂ ↑Bad₂ ↑(A ×ˢ F) := by
      intro p hp
      simp only [Finset.mem_coe, Bad₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.2.2, hp.1.2⟩
    have hinj₂ : Set.InjOn f₂ ↑Bad₂ := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Bad₂, Finset.mem_filter] at hp hq
      dsimp only [f₂] at hpq
      have h1 : (proj p.1).1 = (proj q.1).1 := (Prod.ext_iff.mp hpq).1
      have h2 : p.2 = q.2 := (Prod.ext_iff.mp hpq).2
      have hmid : (proj p.1).2 = (proj q.1).2 := by
        rw [hp.2.1, h2, ← hq.2.1]
      have hp1 : p.1 = q.1 := hinj (Prod.ext h1 hmid)
      exact Prod.ext hp1 h2
    calc
      Bad₂.card ≤ (A ×ˢ F).card := Finset.card_le_card_of_injOn f₂ hmap hinj₂
      _ = A.card * n := Finset.card_product A F
  have hBad₃_le : Bad₃.card ≤ n * A.card := by
    let f₃ : W × W → W × α := fun p => (p.1, (proj p.2).2)
    have hmap : Set.MapsTo f₃ ↑Bad₃ ↑(F ×ˢ A) := by
      intro p hp
      simp only [Finset.mem_coe, Bad₃, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.2.2⟩
    have hinj₃ : Set.InjOn f₃ ↑Bad₃ := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Bad₃, Finset.mem_filter] at hp hq
      dsimp only [f₃] at hpq
      have h1 : p.1 = q.1 := (Prod.ext_iff.mp hpq).1
      have h2 : (proj p.2).2 = (proj q.2).2 := (Prod.ext_iff.mp hpq).2
      have hmid : (proj p.2).1 = (proj q.2).1 := by
        rw [← hp.2.1, h1, hq.2.1]
      have hp2 : p.2 = q.2 := hinj (Prod.ext hmid h2)
      exact Prod.ext h1 hp2
    calc
      Bad₃.card ≤ (F ×ˢ A).card := Finset.card_le_card_of_injOn f₃ hmap hinj₃
      _ = n * A.card := Finset.card_product F A
  refine ⟨H, hH_le, hH_bip, ?_⟩
  rw [← hFcard]
  calc
    ((G.induce S).edgeSet \ H.edgeSet).ncard
      ≤ Bad.card := hncard_le_Bad
    _ ≤ (Bad₁ ∪ Bad₂ ∪ Bad₃).card := Finset.card_le_card hBad_sub
    _ ≤ Bad₁.card + Bad₂.card + Bad₃.card := by
        have h123 := Finset.card_union_le (Bad₁ ∪ Bad₂) Bad₃
        have h12 := Finset.card_union_le Bad₁ Bad₂
        omega
    _ ≤ t * n + A.card * n + n * A.card := by omega
    _ = t * n + 2 * A.card * n := by ring
    _ ≤ t * n + 2 * (2 * n / t) * n := by
        gcongr

/-- The edge count (`Set.ncard`) of a disjoint union `G ⊕g H` of finite simple graphs is the
sum of the edge counts of `G` and `H`. Use to compute edge counts of block-disjoint graph
constructions without `DecidableRel` instances. -/
theorem ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h1 : (G ⊕g H).edgeSet.encard = G.edgeSet.encard + H.edgeSet.encard := by
    simp only [Set.encard, ← ENat.card_sum]
    exact ENat.card_congr (SimpleGraph.edgeSetSumEquiv)
  rw [← ENat.natCast_inj]
  rw [Set.coe_ncard_eq_encard, Nat.cast_add, Set.coe_ncard_eq_encard, Set.coe_ncard_eq_encard]
  exact h1

/-- The complete graph `⊤` on a finite vertex type `V` has `(Fintype.card V).choose 2` edges
in `Set.ncard`. Use when counting edges of a clique without needing `DecidableRel`. -/
theorem ncard_edgeSet_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph V), Set.ncard_coe_finset]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- The complete bipartite graph `completeBipartiteGraph V W` on finite vertex
types has `Fintype.card V * Fintype.card W` edges in `Set.ncard`. Use when counting edges of a
complete bipartite summand without needing `DecidableRel`. -/
theorem ncard_edgeSet_completeBipartiteGraph (V W : Type*) [Fintype V] [Fintype W] :
    (completeBipartiteGraph V W).edgeSet.ncard =
      Fintype.card V * Fintype.card W := by
  rw [Set.ncard_def, SimpleGraph.encard_edgeSet_completeBipartiteGraph]
  simp

/-- Mantel / Turán edge bound for bipartite simple graphs in `Set.ncard` form:
every bipartite simple graph `H` on a finite vertex type `V` satisfies
`4 * H.edgeSet.ncard ≤ Fintype.card V ^ 2`. Use to bound the edges of a bipartite subgraph in
`ℕ` (or cast to `ℝ`) directly from `H.IsBipartite`. -/
theorem four_mul_ncard_edgeSet_le_of_isBipartite {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.IsBipartite) :
    4 * H.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have h := hH.four_mul_encard_edgeSet_le
  rw [← Set.coe_ncard_eq_encard] at h
  simp only [ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

/-- Any subgraph `H ≤ G₁ ⊕g G₂` of a disjoint union of simple graphs splits as the disjoint
union of its restrictions `H.comap Sum.inl` and `H.comap Sum.inr`. Use to decompose a subgraph
of a disjoint-union construction into independent components. -/
theorem eq_sum_of_le_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {H : SimpleGraph (V ⊕ W)} (hH : H ≤ G₁ ⊕g G₂) :
    H = (H.comap Sum.inl) ⊕g (H.comap Sum.inr) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;> simp only [SimpleGraph.sum_adj, SimpleGraph.comap_adj]
  · constructor
    · intro h
      exact False.elim (by simpa using hH h)
    · intro h
      exact False.elim h
  · constructor
    · intro h
      exact False.elim (by simpa using hH h)
    · intro h
      exact False.elim h

/-- A bipartite subgraph `H ≤ G₁ ⊕g G₂` of a disjoint union restricts to bipartite subgraphs
`H.comap Sum.inl ≤ G₁` and `H.comap Sum.inr ≤ G₂` whose edge counts sum to `H.edgeSet.ncard`.
Use to reduce bipartite subgraph edge bounds on a disjoint union to its summands. -/
theorem isBipartite_and_ncard_edgeSet_of_le_sum {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {H : SimpleGraph (V ⊕ W)}
    (hH : H ≤ G₁ ⊕g G₂) (hB : H.IsBipartite) :
    H.comap Sum.inl ≤ G₁ ∧ H.comap Sum.inr ≤ G₂ ∧
      (H.comap Sum.inl).IsBipartite ∧ (H.comap Sum.inr).IsBipartite ∧
      H.edgeSet.ncard =
        (H.comap Sum.inl).edgeSet.ncard + (H.comap Sum.inr).edgeSet.ncard := by
  have heq := eq_sum_of_le_sum hH
  have hBsum : (H.comap Sum.inl).IsBipartite ∧ (H.comap Sum.inr).IsBipartite := by
    rw [heq] at hB
    exact (SimpleGraph.colorable_sum).mp hB
  refine ⟨fun u v h => ?_, fun u v h => ?_, hBsum.1, hBsum.2, ?_⟩
  · simpa using hH h
  · simpa using hH h
  · conv_lhs => rw [heq]
    exact ncard_edgeSet_sum _ _

/-- Moore bound for diameter `≤ 2`: a finite simple graph `G` with extended diameter
`G.ediam ≤ 2` and maximum degree at most `d` has at most `d ^ 2 + 1` vertices
(`Fintype.card V ≤ d ^ 2 + 1`). Use to derive `√|V|`-type lower bounds on the maximum degree
of diameter-`2` graphs. -/
theorem card_le_sq_add_one_of_ediam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hdiam : G.ediam ≤ 2) :
    Fintype.card V ≤ d ^ 2 + 1 := by
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    let S : Finset V :=
      insert v₀ (G.neighborFinset v₀ ∪
        (G.neighborFinset v₀).biUnion fun u => (G.neighborFinset u).erase v₀)
    have hcov : Finset.univ ⊆ S := by
      intro w _
      have hle : G.edist v₀ w ≤ 2 := SimpleGraph.edist_le_ediam.trans hdiam
      have hnot : ¬(2 < G.edist v₀ w) := not_lt.mpr hle
      rw [SimpleGraph.two_lt_edist_iff] at hnot
      by_cases hw0 : w = v₀
      · subst hw0
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hadj : G.Adj v₀ w
        · exact Finset.mem_union_left _ ((G.mem_neighborFinset v₀ w).2 hadj)
        · have hne : (G.commonNeighbors v₀ w).Nonempty := by
            by_contra h_empty
            rw [Set.not_nonempty_iff_eq_empty] at h_empty
            exact hnot ⟨Ne.symm hw0, hadj, h_empty⟩
          obtain ⟨u, hu⟩ := hne
          rw [SimpleGraph.mem_commonNeighbors] at hu
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, ?_, ?_⟩)
          · exact (G.mem_neighborFinset v₀ u).2 hu.1
          · exact Finset.mem_erase.2 ⟨hw0, (G.mem_neighborFinset u w).2 hu.2.symm⟩
    have hcard : Fintype.card V ≤ S.card := by
      simpa using Finset.card_le_card hcov
    have hS1 : S.card ≤ 1 + (G.neighborFinset v₀).card +
        ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card := by
      calc S.card
          ≤ (G.neighborFinset v₀ ∪
              (G.neighborFinset v₀).biUnion fun u => (G.neighborFinset u).erase v₀).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (G.neighborFinset v₀).card +
              ((G.neighborFinset v₀).biUnion fun u => (G.neighborFinset u).erase v₀).card + 1 := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ (G.neighborFinset v₀).card +
              (∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card) + 1 := by
            gcongr; exact Finset.card_biUnion_le
        _ = 1 + (G.neighborFinset v₀).card +
              ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card := by
            omega
    have hsum : ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card ≤
        (G.neighborFinset v₀).card * (d - 1) := by
      calc ∑ u ∈ G.neighborFinset v₀, ((G.neighborFinset u).erase v₀).card
          ≤ ∑ _u ∈ G.neighborFinset v₀, (d - 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huv : v₀ ∈ G.neighborFinset u :=
              (G.mem_neighborFinset u v₀).2 ((G.mem_neighborFinset v₀ u).1 hu).symm
            rw [Finset.card_erase_of_mem huv, SimpleGraph.card_neighborFinset_eq_degree]
            exact Nat.sub_le_sub_right (hdeg u) 1
        _ = (G.neighborFinset v₀).card * (d - 1) := by
            simp
    have hdeg0 : (G.neighborFinset v₀).card ≤ d := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg v₀
    have hbound : 1 + (G.neighborFinset v₀).card + (G.neighborFinset v₀).card * (d - 1) ≤
        d ^ 2 + 1 := by
      calc 1 + (G.neighborFinset v₀).card + (G.neighborFinset v₀).card * (d - 1)
          ≤ 1 + d + d * (d - 1) := by gcongr
        _ = d ^ 2 + 1 := by
            rcases d with _ | d
            · simp
            · simp only [Nat.add_one_sub_one]; ring
    omega

/-- A star graph `SimpleGraph.starGraph r` on a vertex type containing at least two
distinct vertices other than the center `r` has extended diameter `2`
(`(SimpleGraph.starGraph r).ediam = 2`). Use when witnessing `diam = 2` or finite diameter
for a star graph on at least `3` vertices. -/
theorem ediam_starGraph_eq_two {V : Type*} (r : V)
    (h3 : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ a ≠ b) :
    (SimpleGraph.starGraph r).ediam = 2 := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_contra! hlt
    rw [SimpleGraph.two_lt_edist_iff] at hlt
    obtain ⟨huv, hnadj, hcn⟩ := hlt
    have hur : u ≠ r := by
      rintro rfl
      exact hnadj (SimpleGraph.starGraph_center_adj huv)
    have hvr : v ≠ r := by
      rintro rfl
      exact hnadj (SimpleGraph.starGraph_center_adj' huv.symm)
    have hr : r ∈ (SimpleGraph.starGraph r).commonNeighbors u v := by
      rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨SimpleGraph.starGraph_center_adj' hur.symm, SimpleGraph.starGraph_center_adj' hvr.symm⟩
    rw [hcn] at hr
    exact hr
  · obtain ⟨a, b, ha, hb, hab⟩ := h3
    have hed : (SimpleGraph.starGraph r).edist a b = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨hab, ?_, ⟨r, ?_⟩⟩
      · rw [SimpleGraph.starGraph_adj]
        rintro ⟨_, h | h⟩ <;> contradiction
      · rw [SimpleGraph.mem_commonNeighbors]
        exact ⟨SimpleGraph.starGraph_center_adj' ha.symm, SimpleGraph.starGraph_center_adj' hb.symm⟩
    calc (2 : ℕ∞) = (SimpleGraph.starGraph r).edist a b := hed.symm
      _ ≤ (SimpleGraph.starGraph r).ediam := SimpleGraph.edist_le_ediam

end AquiferMemo
