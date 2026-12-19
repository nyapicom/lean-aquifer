/-
Memo entries on simple graphs (Aquifer dogfooding, 2026-12).
From Erdős 91 n = 8 (dogfood/Erdos91Eight.lean), Erdős 110 de Bruijn–Erdős
(dogfood/Erdos110DeBruijnErdos.lean), and Erdős 111 lower bound
(dogfood/Erdos111LowerBound.lean). Apache-2.0.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! General lemmas on simple graphs: leaf existence, independent sets in acyclic graphs,
and finite subgraph colorability and chromatic number. -/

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

end AquiferMemo
