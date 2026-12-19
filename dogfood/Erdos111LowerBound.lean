/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/111.lean (Apache-2.0):
`Erdos111.erdos_111.variants.lower_bound` (Erdős–Hajnal–Szemerédi [EHS82]):
Every graph `G` with `G.chromaticCardinal = ℵ_ 1` satisfies
`∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, c * n ≤ Erdos111.hG G n`.

Proof plan:
1. From `G.chromaticCardinal = ℵ_ 1`, deduce `¬ Nonempty (G.Coloring ℕ)` and `Infinite V`, then
   apply `AquiferMemo.exists_arbitrarily_many_disjoint_not_colorable` (for `k = 2`) to obtain
   `m > 0` such that for every `q : ℕ` there are `q` pairwise disjoint `m`-element subsets, each
   inducing a non-bipartite subgraph.
2. `bipartiteDistance_ge_of_disjoint_nonbipartite`: if a finite set `S` contains `q` pairwise
   disjoint non-bipartite subsets, any bipartite spanning subgraph `H ≤ G.induce S` must miss at
   least one edge inside each subset; these `q` edges are distinct, so
   `q ≤ Erdos111.bipartiteDistance (G.induce S)`.
3. `hG_bddAbove_of_pos`: for `0 < n`, any `S` with `S.ncard = n` is finite with `S ≃ Fin n`, so
   `bipartiteDistance (G.induce S) ≤ Nat.card (Sym2 (Fin n))` (via `H = ⊥`).
4. Target `erdos_111_lower_bound`: set `c = 1 / (2 * m)`. For `n ≥ m`, take `q = n / m` disjoint
   non-bipartite `m`-sets, extend their union (card `≤ q * m ≤ n`) to a set `S` of card `n`, and
   apply steps 2–3 to obtain `c * n ≤ n / m ≤ Erdos111.hG G n`.
-/
import FormalConjectures.ErdosProblems.«111»
import AquiferMemo.SimpleGraph

/-!
# Erdős Problem 111 (`variants.lower_bound`)

Proves the Erdős–Hajnal–Szemerédi linear lower bound: every graph with chromatic number `ℵ₁`
satisfies `h_G(n) ≥ c · n` for some `c > 0` and all sufficiently large `n`.
-/

open scoped Cardinal

namespace Erdos111LowerBound

/-- If a finite vertex set `S` contains `q` pairwise disjoint subsets each inducing a
non-bipartite subgraph of `G`, then `q ≤ Erdos111.bipartiteDistance (G.induce S)`. -/
lemma bipartiteDistance_ge_of_disjoint_nonbipartite {V : Type} (G : SimpleGraph V)
    {S : Set V} (hS : S.Finite) {q : ℕ} (f : Fin q → Finset V)
    (hsub : ∀ i, (f i : Set V) ⊆ S)
    (hnb : ∀ i, ¬ (G.induce (f i : Set V)).IsBipartite)
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    q ≤ Erdos111.bipartiteDistance (G.induce S) := by
  classical
  have hne : {k : ℕ | ∃ H : SimpleGraph S, H ≤ G.induce S ∧ H.IsBipartite ∧
      Set.ncard ((G.induce S).edgeSet \ H.edgeSet) = k}.Nonempty := by
    refine ⟨Set.ncard ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet), ⊥, bot_le, ?_, rfl⟩
    exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => h.elim)⟩
  refine le_csInf hne ?_
  rintro k ⟨H, _, ⟨c⟩, rfl⟩
  have hedge : ∀ i : Fin q, ∃ e : Sym2 S,
      e ∈ (G.induce S).edgeSet \ H.edgeSet ∧ ∃ u v : S, e = s(u, v) ∧ u.1 ∈ f i ∧ v.1 ∈ f i := by
    intro i
    by_contra hnone
    push Not at hnone
    apply hnb i
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => c ⟨x.1, hsub i x.2⟩)
      (fun {x y} hxy => ?_)⟩
    have hHadj : H.Adj ⟨x.1, hsub i x.2⟩ ⟨y.1, hsub i y.2⟩ := by
      by_contra hnotH
      have hmem : s((⟨x.1, hsub i x.2⟩ : S), (⟨y.1, hsub i y.2⟩ : S)) ∈
          (G.induce S).edgeSet \ H.edgeSet := ⟨hxy, hnotH⟩
      exact hnone _ hmem ⟨x.1, hsub i x.2⟩ ⟨y.1, hsub i y.2⟩ rfl x.2 y.2
    exact c.valid hHadj
  choose e he_mem u v he_eq hu hv using hedge
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne_ij
    have hmem_u : u i ∈ e j := by
      rw [← hij, he_eq i]
      exact Sym2.mem_mk_left _ _
    rw [he_eq j, Sym2.mem_iff] at hmem_u
    have hmem_fj : (u i).1 ∈ f j := by
      rcases hmem_u with h | h
      · rw [h]; exact hu j
      · rw [h]; exact hv j
    exact Finset.disjoint_left.mp (hdisj hne_ij) (hu i) hmem_fj
  have : Finite S := hS.to_subtype
  have hfin : ((G.induce S).edgeSet \ H.edgeSet).Finite := Set.toFinite _
  calc q = (Set.univ : Set (Fin q)).ncard := by simp
    _ = (e '' Set.univ).ncard := (Set.ncard_image_of_injective _ he_inj).symm
    _ ≤ ((G.induce S).edgeSet \ H.edgeSet).ncard :=
      Set.ncard_le_ncard (Set.image_subset_iff.mpr fun i _ => he_mem i) hfin

/-- For `n > 0`, the set of bipartite distances over `n`-element subsets is bounded above. -/
lemma hG_bddAbove_of_pos {V : Type} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) :
    BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ Erdos111.bipartiteDistance (G.induce S) = k} := by
  refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
  rintro k ⟨S, hSn, rfl⟩
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have : Finite S := hSfin.to_subtype
  have heq : Nonempty (S ≃ Fin n) := ⟨Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hSn])⟩
  obtain ⟨e⟩ := heq
  have hbd_le : Erdos111.bipartiteDistance (G.induce S) ≤
      Set.ncard ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet) := by
    refine csInf_le (OrderBot.bddBelow _) ?_
    exact ⟨⊥, bot_le, ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => h.elim)⟩, rfl⟩
  calc Erdos111.bipartiteDistance (G.induce S)
      ≤ Set.ncard ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet) := hbd_le
    _ ≤ Set.ncard (Set.univ : Set (Sym2 S)) := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card (Sym2 S) := Set.ncard_univ _
    _ = Nat.card (Sym2 (Fin n)) :=
      Nat.card_congr ((Sym2.equivSym S).trans ((Sym.equivCongr e).trans (Sym2.equivSym (Fin n)).symm))

/-- Statement from formal-conjectures (`Erdos111.erdos_111.variants.lower_bound`):
every graph with chromatic number `ℵ₁` has a linear lower bound `c * n ≤ hG G n` eventually. -/
theorem erdos_111_lower_bound :
    ∀ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, c * n ≤ Erdos111.hG G n := by
  intro V G hG
  have halt : Cardinal.aleph0 < G.chromaticCardinal := by
    rw [hG]
    exact Cardinal.aleph0_lt_aleph_one
  have hinf : Infinite V := by
    rw [← Cardinal.aleph0_le_mk_iff]
    have hle : G.chromaticCardinal ≤ Cardinal.mk V := by
      refine csInf_le (OrderBot.bddBelow _) ?_
      exact ⟨V, rfl, ⟨SimpleGraph.Coloring.mk id (fun h => G.ne_of_adj h)⟩⟩
    exact le_trans halt.le hle
  have hnot_nat : ¬ Nonempty (G.Coloring ℕ) := by
    rintro ⟨c⟩
    have hle : G.chromaticCardinal ≤ Cardinal.mk ℕ :=
      csInf_le (OrderBot.bddBelow _) ⟨ℕ, rfl, ⟨c⟩⟩
    exact not_le_of_gt halt (le_trans hle (Cardinal.mk_le_aleph0_iff.mpr inferInstance))
  obtain ⟨m, hm, hdisj⟩ := AquiferMemo.exists_arbitrarily_many_disjoint_not_colorable G hnot_nat 2
  refine ⟨1 / (2 * (m : ℝ)), by positivity, Filter.eventually_atTop.mpr ⟨m, fun n hn => ?_⟩⟩
  let q := n / m
  obtain ⟨f, hcard, hnb, hpw⟩ := hdisj q
  classical
  let S₀ : Finset V := Finset.univ.biUnion f
  have hS₀_card : S₀.card ≤ n := by
    calc S₀.card ≤ Finset.univ.card * m :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => (hcard i).le)
      _ = q * m := by simp
      _ ≤ n := Nat.div_mul_le_self n m
  obtain ⟨S, hS₀S, hScard⟩ := Infinite.exists_superset_card_eq S₀ n hS₀_card
  have hq_le_bd : q ≤ Erdos111.bipartiteDistance (G.induce (S : Set V)) := by
    refine bipartiteDistance_ge_of_disjoint_nonbipartite G S.finite_toSet f (fun i => ?_) hnb hpw
    intro x hx
    exact hS₀S (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hbd_le_hG : Erdos111.bipartiteDistance (G.induce (S : Set V)) ≤ Erdos111.hG G n := by
    refine le_csSup (hG_bddAbove_of_pos G (lt_of_lt_of_le hm hn)) ?_
    exact ⟨(S : Set V), by rw [Set.ncard_coe_finset, hScard], rfl⟩
  have hq_le_hG : q ≤ Erdos111.hG G n := le_trans hq_le_bd hbd_le_hG
  have hq_pos : 1 ≤ q := Nat.div_pos hn hm
  have hnat : n ≤ 2 * m * q := by
    have hdm : m * q + n % m = n := Nat.div_add_mod n m
    have hmod : n % m < m := Nat.mod_lt n hm
    nlinarith
  have hreal : (n : ℝ) ≤ 2 * (m : ℝ) * (q : ℝ) := by exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  calc 1 / (2 * (m : ℝ)) * (n : ℝ)
      = (n : ℝ) / (2 * (m : ℝ)) := by ring
    _ ≤ (q : ℝ) := (div_le_iff₀ hm_pos).mpr (by linarith)
    _ ≤ (Erdos111.hG G n : ℝ) := by exact_mod_cast hq_le_hG

end Erdos111LowerBound
