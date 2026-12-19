/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/110.lean (Apache-2.0):
`Erdos110.erdos_110.variants.de_bruijn_erdos` (de Bruijn–Erdős [dBEr51]):
if `G : SimpleGraph V` has `G.chromaticNumber = ⊤`, then for every `n ≥ 1` there exists
a finite subgraph `H : G.Subgraph` with `H.coe.chromaticNumber = (n : ℕ∞)`.

Proof plan:
1. Compactness (`exists_finite_subgraph_not_colorable`): if `¬ G.Colorable k`, then some finite
   subgraph `H : G.Subgraph` satisfies `¬ H.coe.Colorable k`. Contrapositively, if every finite
   subgraph is `k`-colorable, `SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom` with target
   `completeGraph (Fin k)` yields a `k`-coloring of `G`.
2. Vertex deletion (`colorable_succ_of_deleteVerts_singleton`): if `(H.deleteVerts {v}).coe` is
   `k`-colorable, then `H.coe` is `(k + 1)`-colorable (give `v` the fresh color `Fin.last k` and
   embed the remaining colors via `Fin.castSucc`).
3. Minimal non-`k`-colorable finite subgraph (`exists_finite_subgraph_chromaticNumber_eq`):
   if `¬ G.Colorable k`, choose a finite non-`k`-colorable subgraph `H` minimizing `H.verts.ncard`.
   Since `¬ H.coe.Colorable k`, `H.verts` is nonempty; deleting any `v ∈ H.verts` yields a strictly
   smaller finite subgraph, which is `k`-colorable by minimality, hence `H.coe` is `(k + 1)`-colorable
   and has `H.coe.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)`.
4. Target (`erdos_110_de_bruijn_erdos`): write `n = k + 1` from `1 ≤ n`; `G.chromaticNumber = ⊤`
   implies `¬ G.Colorable k`, and step 3 yields the desired finite subgraph.
-/
import FormalConjectures.ErdosProblems.«110»
import AquiferMemo.SimpleGraph

/-!
# Erdős Problem 110 (`variants.de_bruijn_erdos`)

Proves that any graph with infinite chromatic number (`G.chromaticNumber = ⊤`) contains a finite
subgraph of chromatic number `n` for every `n ≥ 1`.
-/

namespace Erdos110DeBruijnErdos

/-- Statement from formal-conjectures (`Erdos110.erdos_110.variants.de_bruijn_erdos`):
if `G` has infinite chromatic number, then for every `n ≥ 1` there is a finite subgraph of
chromatic number `n`. -/
theorem erdos_110_de_bruijn_erdos {V : Type*} (G : SimpleGraph V)
    (hG : G.chromaticNumber = ⊤) (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = (n : ℕ∞) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnot : ¬ G.Colorable k := fun hc => by
    have hle : G.chromaticNumber ≤ (k : ℕ∞) := hc.chromaticNumber_le
    rw [hG] at hle
    exact absurd hle (by simp)
  exact AquiferMemo.exists_finite_subgraph_chromaticNumber_eq G k hnot

end Erdos110DeBruijnErdos
