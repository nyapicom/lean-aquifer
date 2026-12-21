/-
次: Work 節 1（SimpleGraph disjoint union / complete / completeBipartite / bipartite edge bounds、6 sorry）→ 節 2（triangular decomposition・algebra・construction、4 sorry）を `lean-worker`（`Model="flash"`）へ順に委譲し、Finish（`memo-mover` で一般補題を `AquiferMemo.SimpleGraph` 等へ抽出 → `verify L1`、上流登録済みのため投稿見送り）。
-/
import Mathlib
import FormalConjectures.ErdosProblems.«127»

/-!
# Erdős Problem 127 (`erdos_127.variants.alon_upper`)

Alon (1996) proved that if $f(m)$ is the largest natural number such that every finite
simple graph with $m$ edges contains a bipartite subgraph with at least
$\frac{m}{2} + \frac{\sqrt{8m+1}-1}{8} + f(m)$ edges, then $f(m) \ll m^{1/4}$ for all $m$.

Proof sketch (with explicit constant $C = 2$):
1. For $m = 0$, the empty graph on `Empty` has $0$ edges, so every $k$ in the defining set
   satisfies $k \le 0$ and $f(0) = 0 \le 2 \cdot 0^{1/4}$.
2. For $m \ge 1$, apply triangular-number decomposition twice:
   - $m = \binom{n_1}{2} + r_1$ with $1 \le n_1$ and $r_1 < n_1$,
   - $r_1 = \binom{n_2}{2} + r_2$ with $1 \le n_2$ and $r_2 < n_2$.
3. Take the disjoint union $G = K_{n_1} \oplus_g (K_{n_2} \oplus_g K_{r_2, 1})$ on
   `Fin n₁ ⊕ (Fin n₂ ⊕ (Fin r₂ ⊕ Fin 1))`. Its edge count is
   $\binom{n_1}{2} + \binom{n_2}{2} + r_2 = m$.
4. Any bipartite subgraph $H \le G$ splits into bipartite subgraphs of the three summands,
   so by Mantel's bound ($4 |E(H_i)| \le |V_i|^2$) on the first two summands and
   $|E(H_3)| \le r_2$ on the star $K_{r_2, 1}$,
   $$|E(H)| \le \frac{n_1^2}{4} + \frac{n_2^2}{4} + r_2
     = \frac{m}{2} + \frac{n_1}{4} + \frac{n_2}{4} + \frac{r_2}{2}.$$
5. Since $(2n_1 - 1)^2 = 8\binom{n_1}{2} + 1 \le 8m + 1$, we have
   $\frac{n_1 - 1}{4} \le \frac{\sqrt{8m+1}-1}{8}$. Moreover
   $(n_2 - 1)^4 \le (2r_1)^2 \le 4(n_1 - 1)^2 \le 8m \le (2 m^{1/4})^4$,
   hence $n_2 - 1 \le 2 m^{1/4}$ and $r_2 \le n_2 - 1 \le 2 m^{1/4}$.
   Thus $|E(H)| \le \frac{m}{2} + \frac{\sqrt{8m+1}-1}{8} + \frac{1}{2} + \frac{3}{2} m^{1/4}
   \le \frac{m}{2} + \frac{\sqrt{8m+1}-1}{8} + 2 m^{1/4}$, giving $f(m) \le 2 m^{1/4}$.
-/

open SimpleGraph

namespace Erdos127AlonUpper

-- ### Section 1: Edge counts and bipartite bounds on disjoint unions of simple graphs

/-- The edge count (`Set.ncard`) of a disjoint union `G ⊕g H` of finite simple graphs is the
sum of the edge counts of `G` and `H`. -/
lemma ncard_edgeSet_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have h1 : (G ⊕g H).edgeSet.encard = G.edgeSet.encard + H.edgeSet.encard := by
    simp only [Set.encard, ← ENat.card_sum]
    exact ENat.card_congr (SimpleGraph.edgeSetSumEquiv)
  rw [← ENat.natCast_inj]
  rw [Set.coe_ncard_eq_encard, Nat.cast_add, Set.coe_ncard_eq_encard, Set.coe_ncard_eq_encard]
  exact h1

/-- The complete graph `⊤` on a finite vertex type `V` has `(Fintype.card V).choose 2` edges. -/
lemma ncard_edgeSet_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph V), Set.ncard_coe_finset]
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

/-- The complete bipartite graph `completeBipartiteGraph V W` on finite vertex types has
`Fintype.card V * Fintype.card W` edges. -/
lemma ncard_edgeSet_completeBipartiteGraph (V W : Type*) [Fintype V] [Fintype W] :
    (completeBipartiteGraph V W).edgeSet.ncard = Fintype.card V * Fintype.card W := by
  rw [Set.ncard_def, SimpleGraph.encard_edgeSet_completeBipartiteGraph]
  simp

/-- Mantel / Turán edge bound for bipartite simple graphs in `Set.ncard` form:
every bipartite simple graph `H` on a finite vertex type `V` satisfies
`4 * H.edgeSet.ncard ≤ Fintype.card V ^ 2`. -/
lemma four_mul_ncard_edgeSet_le_of_isBipartite {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.IsBipartite) :
    4 * H.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have h := hH.four_mul_encard_edgeSet_le
  rw [← Set.coe_ncard_eq_encard] at h
  simp only [ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

/-- Any subgraph `H ≤ G₁ ⊕g G₂` of a disjoint union of simple graphs splits as the disjoint
union of its restrictions `H.comap Sum.inl` and `H.comap Sum.inr`. -/
lemma eq_sum_of_le_sum {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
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
of `G₁` and `G₂` whose edge counts sum to `H.edgeSet.ncard`. -/
lemma isBipartite_and_ncard_edgeSet_of_le_sum {V W : Type*} [Finite V] [Finite W]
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

-- ### Section 2: Triangular decomposition, analytic bound, construction, and main theorem

/-- Every natural number `m` admits a triangular-number decomposition `m = n.choose 2 + r`
with `1 ≤ n` and `r < n`. -/
lemma exists_choose_two_add (m : ℕ) :
    ∃ n r : ℕ, 1 ≤ n ∧ r < n ∧ m = n.choose 2 + r := by
  sorry

/-- Real upper bound on `sSup S` for a set `S : Set ℕ`: if `0 ≤ B` and every `k ∈ S`
satisfies `(k : ℝ) ≤ B`, then `((sSup S : ℕ) : ℝ) ≤ B`. -/
lemma nat_sSup_cast_le {S : Set ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ S, (k : ℝ) ≤ B) :
    ((sSup S : ℕ) : ℝ) ≤ B := by
  sorry

/-- Core algebraic inequality for Alon's upper bound: from the two-step triangular
decomposition `m = n₁.choose 2 + r₁` (`r₁ < n₁`) and `r₁ = n₂.choose 2 + r₂` (`r₂ < n₂`)
for `m ≥ 1`, the bipartite edge bound `n₁²/4 + n₂²/4 + r₂` is at most
`m/2 + (√(8m+1) - 1)/8 + 2 m^(1/4)`. -/
lemma alon_upper_algebra {m n₁ r₁ n₂ r₂ : ℕ}
    (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hr₁ : r₁ < n₁) (hm_eq : m = n₁.choose 2 + r₁)
    (hn₂ : 1 ≤ n₂) (hr₂ : r₂ < n₂) (hr₁_eq : r₁ = n₂.choose 2 + r₂) :
    (n₁ : ℝ) ^ 2 / 4 + (n₂ : ℝ) ^ 2 / 4 + (r₂ : ℝ) ≤
      (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  sorry

/-- For every `m : ℕ`, there exists a finite simple graph `G` with `m` edges such that every
bipartite subgraph `H ≤ G` has at most `m/2 + (√(8m+1) - 1)/8 + 2 m^(1/4)` edges. -/
lemma exists_graph_bipartite_edge_le (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.edgeSet.ncard = m ∧
      ∀ H : SimpleGraph V, H ≤ G → H.IsBipartite →
        (H.edgeSet.ncard : ℝ) ≤
          (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  sorry

/-- Alon's upper bound for Erdős Problem 127: `f(m) ≪ m^(1/4)` for all `m : ℕ`. -/
theorem erdos_127_variants_alon_upper :
    ∃ C : ℝ, ∀ m : ℕ, (Erdos127.f m : ℝ) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨2, fun m => ?_⟩
  unfold Erdos127.f
  apply nat_sSup_cast_le (by positivity)
  intro k hk
  obtain ⟨V, inst, G, hG, hbound⟩ := exists_graph_bipartite_edge_le m
  obtain ⟨H, hHG, hHbip, hHge⟩ := @hk V inst G hG
  have hHle := hbound H hHG hHbip
  linarith

end Erdos127AlonUpper
