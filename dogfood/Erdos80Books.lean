/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/80.lean (Apache-2.0):
`Erdos80.erdos_80.parts.i`, the answer to Erdős–Rothschild's question is no: there is `c > 0`
such that dense graphs with every edge in a triangle need not contain a book of size `n ^ ε`
(Fox–Loh, arXiv:1106.0290, Theorem 1.1 with Alon's blow-up from Remark 2).

Proof plan (one `c = 1/12`; for each `ε`, a fixed alphabet `r` with `(2r) ^ ε ≥ 12` and all
`d ≥ 64 r ^ 4`; no probability, no asymptotics):
1. Glue: `#trianglesContaining s(u,v) ≤ #(common neighbours of u, v)`, so `bookNumber G ≤ B`
   when every edge has at most `B` common neighbours; transport to `Fin n` along
   `Fintype.equivFin`; `f c n ≤ bookNumber G` for an admissible `G`.
2. Construction on `V r d = (A × Fin 2^d) ⊕ (B × Fin 2^d) ⊕ C`, `A = B = Fin d → Fin r`,
   `C = Fin d → Fin (2r)`: `good a b` iff `|4 r² ‖a - b‖² - 4 d S| ≤ r² d` (`S` the sum of
   `(u - v)²` over `Fin r × Fin r`); `G` is the union of the triangles `{(a,s), (b,t), a + b}`
   over good pairs. Every edge is in a triangle by construction. `card V = 3 (2r) ^ d`.
3. Edges: `∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = d |Ω| ^ (d - 1) ∑ f ²` for `∑ f = 0`
   (Chebyshev with `f u v = r² (u - v)² - S`): at least `3/4` of the pairs are good when
   `d ≥ 64 r ^ 4`, so `4 #E ≥ 3 (2r) ^ (2d)`, i.e. `#E ≥ n² / 12`.
4. Books: parallelogram law. AB edge: `w = c - a - b` has `‖w‖² ≤ d`. AC edge (BC alike):
   `w = b + a - c` has `‖w‖² ≤ d`, times `2 ^ d` copies. Lattice count
   `#{w ∈ [-M, M]^d | ‖w‖² ≤ R} ≤ 2 ^ R 3 ^ d`. So `bookNumber ≤ 12 ^ d`.
5. Assembly: `12 ^ d ≤ ((2r) ^ d) ^ ε ≤ n ^ ε`, infinitely many `d`, so `¬ ∀ᶠ`.

Next: Section 3 (sum_sq_sum_eq by induction on d via Fin.consEquiv / piFinSucc, cross terms
vanish by hf; card_good_ge by Chebyshev on f u v = r² (u - v)² - S; card_edgeFinset_ge counts
the AB edges, 2^d × 2^d copies per good pair), then 4, 5 (each a Work subagent). Sections 1, 2
are done.
-/
import FormalConjectures.ErdosProblems.«80»

open SimpleGraph Finset Filter

namespace Erdos80Books

/-! ### Section 1: book number by common neighbours; transport to `Fin n` -/

/-- A triangle containing the edge `uv` is `{u, v, w}` with `w` a common neighbour, so there
are at most as many triangles through `uv` as common neighbours of `u` and `v`. -/
theorem card_trianglesContaining_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {u v : α} (h : G.Adj u v) :
    #(G.trianglesContaining s(u, v)) ≤ #{w | G.Adj u w ∧ G.Adj v w} := by
  refine Finset.card_le_card_of_surjOn (fun w => ({u, v, w} : Finset α)) ?_
  intro t ht
  simp only [SimpleGraph.trianglesContaining, Finset.mem_filter,
    SimpleGraph.mem_cliqueFinset_iff, Finset.mem_coe] at ht
  obtain ⟨ht3, hsub⟩ := ht
  rw [SimpleGraph.is3Clique_iff] at ht3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht3
  have hu : u ∈ ({a, b, c} : Finset α) := hsub (by simp)
  have hv : v ∈ ({a, b, c} : Finset α) := hsub (by simp)
  have hne := h.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> first
    | exact absurd (hu.trans hv.symm) hne
    | exact ⟨a, ⟨by subst_vars; first | assumption | exact G.adj_symm (by assumption),
        by subst_vars; first | assumption | exact G.adj_symm (by assumption)⟩,
        by subst_vars; ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩
    | exact ⟨b, ⟨by subst_vars; first | assumption | exact G.adj_symm (by assumption),
        by subst_vars; first | assumption | exact G.adj_symm (by assumption)⟩,
        by subst_vars; ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩
    | exact ⟨c, ⟨by subst_vars; first | assumption | exact G.adj_symm (by assumption),
        by subst_vars; first | assumption | exact G.adj_symm (by assumption)⟩,
        by subst_vars; ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩

/-- The book number is at most `B` when every edge has at most `B` common neighbours. -/
theorem bookNumber_le_of_common {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (B : ℕ)
    (h : ∀ u v, G.Adj u v → #{w | G.Adj u w ∧ G.Adj v w} ≤ B) :
    Erdos80.bookNumber G ≤ B := by
  unfold Erdos80.bookNumber
  refine Finset.sup_le fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact (card_trianglesContaining_le G he).trans (h x y he)

/-- Every edge is in a triangle when the ends of every edge have a common neighbour. -/
theorem everyEdgeInTriangle_of_common {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) :
    Erdos80.EveryEdgeInTriangle G := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    obtain ⟨w, hxw, hyw⟩ := h x y he
    refine ⟨{x, y, w}, ?_⟩
    simp only [SimpleGraph.trianglesContaining, Finset.mem_filter,
      SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    refine ⟨⟨he, hxw, hyw⟩, ?_⟩
    intro z hz
    simp at hz ⊢
    tauto

/-- An admissible graph on `Fin n` bounds `f c n` by its book number. -/
theorem f_le_of_admissible {c : ℝ} {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : Erdos80.Admissible c G) (B : ℕ) (hB : Erdos80.bookNumber G ≤ B) :
    Erdos80.f c n ≤ B := by
  unfold Erdos80.f
  refine le_trans (Nat.sInf_le ⟨G, ?_, rfl⟩) ?_
  · convert hG
  · convert hB

/-- A graph on any finite type with at least `c · (card V)²` edges, every edge in a triangle and
every edge with at most `B` common neighbours gives `f c (card V) ≤ B`. -/
theorem f_le_of_graph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} (hE : c * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset)
    (hT : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) (B : ℕ)
    (hB : ∀ u v, G.Adj u v → #{w | G.Adj u w ∧ G.Adj v w} ≤ B) :
    Erdos80.f c (Fintype.card V) ≤ B := by
  classical
  set e := (Fintype.equivFin V).symm
  set G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hadj : ∀ x y, G'.Adj x y ↔ G.Adj (e x) (e y) := fun _ _ => Iff.rfl
  refine f_le_of_admissible G' ⟨?_, ?_⟩ B ?_
  · rw [(SimpleGraph.Iso.comap e G).card_edgeFinset_eq]
    simpa using hE
  · refine everyEdgeInTriangle_of_common G' fun x y hxy => ?_
    obtain ⟨w, h1, h2⟩ := hT _ _ ((hadj x y).1 hxy)
    exact ⟨e.symm w, by simpa [hadj] using h1, by simpa [hadj] using h2⟩
  · refine bookNumber_le_of_common G' B fun x y hxy => ?_
    refine le_trans ?_ (hB _ _ ((hadj x y).1 hxy))
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro w hw
    simpa [hadj] using hw

/-! ### Section 2: the construction -/

/-- Squared Euclidean norm of an integer vector. -/
def nsq {d : ℕ} (x : Fin d → ℤ) : ℤ := ∑ i, x i ^ 2

/-- `S r = ∑ u v : Fin r, (u - v)²`, so `S / r²` is the mean of `(u - v)²`. -/
def S (r : ℕ) : ℤ := ∑ u : Fin r, ∑ v : Fin r, ((u : ℤ) - v) ^ 2

/-- A pair is good when `‖a - b‖²` is within `d / 4` of its mean `d S / r²`. -/
def good {r d : ℕ} (a b : Fin d → Fin r) : Prop :=
  |4 * (r : ℤ) ^ 2 * nsq (fun i => (a i : ℤ) - b i) - 4 * d * S r| ≤ (r : ℤ) ^ 2 * d

/-- `c = a + b` coordinatewise. -/
def IsSum {r d : ℕ} (a b : Fin d → Fin r) (c : Fin d → Fin (2 * r)) : Prop :=
  ∀ i, (c i : ℕ) = a i + b i

/-- Vertices: two blown-up copies of `Fin d → Fin r` (`2 ^ d` copies of each vector) and the
sums `Fin d → Fin (2 r)`. -/
abbrev V (r d : ℕ) : Type :=
  ((Fin d → Fin r) × Fin (2 ^ d)) ⊕ ((Fin d → Fin r) × Fin (2 ^ d)) ⊕ (Fin d → Fin (2 * r))

/-- The directed relation whose symmetrization is the graph. -/
def R (r d : ℕ) : V r d → V r d → Prop
  | .inl (a, _), .inr (.inl (b, _)) => good a b
  | .inl (a, _), .inr (.inr c) => ∃ b, good a b ∧ IsSum a b c
  | .inr (.inl (b, _)), .inr (.inr c) => ∃ a, good a b ∧ IsSum a b c
  | _, _ => False

/-- The Fox–Loh graph with Alon's blow-up. -/
def G (r d : ℕ) : SimpleGraph (V r d) := SimpleGraph.fromRel (R r d)

theorem card_V (r d : ℕ) : Fintype.card (V r d) = 3 * (2 * r) ^ d := by
  simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]
  ring

/-- A directed edge `R u v` of the construction has a common neighbour: the sum `a + b` for an
AB pair, the vector `b` (resp. `a`) in copy `0` for an AC (resp. BC) pair. -/
theorem exists_common_of_R (r d : ℕ) (u v : V r d) (h : R r d u v) :
    ∃ w, (G r d).Adj u w ∧ (G r d).Adj v w := by
  have h0 : 0 < 2 ^ d := by positivity
  rcases u with ⟨a, s⟩ | ⟨b, t⟩ | c <;> rcases v with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;>
    simp only [R] at h
  · refine ⟨.inr (.inr fun i => ⟨a i + b' i, by have := (a i).isLt; have := (b' i).isLt; omega⟩),
      ?_, ?_⟩ <;> rw [G, SimpleGraph.fromRel_adj] <;> refine ⟨by simp, Or.inl ?_⟩
    · exact ⟨b', h, fun i => rfl⟩
    · exact ⟨a, h, fun i => rfl⟩
  · obtain ⟨b, hg, hs⟩ := h
    refine ⟨.inr (.inl (b, ⟨0, h0⟩)), ?_, ?_⟩ <;> rw [G, SimpleGraph.fromRel_adj]
    · exact ⟨by simp, Or.inl hg⟩
    · exact ⟨by simp, Or.inr ⟨a, hg, hs⟩⟩
  · obtain ⟨a, hg, hs⟩ := h
    refine ⟨.inl (a, ⟨0, h0⟩), ?_, ?_⟩ <;> rw [G, SimpleGraph.fromRel_adj]
    · exact ⟨by simp, Or.inr hg⟩
    · exact ⟨by simp, Or.inr ⟨b, hg, hs⟩⟩

/-- Every edge of `G r d` has a common neighbour. -/
theorem exists_common (r d : ℕ) (u v : V r d) (h : (G r d).Adj u v) :
    ∃ w, (G r d).Adj u w ∧ (G r d).Adj v w := by
  have h' := h
  rw [G, SimpleGraph.fromRel_adj] at h'
  rcases h'.2 with h' | h'
  · exact exists_common_of_R r d u v h'
  · obtain ⟨w, h1, h2⟩ := exists_common_of_R r d v u h'
    exact ⟨w, h2, h1⟩

/-! ### Section 3: many edges (second moment) -/

/-- Second moment of a sum of `d` independent uniform copies of a centred function. -/
theorem sum_sq_sum_eq {Ω : Type*} [Fintype Ω] (d : ℕ) (f : Ω → ℤ) (hf : ∑ x, f x = 0) :
    ∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = d * Fintype.card Ω ^ (d - 1) * ∑ x, f x ^ 2 := by
  sorry

open scoped Classical in
/-- At least three quarters of the pairs are good when `d ≥ 64 r ^ 4`. -/
theorem card_good_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 64 * r ^ 4 ≤ d) :
    3 * r ^ (2 * d) ≤ 4 * #{p : (Fin d → Fin r) × (Fin d → Fin r) | good p.1 p.2} := by
  sorry

open scoped Classical in
theorem card_edgeFinset_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 64 * r ^ 4 ≤ d) :
    3 * (2 * r) ^ (2 * d) ≤ 4 * #(G r d).edgeFinset := by
  sorry

/-! ### Section 4: small books (parallelogram law, lattice count) -/

/-- Lattice points in a box with `‖w‖² ≤ R`: at most `2 ^ R 3 ^ d`. -/
theorem card_lattice_le (d M R : ℕ) :
    #{w ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M) | nsq w ≤ R} ≤ 2 ^ R * 3 ^ d := by
  sorry

open scoped Classical in
/-- Every edge of `G r d` has at most `12 ^ d` common neighbours. -/
theorem card_common_le {r d : ℕ} (hr : 2 ≤ r) (u v : V r d) (h : (G r d).Adj u v) :
    #{w | (G r d).Adj u w ∧ (G r d).Adj v w} ≤ 12 ^ d := by
  sorry

/-! ### Section 5: assembly -/

theorem erdos_80_parts_i : ¬ ∀ c : ℝ, 0 < c → c < 1 / 2 → ∃ ε > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < Erdos80.f c n := by
  sorry

end Erdos80Books
