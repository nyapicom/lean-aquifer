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

Next: Section 5 (erdos_80_parts_i): `c = 1/12`; for `ε` pick `r ≥ 2` with `(2r) ^ ε ≥ 12`,
`d ≥ 64 r ^ 4`, `n = 3 (2r) ^ d`; `f_le_of_graph` (Section 1) with `card_V`,
`card_edgeFinset_ge`, `exists_common`, `card_common_le`. Sections 1-4 are done.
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

/-- A sum over `ι → Ω` of (a function of the `i`-th coordinate) times (a function of the other
coordinates) is the product of the two sums. Use it to integrate out one coordinate of a
product measure on a finite power, e.g. for second moments of sums of independent copies. -/
theorem sum_pi_eval_mul {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (i : ι)
    (g : Ω → ℤ) (h : ({j // j ≠ i} → Ω) → ℤ) :
    ∑ p : ι → Ω, g (p i) * h (fun j => p j) = (∑ x, g x) * ∑ q, h q := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.funSplitAt i Ω) _ _ (fun p => rfl)

/-- Second moment of a sum of `d` independent uniform copies of a centred function. -/
theorem sum_sq_sum_eq {Ω : Type*} [Fintype Ω] (d : ℕ) (f : Ω → ℤ) (hf : ∑ x, f x = 0) :
    ∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = d * Fintype.card Ω ^ (d - 1) * ∑ x, f x ^ 2 := by
  have hdiag : ∀ i : Fin d, ∑ p : Fin d → Ω, f (p i) * f (p i) =
      Fintype.card Ω ^ (d - 1) * ∑ x, f x ^ 2 := by
    intro i
    have := sum_pi_eval_mul i (fun x => f x * f x) (fun _ => (1 : ℤ))
    simp only [mul_one] at this
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp [sq, mul_comm]
  have hoff : ∀ i j : Fin d, j ≠ i → ∑ p : Fin d → Ω, f (p i) * f (p j) = 0 := by
    intro i j hji
    rw [sum_pi_eval_mul i f (fun q => f (q ⟨j, hji⟩)), hf, zero_mul]
  calc ∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = ∑ p : Fin d → Ω, ∑ i, ∑ j, f (p i) * f (p j) := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ p : Fin d → Ω, f (p i) * f (p j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ p : Fin d → Ω, f (p i) * f (p i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => hoff i j hji) (by simp)]
    _ = _ := by simp [hdiag]; ring

open scoped Classical in
/-- At least three quarters of the pairs are good when `d ≥ 64 r ^ 4`. -/
theorem card_good_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 64 * r ^ 4 ≤ d) :
    3 * r ^ (2 * d) ≤ 4 * #{p : (Fin d → Fin r) × (Fin d → Fin r) | good p.1 p.2} := by
  have hd1 : 1 ≤ d := by have := pow_pos (by omega : 0 < r) 4; omega
  let g : Fin r × Fin r → ℤ := fun x => (r : ℤ) ^ 2 * ((x.1 : ℤ) - x.2) ^ 2 - S r
  have hg0 : ∑ x, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← Finset.mul_sum, Fintype.sum_prod_type, S, nsmul_eq_mul]
    push_cast; ring
  have hsq : ∀ u v : Fin r, ((u : ℤ) - v) ^ 2 ≤ (r : ℤ) ^ 2 := by
    intro u v
    have hu : ((u : ℕ) : ℤ) < r := by exact_mod_cast u.isLt
    have hv : ((v : ℕ) : ℤ) < r := by exact_mod_cast v.isLt
    exact sq_le_sq' (by omega) (by omega)
  have hS0 : 0 ≤ S r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : S r ≤ (r : ℤ) ^ 4 := by
    calc S r ≤ ∑ _u : Fin r, ∑ _v : Fin r, (r : ℤ) ^ 2 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hsq u v
      _ = (r : ℤ) ^ 4 := by simp; ring
  have hgsq : ∑ x, g x ^ 2 ≤ (r : ℤ) ^ 10 := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : Fin r × Fin r, ((r : ℤ) ^ 4) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => sq_le_sq' ?_ ?_
          · have := sq_nonneg ((x.1 : ℤ) - x.2)
            simp only [g]; nlinarith
          · have := hsq x.1 x.2
            simp only [g]; nlinarith
      _ = (r : ℤ) ^ 10 := by simp; ring
  have hX : ∀ a b : Fin d → Fin r, 4 * (r : ℤ) ^ 2 * nsq (fun i => (a i : ℤ) - b i) - 4 * d * S r
      = 4 * ∑ i, g (a i, b i) := by
    intro a b
    simp only [nsq, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum : ∑ p : (Fin d → Fin r) × (Fin d → Fin r), (∑ i, g (p.1 i, p.2 i)) ^ 2
      = d * ((r : ℤ) * r) ^ (d - 1) * ∑ x, g x ^ 2 := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fin r) (fun _ => Fin r)).sum_comp]
    have := sum_sq_sum_eq d g hg0
    simpa using this
  set T := (univ : Finset ((Fin d → Fin r) × (Fin d → Fin r))).filter (fun p => good p.1 p.2)
  set Bd := (univ : Finset ((Fin d → Fin r) × (Fin d → Fin r))).filter
    (fun p => ¬ good p.1 p.2)
  have hcard : #T + #Bd = r ^ (2 * d) := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_prod,
      Fintype.card_fun]
    simp only [Fintype.card_fin]; ring
  have hbad : ∀ p ∈ Bd, ((r : ℤ) ^ 2 * d) ^ 2 ≤ (4 * ∑ i, g (p.1 i, p.2 i)) ^ 2 := by
    intro p hp
    simp only [Bd, mem_filter, mem_univ, true_and, good, not_le, hX] at hp
    calc ((r : ℤ) ^ 2 * d) ^ 2 ≤ |4 * ∑ i, g (p.1 i, p.2 i)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hp.le 2
      _ = _ := sq_abs _
  have key : ((r : ℤ) ^ 2 * d) ^ 2 * #Bd ≤ 16 * (d * ((r : ℤ) * r) ^ (d - 1) * r ^ 10) := by
    have k1 : ((r : ℤ) ^ 2 * d) ^ 2 * #Bd = ∑ p ∈ Bd, ((r : ℤ) ^ 2 * d) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    have k2 : ∑ p ∈ Bd, ((r : ℤ) ^ 2 * d) ^ 2 ≤
        Bd.sum fun p : (Fin d → Fin r) × (Fin d → Fin r) => (4 * ∑ i, g (p.1 i, p.2 i)) ^ 2 :=
      sum_le_sum hbad
    have k3 : (Bd.sum fun p : (Fin d → Fin r) × (Fin d → Fin r) =>
        (4 * ∑ i, g (p.1 i, p.2 i)) ^ 2) ≤
        ∑ p : (Fin d → Fin r) × (Fin d → Fin r), (4 * ∑ i, g (p.1 i, p.2 i)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have k4 : ∑ p : (Fin d → Fin r) × (Fin d → Fin r), (4 * ∑ i, g (p.1 i, p.2 i)) ^ 2 =
        16 * ∑ p : (Fin d → Fin r) × (Fin d → Fin r), (∑ i, g (p.1 i, p.2 i)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    have k5 : 16 * (d * ((r : ℤ) * r) ^ (d - 1) * ∑ x, g x ^ 2) ≤
        16 * (d * ((r : ℤ) * r) ^ (d - 1) * r ^ 10) := by gcongr
    rw [k1]; rw [k4, hsum] at k3; linarith
  -- arithmetic
  have hR : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  set Q : ℤ := (r : ℤ) ^ (2 * (d - 1)) with hQ
  have hQpos : 0 < Q := by positivity
  have hpow : ((r : ℤ) * r) ^ (d - 1) = Q := by
    rw [hQ, ← sq, ← pow_mul]
  have e : ((r : ℤ)) ^ (2 * d) = Q * r ^ 2 := by
    rw [hQ, ← pow_add]; congr 1; omega
  rw [hpow] at key
  have hdpos : (0 : ℤ) < d := by positivity
  have hd' : 64 * (r : ℤ) ^ 4 ≤ d := by exact_mod_cast hd
  have h1 : (r : ℤ) ^ 4 * d * #Bd ≤ 16 * Q * r ^ 10 :=
    le_of_mul_le_mul_left (a := (d : ℤ)) (by nlinarith [key]) hdpos
  have hB0 : (0 : ℤ) ≤ #Bd := by positivity
  have h2 : (r : ℤ) ^ 8 * (4 * #Bd) ≤ (r : ℤ) ^ 8 * (Q * r ^ 2) := by
    have := mul_le_mul_of_nonneg_right hd' (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ 4 * #Bd)
    nlinarith
  have h3 : 4 * (#Bd : ℤ) ≤ Q * r ^ 2 := le_of_mul_le_mul_left h2 (by positivity)
  have hc : (#T : ℤ) + #Bd = Q * r ^ 2 := by
    have : ((#T + #Bd : ℕ) : ℤ) = ((r ^ (2 * d) : ℕ) : ℤ) := by rw [hcard]
    push_cast at this; rw [this, e]
  have : (3 * r ^ (2 * d) : ℤ) ≤ 4 * #T := by
    rw [e]; linarith
  exact_mod_cast this

open scoped Classical in
theorem card_edgeFinset_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 64 * r ^ 4 ≤ d) :
    3 * (2 * r) ^ (2 * d) ≤ 4 * #(G r d).edgeFinset := by
  set T := (univ : Finset ((Fin d → Fin r) × (Fin d → Fin r))).filter (fun p => good p.1 p.2)
  have hT : 3 * r ^ (2 * d) ≤ 4 * #T := card_good_ge hr hd
  let F : ((Fin d → Fin r) × (Fin d → Fin r)) × Fin (2 ^ d) × Fin (2 ^ d) → Sym2 (V r d) :=
    fun x => s(.inl (x.1.1, x.2.1), .inr (.inl (x.1.2, x.2.2)))
  have hinj : #(T ×ˢ (univ : Finset (Fin (2 ^ d) × Fin (2 ^ d)))) ≤ #(G r d).edgeFinset := by
    refine card_le_card_of_injOn F ?_ ?_
    · intro x hx
      simp only [coe_product, Set.mem_prod, mem_coe, T, mem_filter, mem_univ, true_and] at hx
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      show (G r d).Adj _ _
      rw [G, fromRel_adj]
      exact ⟨by simp, Or.inl hx.1⟩
    · intro x _ y _ hxy
      simp only [F, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
        ext <;> simp_all
      · simp at h1
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at hinj
  calc 3 * (2 * r) ^ (2 * d) = 3 * r ^ (2 * d) * (2 ^ d * 2 ^ d) := by ring
    _ ≤ 4 * #T * (2 ^ d * 2 ^ d) := Nat.mul_le_mul_right _ hT
    _ ≤ 4 * #(G r d).edgeFinset := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hinj

/-! ### Section 4: small books (parallelogram law, lattice count) -/

/-- `∑_{|k| ≤ M} 2 ^ (-|k|) = 3 - 2 · 2 ^ (-M)`: the two-sided geometric sum over a symmetric
integer interval. -/
theorem sum_Icc_half_pow_natAbs (M : ℕ) :
    ∑ k ∈ Icc (-(M : ℤ)) M, (1 / 2 : ℝ) ^ k.natAbs = 3 - 2 * (1 / 2) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Icc (-(M : ℤ)) M)) := by
      ext k; simp only [mem_Icc, mem_insert]; push_cast; omega
    have h1 : (-((M : ℤ) + 1)).natAbs = M + 1 := by omega
    have h2 : ((M : ℤ) + 1).natAbs = M + 1 := by omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, h1, h2, pow_succ]
    ring

/-- Lattice points in a box with `‖w‖² ≤ R`: at most `2 ^ R 3 ^ d`. -/
theorem card_lattice_le (d M R : ℕ) :
    #{w ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M) | nsq w ≤ R} ≤ 2 ^ R * 3 ^ d := by
  classical
  set box := Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M)
  let g : ℤ → ℝ := fun k => (1 / 2 : ℝ) ^ (k.natAbs ^ 2)
  have hnsq : ∀ w : Fin d → ℤ, nsq w = ((∑ i, (w i).natAbs ^ 2 : ℕ) : ℤ) := by
    intro w; simp [nsq]
  have h1 : ∀ w ∈ box.filter (fun w => nsq w ≤ R), (1 : ℝ) ≤ 2 ^ R * ∏ i, g (w i) := by
    intro w hw
    have hle : ∑ i, (w i).natAbs ^ 2 ≤ R := by
      have := (mem_filter.1 hw).2; rw [hnsq] at this; exact_mod_cast this
    simp only [g, Finset.prod_pow_eq_pow_sum]
    calc (1 : ℝ) = 2 ^ R * (1 / 2) ^ R := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ R * (1 / 2) ^ (∑ i, (w i).natAbs ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
          (by positivity)
  have h2 : ∑ k ∈ Icc (-(M : ℤ)) M, g k ≤ 3 := by
    calc ∑ k ∈ Icc (-(M : ℤ)) M, g k ≤ ∑ k ∈ Icc (-(M : ℤ)) M, (1 / 2 : ℝ) ^ k.natAbs := by
          refine sum_le_sum fun k _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          exact Nat.le_self_pow two_ne_zero _
      _ ≤ 3 := by rw [sum_Icc_half_pow_natAbs]; have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
                  linarith
  have : (#(box.filter (fun w => nsq w ≤ R)) : ℝ) ≤ 2 ^ R * 3 ^ d := by
    calc (#(box.filter (fun w => nsq w ≤ R)) : ℝ) = ∑ w ∈ box.filter (fun w => nsq w ≤ R), 1 := by
          simp
      _ ≤ ∑ w ∈ box.filter (fun w => nsq w ≤ R), 2 ^ R * ∏ i, g (w i) := sum_le_sum h1
      _ ≤ ∑ w ∈ box, 2 ^ R * ∏ i, g (w i) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 ^ R * ∏ _i : Fin d, ∑ k ∈ Icc (-(M : ℤ)) M, g k := by
          rw [← mul_sum, Finset.prod_univ_sum]
      _ ≤ 2 ^ R * ∏ _i : Fin d, (3 : ℝ) := by
          gcongr with i
      _ = 2 ^ R * 3 ^ d := by simp
  exact_mod_cast this

/-- Parallelogram law for the squared norm of integer vectors. -/
theorem nsq_add_add_nsq_sub {d : ℕ} (p y : Fin d → ℤ) :
    nsq (fun i => p i + y i) + nsq (fun i => p i - y i) = 2 * nsq p + 2 * nsq y := by
  simp only [nsq, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- If `‖p + y‖²`, `‖p - y‖²` and `‖p‖²` are all within `d / 4` of the same value (scaled by
`4 r²`), then `‖y‖² ≤ d` (parallelogram law). -/
theorem nsq_le_of_three {d r : ℕ} (hr : 0 < r) (K : ℤ) (p y u v : Fin d → ℤ)
    (hu : ∀ i, u i = p i + y i) (hv : ∀ i, v i = p i - y i)
    (h1 : |4 * (r : ℤ) ^ 2 * nsq u - K| ≤ (r : ℤ) ^ 2 * d)
    (h2 : |4 * (r : ℤ) ^ 2 * nsq v - K| ≤ (r : ℤ) ^ 2 * d)
    (h3 : |4 * (r : ℤ) ^ 2 * nsq p - K| ≤ (r : ℤ) ^ 2 * d) : nsq y ≤ d := by
  have eu : u = fun i => p i + y i := funext hu
  have ev : v = fun i => p i - y i := funext hv
  subst eu ev
  have para := congrArg (4 * (r : ℤ) ^ 2 * ·) (nsq_add_add_nsq_sub p y)
  rw [abs_le] at h1 h2 h3
  have hr2 : (0 : ℤ) < (r : ℤ) ^ 2 := by positivity
  have key : (r : ℤ) ^ 2 * (2 * nsq y) ≤ (r : ℤ) ^ 2 * d := by nlinarith
  have := le_of_mul_le_mul_left key hr2
  have hd : (0 : ℤ) ≤ d := by positivity
  have : 0 ≤ nsq y := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- A finite set mapped injectively into `{w ∈ [-M, M]^d | ‖w‖² ≤ d} × Fin (2 ^ d)` has at most
`12 ^ d` elements. -/
theorem card_le_of_injOn_lattice {α : Type*} {d : ℕ} (s : Finset α) (M : ℕ)
    (f : α → (Fin d → ℤ) × Fin (2 ^ d))
    (hbox : ∀ w ∈ s, ∀ i, -(M : ℤ) ≤ (f w).1 i ∧ (f w).1 i ≤ M)
    (hn : ∀ w ∈ s, nsq (f w).1 ≤ d) (hinj : Set.InjOn f s) : #s ≤ 12 ^ d := by
  classical
  have := card_le_card_of_injOn f (t := {w ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M) |
      nsq w ≤ d} ×ˢ (univ : Finset (Fin (2 ^ d)))) (fun w hw => by
        simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, Fintype.mem_piFinset,
          mem_Icc, mem_univ, and_true]
        exact ⟨hbox w hw, hn w hw⟩) hinj
  rw [card_product, card_univ, Fintype.card_fin] at this
  refine this.trans ?_
  calc _ ≤ 2 ^ d * 3 ^ d * 2 ^ d := Nat.mul_le_mul_right _ (card_lattice_le d M d)
    _ = 12 ^ d := by rw [show 12 = 2 * 3 * 2 by rfl, mul_pow, mul_pow]

/-- The map used to count common neighbours: an `A` vertex `(a', s')` goes to `(a' - a, s')`, a
`B` vertex `(b', t')` to `(b' - b, t')`, a `C` vertex `c` to `(c - a - b, 0)`. -/
def emb {r d : ℕ} (a b : Fin d → Fin r) : V r d → (Fin d → ℤ) × Fin (2 ^ d)
  | .inl (a', s') => (fun i => (a' i : ℤ) - a i, s')
  | .inr (.inl (b', t')) => (fun i => (b' i : ℤ) - b i, t')
  | .inr (.inr c) => (fun i => (c i : ℤ) - a i - b i, ⟨0, by positivity⟩)

theorem adj_iff {r d : ℕ} (x y : V r d) : (G r d).Adj x y ↔ x ≠ y ∧ (R r d x y ∨ R r d y x) := by
  rw [G, SimpleGraph.fromRel_adj]

open scoped Classical in
/-- An AB edge has at most `12 ^ d` common neighbours. -/
theorem card_common_AB {r d : ℕ} (hr : 0 < r) (a b : Fin d → Fin r) (s t : Fin (2 ^ d))
    (hab : good a b) :
    #{w | (G r d).Adj (.inl (a, s)) w ∧ (G r d).Adj (.inr (.inl (b, t))) w} ≤ 12 ^ d := by
  refine card_le_of_injOn_lattice _ (2 * r) (emb a b) ?_ ?_ ?_
  · intro w hw i
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c <;> simp [R] at hw
    have := (a i).isLt; have := (b i).isLt; have := (c i).isLt
    simp only [emb]; push_cast; omega
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c <;> simp [R] at hw
    obtain ⟨⟨b', hg1, hs1⟩, ⟨a', hg2, hs2⟩⟩ := hw
    simp only [emb]
    exact nsq_le_of_three hr _ (fun i => (a i : ℤ) - b i) _ _ _
      (fun i => by have := hs1 i; have := hs2 i; omega)
      (fun i => by have := hs1 i; have := hs2 i; omega) hg2 hg1 hab
  · intro w hw w' hw' he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, adj_iff] at hw hw'
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c <;> simp [R] at hw
    rcases w' with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw'
    simp only [emb, Prod.mk.injEq, funext_iff] at he
    congr 2; funext i; have := he.1 i; ext; omega


open scoped Classical in
/-- An AC edge `(a, s)`, `c = a + b` has at most `12 ^ d` common neighbours. -/
theorem card_common_AC {r d : ℕ} (hr : 0 < r) (a b : Fin d → Fin r) (s : Fin (2 ^ d))
    (c : Fin d → Fin (2 * r)) (hab : good a b) (hs : IsSum a b c) :
    #{w | (G r d).Adj (.inl (a, s)) w ∧ (G r d).Adj (.inr (.inr c)) w} ≤ 12 ^ d := by
  refine card_le_of_injOn_lattice _ (2 * r) (emb a b) ?_ ?_ ?_
  · intro w hw i
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    have := (b' i).isLt; have := (b i).isLt
    simp only [emb]; omega
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    obtain ⟨hg1, ⟨a', hg2, hs2⟩⟩ := hw
    simp only [emb]
    exact nsq_le_of_three hr _ (fun i => (a i : ℤ) - b' i) _ _ _
      (fun i => by have := hs i; have := hs2 i; omega)
      (fun i => by have := hs i; have := hs2 i; omega) hab hg2 hg1
  · intro w hw w' hw' he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, adj_iff] at hw hw'
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    rcases w' with ⟨a'', s''⟩ | ⟨b'', t''⟩ | c'' <;> simp [R] at hw'
    simp only [emb, Prod.mk.injEq, funext_iff] at he
    obtain ⟨he1, rfl⟩ := he
    congr 3; funext i; have := he1 i; ext; omega

open scoped Classical in
/-- A BC edge `(b, t)`, `c = a + b` has at most `12 ^ d` common neighbours. -/
theorem card_common_BC {r d : ℕ} (hr : 0 < r) (a b : Fin d → Fin r) (t : Fin (2 ^ d))
    (c : Fin d → Fin (2 * r)) (hab : good a b) (hs : IsSum a b c) :
    #{w | (G r d).Adj (.inr (.inl (b, t))) w ∧ (G r d).Adj (.inr (.inr c)) w} ≤ 12 ^ d := by
  refine card_le_of_injOn_lattice _ (2 * r) (emb a b) ?_ ?_ ?_
  · intro w hw i
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    have := (a' i).isLt; have := (a i).isLt
    simp only [emb]; omega
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, adj_iff] at hw
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    obtain ⟨hg1, ⟨b'', hg2, hs2⟩⟩ := hw
    simp only [emb]
    exact nsq_le_of_three hr _ (fun i => (a' i : ℤ) - b i) _ _ _
      (fun i => by have := hs i; have := hs2 i; omega)
      (fun i => by have := hs i; have := hs2 i; omega) hg2 hab hg1
  · intro w hw w' hw' he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, adj_iff] at hw hw'
    rcases w with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;> simp [R] at hw
    rcases w' with ⟨a'', s''⟩ | ⟨b'', t''⟩ | c'' <;> simp [R] at hw'
    simp only [emb, Prod.mk.injEq, funext_iff] at he
    obtain ⟨he1, rfl⟩ := he
    congr 2; funext i; have := he1 i; ext; omega

open scoped Classical in
/-- A directed edge `R u v` has at most `12 ^ d` common neighbours. -/
theorem card_common_le_of_R {r d : ℕ} (hr : 0 < r) (u v : V r d) (h : R r d u v) :
    #{w | (G r d).Adj u w ∧ (G r d).Adj v w} ≤ 12 ^ d := by
  rcases u with ⟨a, s⟩ | ⟨b, t⟩ | c <;> rcases v with ⟨a', s'⟩ | ⟨b', t'⟩ | c' <;>
    simp only [R] at h
  · exact card_common_AB hr a b' s t' h
  · obtain ⟨b, hg, hs⟩ := h
    exact card_common_AC hr a b s c' hg hs
  · obtain ⟨a, hg, hs⟩ := h
    exact card_common_BC hr a b t c' hg hs

open scoped Classical in
/-- Every edge of `G r d` has at most `12 ^ d` common neighbours. -/
theorem card_common_le {r d : ℕ} (hr : 2 ≤ r) (u v : V r d) (h : (G r d).Adj u v) :
    #{w | (G r d).Adj u w ∧ (G r d).Adj v w} ≤ 12 ^ d := by
  rcases ((adj_iff u v).1 h).2 with h' | h'
  · exact card_common_le_of_R (by omega) u v h'
  · simpa only [and_comm] using card_common_le_of_R (by omega) v u h'

/-! ### Section 5: assembly -/

theorem erdos_80_parts_i : ¬ ∀ c : ℝ, 0 < c → c < 1 / 2 → ∃ ε > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < Erdos80.f c n := by
  sorry

end Erdos80Books
