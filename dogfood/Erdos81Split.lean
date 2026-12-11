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

Next: section 2 (frame), then 3–6 in order, one subagent each (rule 5a); section 1 is done.
The frame is the largest (~350 lines); state the loose-pair triangles via `Sym2` and use
`hdisj` + `hφ` for uniqueness.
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
  sorry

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
