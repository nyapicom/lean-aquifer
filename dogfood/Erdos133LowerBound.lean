import Mathlib
import FormalConjectures.ErdosProblems.«133»
import AquiferMemo.SimpleGraph

/-!
# Erdős Problem 133 (`erdos_133.variants.lower_bound`)

The lower bound $f(n) \ge (1 - o(1))\sqrt{n}$ for the minimum maximum degree $f(n)$ of a
triangle-free graph on $n$ vertices of diameter $2$.

Proof sketch:
1. **Moore bound for diameter $\le 2$** (`AquiferMemo.card_le_sq_add_one_of_ediam_le_two`):
   For any finite simple graph $G$ with `G.ediam ≤ 2` and `∀ v, G.degree v ≤ d`, pick a base
   vertex $v_0$ (if nonempty). Every vertex $w$ has `edist v₀ w ≤ 2`, so $w = v_0$, or
   $w \in N(v_0)$, or $w \in N(u) \setminus \{v_0\}$ for some $u \in N(v_0)$. Counting gives
   $|V| \le 1 + |N(v_0)| + |N(v_0)|(d - 1) \le 1 + d + d(d - 1) = d^2 + 1$.
2. **Star graph diameter** (`AquiferMemo.ediam_starGraph_eq_two`):
   When $|V| \ge 3$ (there exist distinct $a, b \ne r$), `SimpleGraph.starGraph r` has
   every pair at distance $\le 2$ via $r$, and `edist a b = 2`, so `ediam = 2` and `diam = 2`.
3. **Nonemptiness + Moore bound for `Erdos133.f n`** (`le_sq_f_add_one`):
   For $n \ge 3$, `SimpleGraph.starGraph ⟨0, _⟩` on `Fin n` is triangle-free
   (`SimpleGraph.cliqueFree_starGraph_three`), has `diam = 2`, and max degree $\le n - 1$,
   so the defining set of `Erdos133.f n` is nonempty. By `Nat.sInf_mem`, some graph $G$ on
   `Fin n` achieves `G.diam = 2` (hence `G.ediam ≤ 2`) and max degree $\le f(n)$, so
   $n \le f(n)^2 + 1$.
4. **Asymptotic conclusion** (`erdos_133_variants_lower_bound`):
   For $\varepsilon \ge 1$, $(1 - \varepsilon)\sqrt{n} \le 0 \le f(n)$.
   For $0 < \varepsilon < 1$, let $\delta = 1 - (1 - \varepsilon)^2 > 0$ and
   $N = \max(3, \lceil 1 / \delta \rceil_+)$. For $n \ge N$,
   $((1 - \varepsilon)\sqrt{n})^2 = (1 - \varepsilon)^2 n \le n - 1 \le f(n)^2$, hence
   $(1 - \varepsilon)\sqrt{n} \le f(n)$.
-/

open Filter Real SimpleGraph

namespace Erdos133LowerBound

/-- For every `n ≥ 3`, the defining set of `Erdos133.f n` is nonempty (witnessed by a star
graph) and `n ≤ (Erdos133.f n) ^ 2 + 1` by the diameter-2 Moore bound. -/
lemma le_sq_f_add_one {n : ℕ} (hn : 3 ≤ n) :
    n ≤ (Erdos133.f n) ^ 2 + 1 := by
  classical
  have hne : {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧
      ∀ v : Fin n, G.degree v ≤ d}.Nonempty := by
    refine ⟨n, SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n),
      SimpleGraph.cliqueFree_starGraph_three _, ?_, ?_⟩
    · have hed : (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).ediam = 2 := by
        refine AquiferMemo.ediam_starGraph_eq_two (⟨0, by omega⟩ : Fin n)
          ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
        all_goals simp [Fin.ext_iff]
      have hne_top : (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).ediam ≠ ⊤ := by
        rw [hed]; decide
      have hcast := SimpleGraph.natCast_diam_eq_ediam_iff.2 hne_top
      rw [hed] at hcast
      exact_mod_cast hcast
    · intro v
      have hlt := SimpleGraph.degree_lt_card_verts
        (G := SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) v
      simp only [Fintype.card_fin] at hlt
      exact le_of_lt (by convert hlt)
  have hf_mem : ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧
      ∀ v : Fin n, G.degree v ≤ Erdos133.f n := by
    have hmem := Nat.sInf_mem hne
    rw [Erdos133.f]
    convert hmem
  obtain ⟨G, _hcf, hdiam, hdeg⟩ := hf_mem
  have hne_top : G.ediam ≠ ⊤ :=
    SimpleGraph.ediam_ne_top_of_diam_ne_zero (by omega)
  have hed : G.ediam ≤ 2 := by
    have hcast := SimpleGraph.natCast_diam_eq_ediam_iff.2 hne_top
    rw [← hcast, hdiam]
    norm_cast
  simpa using AquiferMemo.card_le_sq_add_one_of_ediam_le_two G (fun v => by convert hdeg v) hed

/-- Erdős Problem 133 lower bound: for every `ε > 0`, eventually `(1 - ε) * √n ≤ f n`. -/
theorem erdos_133_variants_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 - ε) * √↑n ≤ ↑(Erdos133.f n) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun n => ?_
    have h1 : (1 - ε) * √(n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hε1
    have hδ : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
    refine Filter.eventually_atTop.2 ⟨max 3 ⌈1 / (1 - (1 - ε) ^ 2)⌉₊, fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hnδ_nat : ⌈1 / (1 - (1 - ε) ^ 2)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    have hnδ : 1 / (1 - (1 - ε) ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hnδ_nat)
    have hmul : 1 ≤ (1 - (1 - ε) ^ 2) * (n : ℝ) := by
      have := (div_le_iff₀ hδ).1 hnδ
      linarith
    have hmoore : (n : ℝ) ≤ (Erdos133.f n : ℝ) ^ 2 + 1 := by
      exact_mod_cast le_sq_f_add_one hn3
    have hsq : ((1 - ε) * √(n : ℝ)) ^ 2 ≤ (Erdos133.f n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      nlinarith
    have hnonneg : 0 ≤ (Erdos133.f n : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((Erdos133.f n : ℝ) - (1 - ε) * √(n : ℝ))]

end Erdos133LowerBound
