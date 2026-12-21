import Mathlib
import FormalConjectures.ErdosProblems.«127»
import AquiferMemo.Counting
import AquiferMemo.SimpleGraph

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

/-- Core algebraic inequality for Alon's upper bound: from the two-step triangular
decomposition `m = n₁.choose 2 + r₁` (`r₁ < n₁`) and `r₁ = n₂.choose 2 + r₂` (`r₂ < n₂`)
for `m ≥ 1`, the bipartite edge bound `n₁²/4 + n₂²/4 + r₂` is at most
`m/2 + (√(8m+1) - 1)/8 + 2 m^(1/4)`. -/
lemma alon_upper_algebra {m n₁ r₁ n₂ r₂ : ℕ}
    (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hr₁ : r₁ < n₁) (hm_eq : m = n₁.choose 2 + r₁)
    (hn₂ : 1 ≤ n₂) (hr₂ : r₂ < n₂) (hr₁_eq : r₁ = n₂.choose 2 + r₂) :
    (n₁ : ℝ) ^ 2 / 4 + (n₂ : ℝ) ^ 2 / 4 + (r₂ : ℝ) ≤
      (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn₁1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₂1 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hr₁_lt : (r₁ : ℝ) ≤ (n₁ : ℝ) - 1 := by
    have : r₁ + 1 ≤ n₁ := hr₁
    have : (r₁ : ℝ) + 1 ≤ n₁ := by exact_mod_cast this
    linarith
  have hr₂_lt : (r₂ : ℝ) ≤ (n₂ : ℝ) - 1 := by
    have : r₂ + 1 ≤ n₂ := hr₂
    have : (r₂ : ℝ) + 1 ≤ n₂ := by exact_mod_cast this
    linarith
  have hmR : (m : ℝ) = (n₁ : ℝ) * ((n₁ : ℝ) - 1) / 2 + (r₁ : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hm_eq
    push_cast at h
    rw [Nat.cast_choose_two] at h
    exact h
  have hr₁R : (r₁ : ℝ) = (n₂ : ℝ) * ((n₂ : ℝ) - 1) / 2 + (r₂ : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hr₁_eq
    push_cast at h
    rw [Nat.cast_choose_two] at h
    exact h
  have hr₁_nn : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁
  have hr₂_nn : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have hid : (n₁ : ℝ) ^ 2 / 4 + (n₂ : ℝ) ^ 2 / 4 + (r₂ : ℝ) =
      (m : ℝ) / 2 + ((n₁ : ℝ) - 1) / 4 + ((n₂ : ℝ) - 1) / 4 + (r₂ : ℝ) / 2 + 1 / 2 := by
    linarith
  have hsqrt : 2 * (n₁ : ℝ) - 1 ≤ Real.sqrt (8 * (m : ℝ) + 1) := by
    refine (Real.le_sqrt (by linarith) (by positivity)).mpr ?_
    nlinarith only [hmR, hr₁_nn]
  have hn₂_sq : ((n₂ : ℝ) - 1) ^ 2 ≤ 2 * ((n₁ : ℝ) - 1) := by
    have h1 : ((n₂ : ℝ) - 1) ^ 2 ≤ (n₂ : ℝ) * ((n₂ : ℝ) - 1) := by nlinarith only [hn₂1]
    linarith
  have hn₂_pow4 : ((n₂ : ℝ) - 1) ^ 4 ≤ 16 * (m : ℝ) := by
    have h1 : ((n₂ : ℝ) - 1) ^ 4 ≤ (2 * ((n₁ : ℝ) - 1)) ^ 2 := by
      calc ((n₂ : ℝ) - 1) ^ 4
          = (((n₂ : ℝ) - 1) ^ 2) ^ 2 := by ring
        _ ≤ (2 * ((n₁ : ℝ) - 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hn₂_sq 2
    have h2 : ((n₁ : ℝ) - 1) ^ 2 ≤ (n₁ : ℝ) * ((n₁ : ℝ) - 1) := by nlinarith only [hn₁1]
    have h3 : (n₁ : ℝ) * ((n₁ : ℝ) - 1) ≤ 2 * (m : ℝ) := by linarith
    have h4 : (2 * ((n₁ : ℝ) - 1)) ^ 2 = 4 * ((n₁ : ℝ) - 1) ^ 2 := by ring
    linarith
  have hMpow4 : (2 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 16 * (m : ℝ) := by
    have hM : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (m : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    calc (2 * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 4
        = 16 * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = 16 * (m : ℝ) := by rw [hM]
  have hn₂_bound : (n₂ : ℝ) - 1 ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    linarith
  have hM_ge_one : 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  linarith

/-- For every `m : ℕ`, there exists a finite simple graph `G` with `m` edges such that every
bipartite subgraph `H ≤ G` has at most `m/2 + (√(8m+1) - 1)/8 + 2 m^(1/4)` edges. -/
lemma exists_graph_bipartite_edge_le (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.edgeSet.ncard = m ∧
      ∀ H : SimpleGraph V, H ≤ G → H.IsBipartite →
        (H.edgeSet.ncard : ℝ) ≤
          (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Empty, inferInstance, ⊥, by simp, ?_⟩
    intro H hHG _
    have hH : H = ⊥ := le_bot_iff.mp hHG
    subst hH
    norm_num [Real.zero_rpow]
  · obtain ⟨n₁, r₁, hn₁, hr₁, hm_eq⟩ := AquiferMemo.exists_choose_two_add m
    obtain ⟨n₂, r₂, hn₂, hr₂, hr₁_eq⟩ := AquiferMemo.exists_choose_two_add r₁
    refine ⟨Fin n₁ ⊕ (Fin n₂ ⊕ (Fin r₂ ⊕ Fin 1)), inferInstance,
      (⊤ : SimpleGraph (Fin n₁)) ⊕g
        ((⊤ : SimpleGraph (Fin n₂)) ⊕g completeBipartiteGraph (Fin r₂) (Fin 1)), ?_, ?_⟩
    · rw [AquiferMemo.ncard_edgeSet_sum, AquiferMemo.ncard_edgeSet_sum,
        AquiferMemo.ncard_edgeSet_top, AquiferMemo.ncard_edgeSet_top,
        AquiferMemo.ncard_edgeSet_completeBipartiteGraph]
      simp only [Fintype.card_fin, mul_one]
      omega
    · intro H hHG hHbip
      obtain ⟨hH₁_le, hH₂₃_le, hH₁_bip, hH₂₃_bip, hcard₁⟩ :=
        AquiferMemo.isBipartite_and_ncard_edgeSet_of_le_sum hHG hHbip
      obtain ⟨hH₂_le, hH₃_le, hH₂_bip, _, hcard₂⟩ :=
        AquiferMemo.isBipartite_and_ncard_edgeSet_of_le_sum hH₂₃_le hH₂₃_bip
      have hb₁ : 4 * (H.comap Sum.inl).edgeSet.ncard ≤ n₁ ^ 2 := by
        simpa [Fintype.card_fin] using
          AquiferMemo.four_mul_ncard_edgeSet_le_of_isBipartite hH₁_bip
      have hb₂ : 4 * ((H.comap Sum.inr).comap Sum.inl).edgeSet.ncard ≤ n₂ ^ 2 := by
        simpa [Fintype.card_fin] using
          AquiferMemo.four_mul_ncard_edgeSet_le_of_isBipartite hH₂_bip
      have hb₃ : ((H.comap Sum.inr).comap Sum.inr).edgeSet.ncard ≤ r₂ := by
        calc ((H.comap Sum.inr).comap Sum.inr).edgeSet.ncard
            ≤ (completeBipartiteGraph (Fin r₂) (Fin 1)).edgeSet.ncard :=
              Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH₃_le)
          _ = r₂ := by
              rw [AquiferMemo.ncard_edgeSet_completeBipartiteGraph]
              simp
      have hb₁R : ((H.comap Sum.inl).edgeSet.ncard : ℝ) ≤ (n₁ : ℝ) ^ 2 / 4 := by
        have h : (4 : ℝ) * ((H.comap Sum.inl).edgeSet.ncard : ℝ) ≤ (n₁ : ℝ) ^ 2 := by
          exact_mod_cast hb₁
        linarith
      have hb₂R : (((H.comap Sum.inr).comap Sum.inl).edgeSet.ncard : ℝ) ≤ (n₂ : ℝ) ^ 2 / 4 := by
        have h : (4 : ℝ) * (((H.comap Sum.inr).comap Sum.inl).edgeSet.ncard : ℝ) ≤ (n₂ : ℝ) ^ 2 := by
          exact_mod_cast hb₂
        linarith
      have hb₃R : (((H.comap Sum.inr).comap Sum.inr).edgeSet.ncard : ℝ) ≤ (r₂ : ℝ) := by
        exact_mod_cast hb₃
      have hcardR : (H.edgeSet.ncard : ℝ) =
          ((H.comap Sum.inl).edgeSet.ncard : ℝ) +
          (((H.comap Sum.inr).comap Sum.inl).edgeSet.ncard : ℝ) +
          (((H.comap Sum.inr).comap Sum.inr).edgeSet.ncard : ℝ) := by
        have hnat : H.edgeSet.ncard = (H.comap Sum.inl).edgeSet.ncard +
            ((H.comap Sum.inr).comap Sum.inl).edgeSet.ncard +
            ((H.comap Sum.inr).comap Sum.inr).edgeSet.ncard := by omega
        exact_mod_cast hnat
      have halg := alon_upper_algebra hm hn₁ hr₁ hm_eq hn₂ hr₂ hr₁_eq
      linarith

/-- Alon's upper bound for Erdős Problem 127: `f(m) ≪ m^(1/4)` for all `m : ℕ`. -/
theorem erdos_127_variants_alon_upper :
    ∃ C : ℝ, ∀ m : ℕ, (Erdos127.f m : ℝ) ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨2, fun m => ?_⟩
  unfold Erdos127.f
  apply AquiferMemo.nat_sSup_cast_le (by positivity)
  intro k hk
  obtain ⟨V, inst, G, hG, hbound⟩ := exists_graph_bipartite_edge_le m
  obtain ⟨H, hHG, hHbip, hHge⟩ := @hk V inst G hG
  have hHle := hbound H hHG hHbip
  linarith

end Erdos127AlonUpper
