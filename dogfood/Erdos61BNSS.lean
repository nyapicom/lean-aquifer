/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/61.lean, Apache-2.0),
`Erdos61.erdos_61.variants.bnss23`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-03-erdos61-bnss23.md).

証明済み（verify L1）。定義から 5.2 まではメモ `AquiferMemo.InducedDensity`（dogfood/Memo/InducedDensity.lean）。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity

/-
Proof sketch (Bucić–Nguyen–Scott–Seymour, "Induced subgraph density. I. A loglog step towards
Erdős–Hajnal", arXiv:2301.10147v3; numbers below are the paper's). Everything happens inside a
fixed ambient graph `G` on `V` and finite sets `S ⊆ V` (as in `Erdos61EH.lean`).
`ind H G S` = number of embeddings `f : α ↪ V` into `S` with `H = G.comap f` (induced copies).
`SparseTo G x A B`: every vertex of `A` has `≤ x |B|` neighbours in `B` (paper: "A is x-sparse to
B"; for `Gᶜ` this counts non-neighbours, as `A`, `B` are disjoint where it is used).

(4.1) `exists_half_sparseTo`: `cross G A B ≤ c|A||B|` ⇒ some `A' ⊆ A`, `|A'| ≥ |A|/2`, is
    `2c`-sparse to `B` (Markov on degrees).
(4.2) `ind_ge_of_blowup`: a `(t, 1/k)`-blowup of `H` (`k = |H|`; disjoint `A_i` of size `t`, pairs
    `1/k`-sparse in `G` for non-edges and in `Gᶜ` for edges of `H`) gives `ind ≥ (t/k)^k`. Pick
    vertices one part at a time; each chosen vertex rules out `≤ t/k` of every later part.
(2.4) `ind_or_sparse_pair_of_nonadj`: `H`, `g`, `H' = H - g`, `a = b + (1 + c)k`, `A, B` disjoint, every vertex of `A`
    has `≥ x|B|` non-neighbours in `B`. Then (i) some `B' ⊆ B`, `|B'| ≥ x|B|`, has few copies of
    `H'`; or (ii) `ind H ≥ x^a |A||B|^(k-1)` (with `g ↦ A`, rest `↦ B`); or (iii) `A' ⊆ A`,
    `B' ⊆ B` with `|A'| ≥ x^a|A|`, `|B'| ≥ x^a|B|`, `cross ≤ 2x^c|A'||B'|`. Proof (paper §3):
    list the neighbours `h_1..h_d` of `g` in `H`; `H_t` = `H` with `g` joined only to `h_1..h_t`;
    `τ_t` = copies of `H_t` with `g ↦ A`, rest `↦ B`. Not (i) ⇒ `τ_0 ≥ x^(b+k-1)|A||B|^(k-1)`
    (non-neighbourhood of each `a ∈ A`). Not (ii) ⇒ some `t` with `τ_t < x^c τ_{t-1}`. For each
    embedding `ψ` of `H - {g, h_t}` into `B`: `U(ψ) ⊆ A` (correct pattern as `g` of `H_{t-1}`),
    `V(ψ) ⊆ B` (correct pattern as `h_t`). Non-adjacent pairs of `U(ψ) × V(ψ)` are copies of
    `H_{t-1}`, adjacent pairs copies of `H_t`. Averaging over `ψ` with
    `|U||V| ≥ τ_{t-1}/(2|B|^(k-2))` gives `ψ` with `cross ≤ 2x^c|U||V|`: (iii).
(4.3) `few_copies_or_many_or_sparse_pair`: constants `β, γ` (from `a₀`); for `0 < x ≤ 1/(8k)`: (1) `A ⊆ S`,
    `|A| ≥ x^β|S|`, few copies of `H - g` in `A`; or (2) `ind H ≥ x^γ |S|^k`; or (3) disjoint
    `A, B ⊆ S`, `|A| ≥ x^β|S|`, `|B| ≥ |S|/(2k)`, `B` `x`-sparse to `A` in `G` or `Gᶜ`.
    Proof (paper §4): `r_k = 0`, `r_i = a₀ + 2k + 1 + (k+1) r_{i+1}`, `β = r_1 + 3`,
    `γ = 2 r_1 + βk`, `t = ⌊x^(β-1)|S|⌋`, `t_i = x^(-r_i) t`, `q_i = x^(r_i)/k`. Take `J ⊊ H`
    induced, maximal with a `(t_|J|, q_|J|)`-blowup (`J = H` is excluded by 4.2 and not (2)).
    Pick `h ∉ J`. If many vertices outside the blowup have the wrong pattern to some `A_j`
    (`≤ x|A_j|` (non-)neighbours): (3). Otherwise apply 2.4 to `(Y, A_j)` for each `j` in turn
    (shrinking `Y` by `s = x^(r_k - r_{k+1})` each time; (i) of 2.4 gives (1), (ii) gives (2),
    (iii) and 4.1 give `C_j ⊆ A_j` and `X ⊆ Y`), and get a blowup of `J + h`: contradiction.
    (The paper first reduces to `1/x` an integer; use floors/ceilings instead if easier.)
(4.4) `exists_restrictedBlockade_of_ind_lt`: induction on `|H|`. Constants `k₁ = γ + 2dk`, `k₂ = k₂' + β + 2d`,
    `d = ⌈log (2k)⌉` (natural log here), `β, γ` from 4.3 with `a₀ = k₁'` of `H - g`. Take a
    restricted blockade `B_1..B_m` with `m` maximal, `|B_i| ≥ x^k₂|S|` (`i < m`),
    `|B_m| ≥ (2k)^(1-m)|S|`. If `m - 1 < 2 log(1/x)`, apply 4.3 to `B_m`: (2) is excluded by the
    hypothesis, (3) by maximality (split `B_m` into `A, B`), so (1): the induction hypothesis in
    `A` gives a restricted blockade, appended after `B_1..B_{m-1}`.
(5.1) `exists_divisive`: from 4.4, for `H`-free `S`: a blockade of length `≥ log(1/x)` and width
    `⌊x^d|S|⌋`, sparse in `G` or in `Gᶜ` (keep the indices of the majority side of 4.4).
(5.2) `dp_step` (paper's claim (1) in 5.2), `dp_iter`, `exists_sparse_of_freeOn_loglog`: `DP m ε₁ ε₂ β` = every `H`-free
    `F` with `|F| ≥ m` has `T ⊆ F`, `|T| ≥ β|F|`, sparse (`ε₁`) in `G` or (`ε₂`) in `Gᶜ`.
    Step: blockade of length `L` with `p ≤ zL`, `2x ≤ (1-z)ε_i`, width `≥ 2η|F|`; build
    `C_L, …, C_1` backwards: `B_i' ⊆ B_i` (`≥ |B_i|/2`, `2x`-sparse to the union `D_i` of later
    `C`'s, by 4.1), `C_i ⊆ B_i'` from `DP (ηm) (pε₁) ε₂ γ₁` (if `Gᶜ`-sparse: done), trimmed to
    `⌈ηγ₁|F|⌉` (memo `exists_subset_card_eq_sparse`). `T = ⋃ C_i` is `ε₁`-sparse.
    Iterate `t` times with `p^t ε² ≥ 1` (`dp_one` at the bottom). Parameters: `z = 1/2`,
    `x = ε/4`, `L = ⌈log(4/ε)⌉₊`, `p = L/2`, `η = x^d/4`; `δ = x^d η^t / 2`.
(5.3) `final_bound`, `bnss23`: `ε = exp(-D √(log n log log n))` with `D² ≈ 1/(8C)`: `δ ≥ n^(-1/2)`,
    then the Turán-type memo `exists_indep_min_of_sparse` gives a clique or an independent set of
    size `≥ min(√n/4, 1/(8ε)) ≥ exp(c √(log n log log n))`.
-/

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61BNSSDogfood

open AquiferMemo


/-! ### Section 5: (5.3) the conclusion -/

/-- (5.3, analytic part) -/
theorem final_bound (C ε₀ : ℝ) (hC : 0 < C) (hε₀ : 0 < ε₀) : ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      exp (c * sqrt (Real.log n * Real.log (Real.log n))) ≤
        min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
          (1 / (8 * ε)) := by
  set D : ℝ := 1 / (4 * (C + 1)) with hD
  have hD0 : 0 < D := by positivity
  have hD4 : D ≤ 1 / 4 := by
    rw [hD, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hCD : C * D ^ 2 ≤ 1 / 16 := by
    rw [hD, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog2 := Real.log_two_lt_d9
  have h42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h82 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  set M : ℝ := max (max 8 (-4 * Real.log D)) (max (14 / D) ((|Real.log ε₀| + 1) / D)) with hM
  refine ⟨D / 2, by positivity, ?_⟩
  have hev := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp] at hn
  set l := Real.log n with hl
  set lam := Real.log l with hlam
  have hM8 : 8 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hMD : -4 * Real.log D ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hM14 : 14 / D ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hMe : (|Real.log ε₀| + 1) / D ≤ lam := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hl0 : 0 < l := by
    rcases (Real.log_nonneg hnR).lt_or_eq with h | h
    · exact h
    · have h0 : l = 0 := by rw [hl]; exact h.symm
      rw [hlam, h0, Real.log_zero] at hM8; linarith
  have hlaml : lam ≤ l - 1 := Real.log_le_sub_one_of_pos hl0
  set s := sqrt (l * lam) with hs
  have hs2 : s ^ 2 = l * lam := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : s ≤ l := by nlinarith
  have hslam : lam ≤ s := by nlinarith
  set u := D * s with hu
  have hDs14 : 14 ≤ u := by
    rw [div_le_iff₀ hD0] at hM14; nlinarith
  have hDse : |Real.log ε₀| + 1 ≤ u := by
    rw [div_le_iff₀ hD0] at hMe; nlinarith
  refine ⟨exp (-u), exp_pos _, ?_, ?_⟩
  · have : -u < Real.log ε₀ := by
      have := neg_abs_le (Real.log ε₀); linarith
    calc exp (-u) < exp (Real.log ε₀) := exp_lt_exp.mpr this
      _ = ε₀ := exp_log hε₀
  have hlogu : Real.log (1 / exp (-u)) = u := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlogu]
  -- `log u ≥ lam / 4`
  have hu0 : 0 < u := by linarith
  have hspos : 0 < s := by nlinarith
  have hlogs : Real.log s = (l.log + Real.log lam) / 2 := by
    rw [hs, Real.log_sqrt (by positivity), Real.log_mul hl0.ne' (by linarith)]
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg (by linarith)
  have hlogu4 : lam / 4 ≤ Real.log u := by
    rw [hu, Real.log_mul hD0.ne' hspos.ne', hlogs, ← hlam]; linarith
  have hlogu0 : 0 < Real.log u := by linarith
  have hX : C * u ^ 2 / Real.log u ≤ l / 4 := by
    rw [div_le_iff₀ hlogu0, hu, mul_pow, hs2]
    have : C * (D ^ 2 * (l * lam)) = (C * D ^ 2) * (l * lam) := by ring
    rw [this]
    have hll : 0 ≤ l * lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogu4 hl0.le]
  have hcs : D / 2 * s ≤ l / 8 := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  apply le_min
  · rw [le_div_iff₀ (by norm_num)]
    calc exp (D / 2 * s) * 4 = exp (D / 2 * s + Real.log 4) := by
          rw [Real.exp_add, exp_log (by norm_num)]
      _ ≤ exp (-(C * u ^ 2 / Real.log u) + l) := by
          rw [exp_le_exp]; linarith
      _ = exp (-(C * u ^ 2 / Real.log u)) * n := by
          rw [Real.exp_add, hl, exp_log hn0]
  · rw [le_div_iff₀ (by positivity)]
    calc exp (D / 2 * s) * (8 * exp (-u)) = exp (D / 2 * s + Real.log 8 + -u) := by
          rw [Real.exp_add, Real.exp_add, exp_log (by norm_num)]; ring
      _ ≤ exp 0 := by
          have : D / 2 * s = u / 2 := by rw [hu]; ring
          rw [exp_le_exp, this]; linarith
      _ = 1 := Real.exp_zero

theorem bnss23 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (Real.log n * Real.log (Real.log n)))) := by
  intro α _ _ H
  obtain ⟨C, ε₀, hC, hε₀, h52⟩ := exists_sparse_of_freeOn_loglog H
  obtain ⟨c, hc, hev⟩ := final_bound C ε₀ hC hε₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n ⟨ε, hε0, hε, hb⟩ G hG
  have hF : FreeOn H G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  obtain ⟨T, hTc, hT⟩ := h52 G ε hε0 hε hF
  rw [Fintype.card_fin] at hTc
  have key : min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
      (1 / (8 * ε)) ≤ min ((T.card : ℝ) / 4) (1 / (8 * ε)) :=
    min_le_min (by linarith) le_rfl
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    rw [← indepNum_compl]
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))

end Erdos61BNSSDogfood
