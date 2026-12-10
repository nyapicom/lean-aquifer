/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/78.lean (Apache-2.0):
`Erdos78.erdos_78.variants.nonconstructive`, R(k) > Cᵏ for some C > 1 (Erdős 1947,
"Some remarks on the theory of graphs", Bull. AMS 53, the counting argument).

Proof plan (C = 5/4, n = 2 ^ (k / 2)):
1. `exists_ramsey`: finite Ramsey (every graph on `4 ^ k` vertices has a `k`-clique or an
   independent `k`-set), so the set in `graphRamsey` is nonempty.
2. `lt_diagonalRamsey`: a graph on `Fin n` with no `k`-clique and no independent `k`-set gives
   `n < diagonalRamsey k` (restrict it to `Fin m` for `m ≤ n`).
3. `exists_good_graph`: counting. Of the `2 ^ (n.choose 2)` graphs on `Fin n`, those with a
   given `k`-set as a clique (or independent set) number `2 ^ (n.choose 2 - k.choose 2)`; if
   `2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) < 2 ^ (n.choose 2)`, some graph has neither.
4. `count_lt`: that inequality for `n = 2 ^ (k / 2)` and `k ≥ 3`
   (`n.choose k ≤ n ^ k / k!`, `n ^ k ≤ 2 ^ (k * k / 2)`, `2 * 2 ^ (k / 2) < k!`).
5. `nonconstructive`: `(5/4) ^ k < 2 ^ (k / 2) < diagonalRamsey k` for large `k`.

Next: Finish (verify, memo, log).
-/
import FormalConjectures.ErdosProblems.«78»

/-! Erdős's lower bound R(k) > Cᵏ for the diagonal Ramsey numbers. -/

open Filter SimpleGraph

namespace Erdos78Nonconstructive

/-! ### Section 1: finite Ramsey -/

/-- Off-diagonal finite Ramsey for graphs (Erdős–Szekeres, with the bound `2 ^ (a + b)`): inside
any finite set `s` of at least `2 ^ (a + b)` vertices, a graph has an `a`-clique or an independent
set of size `b` (a `b`-clique of the complement). Use it to find a clique or an independent set
of given sizes in a large set of vertices. -/
theorem exists_isNClique_or_compl {V : Type*} (G : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (hs : 2 ^ (a + b) ≤ s.card) : ∃ t ⊆ s, G.IsNClique a t ∨ Gᶜ.IsNClique b t := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, a + b = n := ⟨_, rfl⟩
  induction n generalizing a b s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨∅, Finset.empty_subset _, Or.inl (isNClique_zero.2 rfl)⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨∅, Finset.empty_subset _, Or.inl (isNClique_zero.2 rfl)⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨∅, Finset.empty_subset _, Or.inr (isNClique_zero.2 rfl)⟩
    rw [hn, pow_succ] at hs
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    obtain ⟨v, hv⟩ : s.Nonempty := by rw [← Finset.card_pos]; omega
    set N := (s.erase v).filter (G.Adj v) with hN
    set M := (s.erase v).filter (fun w => ¬ G.Adj v w) with hM
    have hcard : N.card + M.card = s.card - 1 := by
      rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hNs : N ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
    have hMs : M ⊆ s := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1
    by_cases hNc : 2 ^ n ≤ N.card
    · obtain ⟨t, hts, ht | ht⟩ :=
        ih (a - 1) b N (by rwa [show a - 1 + b = n by omega]) (by omega)
      · refine ⟨insert v t, Finset.insert_subset hv (hts.trans hNs), Or.inl ?_⟩
        rw [show a = a - 1 + 1 by omega]
        exact ht.insert fun w hw => (Finset.mem_filter.1 (hts hw)).2
      · exact ⟨t, hts.trans hNs, Or.inr ht⟩
    · obtain ⟨t, hts, ht | ht⟩ :=
        ih a (b - 1) M (by rw [show a + (b - 1) = n by omega]; omega) (by omega)
      · exact ⟨t, hts.trans hMs, Or.inl ht⟩
      · refine ⟨insert v t, Finset.insert_subset hv (hts.trans hMs), Or.inr ?_⟩
        rw [show b = b - 1 + 1 by omega]
        refine ht.insert fun w hw => ?_
        have hw' := Finset.mem_filter.1 (hts hw)
        exact (compl_adj G v w).2 ⟨(Finset.ne_of_mem_erase hw'.1).symm, hw'.2⟩

/-- Finite Ramsey for graphs: every graph on at least `4 ^ k` vertices has a `k`-clique or an
independent set of size `k` (a `k`-clique of the complement). -/
theorem exists_ramsey (k : ℕ) {V : Type*} [Fintype V] (hV : 4 ^ k ≤ Fintype.card V)
    (G : SimpleGraph V) : ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k := by
  obtain ⟨t, -, ht | ht⟩ := exists_isNClique_or_compl G k k Finset.univ
    (by rw [Finset.card_univ, ← two_mul, pow_mul]; norm_num; exact hV)
  · exact Or.inl fun h => h t ht
  · exact Or.inr fun h => h t ht

/-! ### Section 2: from a witness graph to the Ramsey number -/

/-- A graph on `Fin n` with no `k`-clique and no independent `k`-set shows
`n < diagonalRamsey k`. -/
theorem lt_diagonalRamsey {n k : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k)
    (hGc : Gᶜ.CliqueFree k) : n < diagonalRamsey k := by
  unfold diagonalRamsey classicalRamsey graphRamsey
  set S := {m : ℕ | ∀ C : SimpleGraph (Fin m),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ} with hS
  have hne : S.Nonempty := ⟨4 ^ k, fun C => by
    rcases exists_ramsey k (by simp) C with h | h
    · exact Or.inl ((not_cliqueFree_iff_top_isContained k).1 h)
    · exact Or.inr ((not_cliqueFree_iff_top_isContained k).1 h)⟩
  by_contra hle
  push Not at hle
  have hm := Nat.sInf_mem hne
  set m := sInf S
  let f : Fin m ↪ Fin n := (Fin.castLEEmb hle)
  have hcompl : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [f.injective.ne_iff]
  rcases hm (G.comap f) with h | h
  · exact (not_cliqueFree_iff_top_isContained k).2
      (h.trans (Embedding.comap f G).isContained) hG
  · rw [hcompl] at h
    exact (not_cliqueFree_iff_top_isContained k).2
      (h.trans (Embedding.comap f Gᶜ).isContained) hGc

/-! ### Section 3: counting -/

/-- Subsets of `s` containing a fixed subset `t ⊆ s` number at most `2 ^ (#s - #t)` (each is
`t ∪ u` for some `u ⊆ s \ t`). Use it to bound how many edge sets (graphs) contain a fixed
set of edges, as in a union bound over cliques. -/
theorem card_powerset_filter_superset_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (hts : t ⊆ s) : ({A ∈ s.powerset | t ⊆ A} : Finset (Finset α)).card ≤ 2 ^ (s.card - t.card) := by
  calc _ ≤ ((s \ t).powerset.image (· ∪ t)).card := by
        apply Finset.card_le_card
        intro A hA
        rw [Finset.mem_filter, Finset.mem_powerset] at hA
        rw [Finset.mem_image]
        exact ⟨A \ t, Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hA.1 le_rfl),
          Finset.sdiff_union_of_subset hA.2⟩
    _ ≤ (s \ t).powerset.card := Finset.card_image_le
    _ = _ := by rw [Finset.card_powerset, Finset.card_sdiff_of_subset hts]

/-- The counting argument: if `2 * C(n, k) * 2 ^ (C(n, 2) - C(k, 2)) < 2 ^ C(n, 2)`, some graph
on `Fin n` has no `k`-clique and no independent `k`-set. -/
theorem exists_good_graph {n k : ℕ}
    (h : 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) < 2 ^ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  by_contra hcon
  push Not at hcon
  let T : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun s => s.offDiag.image (Function.uncurry Sym2.mk)
  set E := T Finset.univ with hE
  have hEcard : E.card = n.choose 2 := by
    rw [hE, Sym2.card_image_offDiag, Finset.card_univ, Fintype.card_fin]
  have hTE : ∀ s, T s ⊆ E := fun s =>
    Finset.image_subset_image (Finset.offDiag_mono (Finset.subset_univ s))
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let A : Finset (Fin n) → Finset (Finset (Sym2 (Fin n))) := fun s => {S ∈ E.powerset | T s ⊆ S}
  let B : Finset (Fin n) → Finset (Finset (Sym2 (Fin n))) :=
    fun s => {S ∈ E.powerset | T s ⊆ E \ S}
  have hA : ∀ s ∈ P, (A s).card ≤ 2 ^ (n.choose 2 - k.choose 2) := by
    intro s hs
    have := card_powerset_filter_superset_le (hTE s)
    rwa [hEcard, Sym2.card_image_offDiag, (Finset.mem_powersetCard.1 hs).2] at this
  have hB : ∀ s ∈ P, (B s).card ≤ 2 ^ (n.choose 2 - k.choose 2) := by
    intro s hs
    refine le_trans ?_ (hA s hs)
    calc (B s).card ≤ ((A s).image (E \ ·)).card := by
          apply Finset.card_le_card
          intro S hS
          simp only [B, Finset.mem_filter, Finset.mem_powerset] at hS
          refine Finset.mem_image.2 ⟨E \ S, ?_, Finset.sdiff_sdiff_eq_self hS.1⟩
          simp only [A, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset, hS.2⟩
      _ ≤ (A s).card := Finset.card_image_le
  have hcover : E.powerset ⊆ P.biUnion (fun s => A s ∪ B s) := by
    intro S hS
    let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    have key : ∃ s, G.IsNClique k s ∨ Gᶜ.IsNClique k s := by
      by_cases h1 : G.CliqueFree k
      · obtain ⟨s, hs⟩ : ∃ s, Gᶜ.IsNClique k s := by
          have h2 := hcon G h1
          rw [CliqueFree] at h2
          push Not at h2
          exact h2
        exact ⟨s, Or.inr hs⟩
      · rw [CliqueFree] at h1
        push Not at h1
        obtain ⟨s, hs⟩ := h1
        exact ⟨s, Or.inl hs⟩
    obtain ⟨s, hs⟩ := key
    have hsP : s ∈ P := Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, by rcases hs with h | h <;> exact h.card_eq⟩
    refine Finset.mem_biUnion.2 ⟨s, hsP, Finset.mem_union.2 ?_⟩
    rcases hs with h | h
    · left
      simp only [A, Finset.mem_filter]
      refine ⟨hS, fun e he => ?_⟩
      simp only [T, Finset.mem_image, Finset.mem_offDiag] at he
      obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := he
      have := h.isClique hx hy hxy
      simpa [G] using this.1
    · right
      simp only [B, Finset.mem_filter]
      refine ⟨hS, fun e he => ?_⟩
      have heE := hTE s he
      simp only [T, Finset.mem_image, Finset.mem_offDiag] at he
      obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := he
      have := h.isClique hx hy hxy
      rw [Finset.mem_sdiff]
      refine ⟨heE, ?_⟩
      simpa [G, hxy] using this
  have h1 := Finset.card_le_card hcover
  rw [Finset.card_powerset, hEcard] at h1
  have h2 := Finset.card_biUnion_le (s := P) (t := fun s => A s ∪ B s)
  have h3 : ∑ s ∈ P, (A s ∪ B s).card ≤ ∑ _s ∈ P, 2 * 2 ^ (n.choose 2 - k.choose 2) :=
    Finset.sum_le_sum fun s hs =>
      (Finset.card_union_le _ _).trans (by have := hA s hs; have := hB s hs; omega)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h3
  have h4 : n.choose k * (2 * 2 ^ (n.choose 2 - k.choose 2))
      = 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by ring
  omega

/-! ### Section 4: arithmetic -/

/-- `2 ^ (k / 2 + 1) < k!` for `k ≥ 3` (from `2! * 3 ^ (k - 2) ≤ k!`). -/
theorem two_pow_half_succ_lt_factorial {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k / 2 + 1) < k.factorial := by
  have h1 := Nat.factorial_mul_pow_le_factorial (m := 2) (n := k - 2)
  rw [show 2 + (k - 2) = k by omega] at h1
  have h2 : 2 ^ (k - 2) < 3 ^ (k - 2) := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3 : 2 ^ (k / 2 + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ']; congr 1; omega
  simp only [Nat.factorial_two, show (2 + 1 : ℕ) = 3 from rfl] at h1
  omega

/-- `(k / 2) * k ≤ k.choose 2 + k / 2`: with `m = k / 2`, `C(2m, 2) = 2m² - m` and
`C(2m + 1, 2) = m (2m + 1)`. -/
theorem half_mul_le_choose_two_add (k : ℕ) : k / 2 * k ≤ k.choose 2 + k / 2 := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring, Nat.mul_div_cancel_left (m * (2 * m - 1)) two_pos,
      show 2 * m / 2 = m by omega]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    nlinarith
  · rw [show (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left ((2 * m + 1) * m) two_pos,
      show (2 * m + 1) / 2 = m by omega]
    nlinarith

/-- The counting inequality holds for `n = 2 ^ (k / 2)` once `k ≥ 3`. -/
theorem count_lt {k : ℕ} (hk : 3 ≤ k) :
    2 * (2 ^ (k / 2)).choose k * 2 ^ ((2 ^ (k / 2)).choose 2 - k.choose 2)
      < 2 ^ (2 ^ (k / 2)).choose 2 := by
  rcases lt_or_ge (2 ^ (k / 2)) k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp
  have hc := Nat.choose_le_choose 2 h
  have hsplit : 2 ^ (2 ^ (k / 2)).choose 2
      = 2 ^ k.choose 2 * 2 ^ ((2 ^ (k / 2)).choose 2 - k.choose 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  have h1 : k.factorial * (2 ^ (k / 2)).choose k ≤ 2 ^ (k / 2 * k) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, pow_mul]
    exact Nat.descFactorial_le_pow _ _
  have h3 : 2 ^ (k / 2 * k) ≤ 2 ^ (k.choose 2 + k / 2) :=
    Nat.pow_le_pow_right (by norm_num) (half_mul_le_choose_two_add k)
  have h4 := two_pow_half_succ_lt_factorial hk
  have : k.factorial * (2 * (2 ^ (k / 2)).choose k) < k.factorial * 2 ^ k.choose 2 :=
    calc k.factorial * (2 * (2 ^ (k / 2)).choose k)
        = 2 * (k.factorial * (2 ^ (k / 2)).choose k) := by ring
      _ ≤ 2 * 2 ^ (k.choose 2 + k / 2) := by omega
      _ = 2 ^ (k / 2 + 1) * 2 ^ k.choose 2 := by ring
      _ < k.factorial * 2 ^ k.choose 2 := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
  exact Nat.lt_of_mul_lt_mul_left this

/-! ### Section 5: the statement -/

/-- `(5/4) ^ k < 2 ^ (k / 2)` for `k ≥ 3`: with `m = k / 2 ≥ 1`, `(5/4) ^ k ≤ (5/4) ^ (2m + 1)`
and `5 ^ (2m + 1) = 5 * 25 ^ m < 4 * 32 ^ m = 2 ^ m * 4 ^ (2m + 1)`. -/
theorem five_fourths_pow_lt {k : ℕ} (hk : 3 ≤ k) : (5 / 4 : ℝ) ^ k < 2 ^ (k / 2) := by
  set m := k / 2 with hmdef
  have hm : 1 ≤ m := by omega
  have h1 : (5 / 4 : ℝ) ^ k ≤ (5 / 4) ^ (2 * m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h25 : (25 : ℝ) ^ j ≤ 32 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : (5 / 4 : ℝ) ^ (2 * m + 1) < 2 ^ m := by
    rw [div_pow, div_lt_iff₀ (by positivity), hj]
    have e1 : (5 : ℝ) ^ (2 * (j + 1) + 1) = 125 * 25 ^ j := by
      rw [show 2 * (j + 1) + 1 = 3 + 2 * j by ring, pow_add, pow_mul]; norm_num
    have e2 : (2 : ℝ) ^ (j + 1) * 4 ^ (2 * (j + 1) + 1) = 128 * 32 ^ j := by
      rw [show 2 * (j + 1) + 1 = 3 + 2 * j by ring, pow_add (4 : ℝ), pow_mul (4 : ℝ), pow_succ,
        show (4 : ℝ) ^ 2 = 16 by norm_num, show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
      ring
    rw [e1, e2]
    nlinarith [pow_pos (show (0 : ℝ) < 25 by norm_num) j]
  linarith

/-- Erdős's lower bound: `R(k) > (5/4) ^ k` for all `k ≥ 3`. -/
theorem nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  refine ⟨5 / 4, by norm_num, eventually_atTop.2 ⟨3, fun k hk => ?_⟩⟩
  obtain ⟨G, hG, hGc⟩ := exists_good_graph (count_lt hk)
  have h := lt_diagonalRamsey G hG hGc
  have h' : ((2 ^ (k / 2) : ℕ) : ℝ) < (diagonalRamsey k : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact (five_fourths_pow_lt hk).trans h'

end Erdos78Nonconstructive
