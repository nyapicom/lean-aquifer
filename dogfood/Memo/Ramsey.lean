/-
Memo entries on Ramsey theory (Aquifer dogfooding, 2026-12): infinite Ramsey for sequences of
naturals (Erdős 70) and finite Ramsey for graphs with Erdős's counting lower bound (Erdős 78).
-/
import Mathlib

/-! Infinite Ramsey for pairs and triples of natural numbers. -/

namespace AquiferMemo

/-- Pigeonhole for sequences: a sequence with values in a finite type is constant along a
strictly increasing subsequence (to extract a monochromatic subsequence). -/
theorem exists_strictMono_const {β : Type*} [Finite β] (b : ℕ → β) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ k, ∀ i, b (ψ i) = k := by
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber b
  have hI : (b ⁻¹' {k}).Infinite := Set.infinite_coe_iff.mp hk
  exact ⟨Nat.nth (· ∈ b ⁻¹' {k}), Nat.nth_strictMono hI, k,
    fun i => by simpa using Nat.nth_mem_of_infinite hI i⟩

/-- The diagonal construction behind infinite Ramsey: if every infinite set of naturals has an
infinite subset `T` with a label `b` such that `Q a T b` (for any given `a`), and `Q` passes to
subsets, then there is an increasing sequence `x` with labels `b i` such that
`Q (x i) {x j | j > i} (b i)` for every `i`. -/
theorem exists_diag_seq {β : Type*} (Q : ℕ → Set ℕ → β → Prop)
    (hQ : ∀ a T T' b, T' ⊆ T → Q a T b → Q a T' b)
    (step : ∀ a (S : Set ℕ), S.Infinite → ∃ T ⊆ S, T.Infinite ∧ ∃ b, Q a T b) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ ∃ b : ℕ → β, ∀ i, Q (x i) (x '' Set.Ioi i) (b i) := by
  have step' : ∀ S : {S : Set ℕ // S.Infinite}, ∃ T : {T : Set ℕ // T.Infinite},
      T.1 ⊆ S.1 \ Set.Iic (sInf S.1) ∧ ∃ b, Q (sInf S.1) T.1 b := by
    intro S
    obtain ⟨T, hTS, hT, b, hb⟩ := step (sInf S.1) _ (S.2.sdiff (Set.finite_Iic _))
    exact ⟨⟨T, hT⟩, hTS, b, hb⟩
  choose g hg using step'
  let f : ℕ → {S : Set ℕ // S.Infinite} := fun n => g^[n] ⟨Set.univ, Set.infinite_univ⟩
  have hf : ∀ n, f (n + 1) = g (f n) := fun n => Function.iterate_succ_apply' g n _
  choose b hb using fun n => (hg (f n)).2
  have hsub : ∀ n, (f (n + 1)).1 ⊆ (f n).1 \ Set.Iic (sInf (f n).1) := fun n => by
    rw [hf]; exact (hg (f n)).1
  have hanti : Antitone fun n => (f n).1 :=
    antitone_nat_of_succ_le fun n => (hsub n).trans Set.sdiff_subset
  have hmem : ∀ n, sInf (f n).1 ∈ (f n).1 := fun n => Nat.sInf_mem (f n).2.nonempty
  refine ⟨fun n => sInf (f n).1, strictMono_nat_of_lt_succ fun n => ?_, b, fun i => ?_⟩
  · have := (hsub n (hmem (n + 1))).2
    simpa using this
  · refine hQ _ (g (f i)).1 _ _ ?_ (hb i)
    rintro _ ⟨j, hj, rfl⟩
    rw [← hf]
    exact hanti (Nat.succ_le_of_lt hj) (hmem j)

/-- Infinite Ramsey theorem for pairs with finitely many colours: a colouring of the pairs `i < j`
of `ℕ` is constant on the pairs of some infinite (strictly increasing) subsequence. Use it to
extract a monochromatic subsequence from a sequence with a pair colouring. -/
theorem ramsey_pairs_nat {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k, ∀ i j, i < j → c (φ i) (φ j) = k := by
  obtain ⟨x, hx, b, hb⟩ := exists_diag_seq (fun a T k => ∀ y ∈ T, c a y = k)
    (fun a T T' k h hT y hy => hT y (h hy))
    (fun a S hS => by
      have := hS.to_subtype
      obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber (fun y : S => c a y)
      refine ⟨Subtype.val '' ((fun y : S => c a y) ⁻¹' {k}), ?_, ?_, k, ?_⟩
      · rintro _ ⟨y, _, rfl⟩; exact y.2
      · exact (Set.infinite_coe_iff.mp hk).image Subtype.val_injective.injOn
      · rintro _ ⟨y, hy, rfl⟩; exact hy)
  obtain ⟨ψ, hψ, k, hk⟩ := exists_strictMono_const b
  refine ⟨x ∘ ψ, hx.comp hψ, k, fun i j hij => ?_⟩
  rw [← hk i]
  exact hb (ψ i) _ ⟨ψ j, hψ hij, rfl⟩

/-- Infinite Ramsey for pairs inside an infinite set of naturals: a finite colouring of pairs
`y < z` is constant on the pairs of some infinite subset. -/
theorem ramsey_pairs_set {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) {S : Set ℕ} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ k, ∀ y ∈ T, ∀ z ∈ T, y < z → c y z = k := by
  have he : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hS
  obtain ⟨φ, hφ, k, hk⟩ := ramsey_pairs_nat fun i j => c (Nat.nth (· ∈ S) i) (Nat.nth (· ∈ S) j)
  refine ⟨Set.range (Nat.nth (· ∈ S) ∘ φ), ?_,
    Set.infinite_range_of_injective (he.comp hφ).injective, k, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact Nat.nth_mem_of_infinite hS _
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact hk i j ((he.comp hφ).lt_iff_lt.mp h)

open scoped Classical in
/-- Infinite Ramsey theorem for triples with two colours: a colouring (a predicate) of the triples
`i < j < k` of `ℕ` holds on all triples of some infinite subsequence or fails on all of them. -/
theorem ramsey_triples_nat (c : ℕ → ℕ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ i j k, i < j → j < k → c (φ i) (φ j) (φ k)) ∨
        (∀ i j k, i < j → j < k → ¬ c (φ i) (φ j) (φ k))) := by
  obtain ⟨x, hx, b, hb⟩ := exists_diag_seq (β := Bool)
    (fun a T k => ∀ y ∈ T, ∀ z ∈ T, y < z → (c a y z ↔ k = true))
    (fun a T T' k h hT y hy z hz => hT y (h hy) z (h hz))
    (fun a S hS => by
      obtain ⟨T, hTS, hT, k, hk⟩ := ramsey_pairs_set (fun y z => decide (c a y z)) hS
      exact ⟨T, hTS, hT, k, fun y hy z hz hyz => by rw [← hk y hy z hz hyz]; simp⟩)
  obtain ⟨ψ, hψ, k, hk⟩ := exists_strictMono_const b
  have key : ∀ i j l, i < j → j < l → (c (x (ψ i)) (x (ψ j)) (x (ψ l)) ↔ k = true) := by
    intro i j l hij hjl
    rw [← hk i]
    exact hb (ψ i) _ ⟨ψ j, hψ hij, rfl⟩ _ ⟨ψ l, hψ (hij.trans hjl), rfl⟩ (hx (hψ hjl))
  refine ⟨x ∘ ψ, hx.comp hψ, ?_⟩
  cases k
  · right; intro i j l hij hjl h; simpa using (key i j l hij hjl).mp h
  · left; intro i j l hij hjl; exact (key i j l hij hjl).mpr rfl


/-! Finite Ramsey for graphs and Erdős's counting lower bound
(from dogfood/Erdos78Nonconstructive.lean, 2026-12-11). -/

section FiniteRamsey

open SimpleGraph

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
theorem exists_cliqueFree_and_compl_of_count {n k : ℕ}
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
theorem ramsey_count_lt {k : ℕ} (hk : 3 ≤ k) :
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

/-- Erdős's lower bound graph (1947): for `k ≥ 3` some graph on `2 ^ (k / 2)` vertices has no
`k`-clique and no independent set of size `k`, so `R(k, k) > 2 ^ (k / 2)`. -/
theorem exists_ramsey_lower_graph {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))), G.CliqueFree k ∧ Gᶜ.CliqueFree k :=
  exists_cliqueFree_and_compl_of_count (ramsey_count_lt hk)

end FiniteRamsey

/-! Forests (from Erdős 79, dogfood/Erdos79Minimal.lean): a forest on `t` vertices embeds in
every graph of minimum degree `≥ t - 1` (greedily, leaf by leaf), so a graph without it has a
greedy independent set of size `≥ #S / t`; handshake with `Set.ncard`. -/

section Forests

open SimpleGraph Finset

/-- Handshake lemma with the edge count as `Set.ncard` (no `Fintype` instance on the edge
set to match). -/
theorem sum_degrees_eq_two_mul_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
  rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  -- the resident environment may pick another `Fintype` instance on the edge set
  congr <;> exact Subsingleton.elim _ _

/-- Handshake bound: a graph on `n` vertices without isolated vertices has `n ≤ 2 e`. -/
theorem card_le_two_mul_ncard_edgeSet {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hH : ∀ v, 0 < H.degree v) :
    Fintype.card V ≤ 2 * H.edgeSet.ncard := by
  classical
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v, H.degree v := Finset.sum_le_sum fun v _ => hH v
    _ = 2 * H.edgeSet.ncard := sum_degrees_eq_two_mul_ncard H

/-- A forest has a leaf in every nonempty vertex set: some `x ∈ A` has at most one neighbour
in `A`. To order the vertices of a forest so that each has at most one earlier neighbour. -/
theorem exists_le_one_nbr_of_isAcyclic {α : Type*} {F : SimpleGraph α} (hF : F.IsAcyclic)
    (A : Finset α) (hA : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, F.Adj x y → F.Adj x z → y = z := by
  classical
  by_contra hne
  push Not at hne
  have : Nonempty (A : Set α) := hA.to_subtype
  have h1 := (hF.induce (A : Set α)).ncard_edgeSet_add_one_le_card
  have h2 := sum_degrees_eq_two_mul_ncard (F.induce (A : Set α))
  have h3 : ∀ v, 2 ≤ (F.induce (A : Set α)).degree v := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := hne x hx
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.2 ⟨⟨y, hy⟩, by simpa using hxy, ⟨z, hz⟩,
      by simpa using hxz, fun h => hyz (congrArg Subtype.val h)⟩
  have h4 : 2 * Fintype.card (A : Set α) ≤ ∑ v, (F.induce (A : Set α)).degree v := by
    calc 2 * Fintype.card (A : Set α) = ∑ _v : (A : Set α), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => h3 v
  rw [Nat.card_eq_fintype_card] at h1
  omega

/-- Greedy embedding of a forest: if every vertex of a nonempty set `S` has at least
`card α - 1` neighbours in `S`, then any finite part `A` of the forest `F` maps injectively
into `S` preserving adjacency. -/
theorem exists_injOn_hom_of_isAcyclic {α β : Type*} [Fintype α] [DecidableEq β]
    {F : SimpleGraph α} (hF : F.IsAcyclic) {C : SimpleGraph β} [DecidableRel C.Adj]
    {S : Finset β} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, Fintype.card α - 1 ≤ #{w ∈ S | C.Adj v w}) (A : Finset α) :
    ∃ f : α → β, Set.InjOn f A ∧ (∀ a ∈ A, f a ∈ S) ∧
      ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj (f a) (f b) := by
  classical
  induction hk : A.card generalizing A with
  | zero =>
    rw [Finset.card_eq_zero] at hk
    subst hk
    exact ⟨fun _ => hS.choose, by simp, by simp, by simp⟩
  | succ k ih =>
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hleaf⟩ := exists_le_one_nbr_of_isAcyclic hF A hAne
    set A' := A.erase x
    have hA' : A'.card = k := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨f, hinj, hmem, hadj⟩ := ih A' hA'
    have hAt : A.card ≤ Fintype.card α := Finset.card_le_univ A
    have himg : (A'.image f).card ≤ k := hA' ▸ Finset.card_image_le
    -- choose the image `y` of `x`
    obtain ⟨y, hyS, hyimg, hyadj⟩ : ∃ y ∈ S, y ∉ A'.image f ∧
        ∀ u ∈ A', F.Adj x u → C.Adj (f u) y := by
      by_cases hu : ∃ u ∈ A', F.Adj x u
      · obtain ⟨u, hu, hxu⟩ := hu
        have huS := hmem u hu
        obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := (A'.image f).erase (f u)) (t := {w ∈ S | C.Adj (f u) w}) (by
            have := hdeg _ huS
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem f hu)]
            have : 1 ≤ k := hA' ▸ Finset.card_pos.2 ⟨u, hu⟩
            omega)
        simp only [Finset.mem_filter] at hy
        refine ⟨y, hy.1, fun hy' => hyn (Finset.mem_erase.2 ⟨fun h => ?_, hy'⟩), ?_⟩
        · subst h; exact C.irrefl hy.2
        · intro u' hu' hxu'
          have : u' = u := hleaf u' (Finset.mem_of_mem_erase hu') u
            (Finset.mem_of_mem_erase hu) hxu' hxu
          subst this; exact hy.2
      · push Not at hu
        obtain ⟨v, hv⟩ := hS
        have h1 : #{w ∈ S | C.Adj v w} ≤ (S.erase v).card :=
          Finset.card_le_card fun w hw => by
            simp only [Finset.mem_filter] at hw
            exact Finset.mem_erase.2 ⟨fun h => C.irrefl (h ▸ hw.2), hw.1⟩
        rw [Finset.card_erase_of_mem hv] at h1
        have h2 := hdeg v hv
        have h3 : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hv⟩
        obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := A'.image f) (t := S) (by omega)
        exact ⟨y, hy, hyn, fun u hu' hxu => absurd hxu (hu u hu')⟩
    have hyimg' : ∀ a ∈ A', f a ≠ y := fun a ha h => hyimg (h ▸ Finset.mem_image_of_mem f ha)
    have hcases : ∀ a ∈ A, a = x ∨ (a ≠ x ∧ a ∈ A') := fun a ha => by
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.mem_erase.2 ⟨h, ha⟩⟩
    refine ⟨fun a => if a = x then y else f a, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only at hab
      rcases hcases a ha with rfl | ⟨hax, ha'⟩ <;> rcases hcases b hb with rfl | ⟨hbx, hb'⟩
      · rfl
      · simp only [↓reduceIte, hbx] at hab; exact absurd hab.symm (hyimg' b hb')
      · simp only [↓reduceIte, hax] at hab; exact absurd hab (hyimg' a ha')
      · simp only [hax, hbx, ↓reduceIte] at hab; exact hinj ha' hb' hab
    · intro a ha
      rcases hcases a ha with rfl | ⟨hax, ha'⟩
      · simpa using hyS
      · simpa [hax] using hmem a ha'
    · intro a ha b hb hab
      rcases hcases a ha with rfl | ⟨hax, ha'⟩ <;> rcases hcases b hb with rfl | ⟨hbx, hb'⟩
      · exact absurd hab F.irrefl
      · simpa [hbx] using (hyadj b hb' hab).symm
      · simpa [hax] using hyadj a ha' hab.symm
      · simpa [hax, hbx] using hadj a ha' b hb' hab

/-- A forest `F` is contained in every graph that has a nonempty vertex set `S` in which every
vertex has at least `card α - 1` neighbours. -/
theorem isContained_of_isAcyclic_of_degree {α β : Type*} [Fintype α] [DecidableEq β]
    {F : SimpleGraph α} (hF : F.IsAcyclic) {C : SimpleGraph β} [DecidableRel C.Adj]
    {S : Finset β} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, Fintype.card α - 1 ≤ #{w ∈ S | C.Adj v w}) : F.IsContained C := by
  obtain ⟨f, hinj, -, hadj⟩ := exists_injOn_hom_of_isAcyclic hF hS hdeg Finset.univ
  exact ⟨⟨⟨f, fun h => hadj _ (Finset.mem_univ _) _ (Finset.mem_univ _) h⟩,
    fun a b hab => hinj (by simp) (by simp) hab⟩⟩

/-- Greedy independent set: if every nonempty vertex set has a vertex with at most `t - 1`
neighbours in it (`t ≥ 1`), then every set of at least `t k` vertices contains an independent
set of `k` vertices (a clique of the complement). -/
theorem exists_isClique_compl_of_degenerate {β : Type*} [DecidableEq β] {C : SimpleGraph β}
    [DecidableRel C.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hlow : ∀ S : Finset β, S.Nonempty → ∃ v ∈ S, #{w ∈ S | C.Adj v w} + 1 ≤ t) (k : ℕ) :
    ∀ S : Finset β, t * k ≤ S.card → ∃ I ⊆ S, Cᶜ.IsClique (I : Set β) ∧ k ≤ I.card := by
  induction k with
  | zero => exact fun S _ => ⟨∅, Finset.empty_subset _, by simp, le_rfl⟩
  | succ k ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.1 (by nlinarith)
    obtain ⟨v, hv, hvdeg⟩ := hlow S hSne
    set S' := (S.erase v).filter (fun w => ¬ C.Adj v w)
    have hcard : S.card ≤ S'.card + #{w ∈ S | C.Adj v w} + 1 := by
      calc S.card ≤ (insert v (S' ∪ {w ∈ S | C.Adj v w})).card :=
            Finset.card_le_card fun w hw => by
              by_cases h1 : w = v
              · simp [h1]
              · by_cases h2 : C.Adj v w
                · simp [hw, h2]
                · simp [S', hw, h1, h2]
        _ ≤ (S' ∪ {w ∈ S | C.Adj v w}).card + 1 := Finset.card_insert_le _ _
        _ ≤ _ := by have := Finset.card_union_le S' {w ∈ S | C.Adj v w}; omega
    obtain ⟨I, hIS, hI, hkI⟩ := ih S' (by rw [Nat.mul_succ] at hS; omega)
    have hvI : v ∉ I := fun h => by simpa [S'] using hIS h
    refine ⟨insert v I, Finset.insert_subset hv (hIS.trans
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))), ?_, ?_⟩
    · rw [Finset.coe_insert, isClique_insert]
      refine ⟨hI, fun b hb hvb => ?_⟩
      have := hIS hb
      simp only [S', Finset.mem_filter] at this
      exact (compl_adj C v b).2 ⟨hvb, this.2⟩
    · rw [Finset.card_insert_of_notMem hvI]; omega

end Forests

/-! Van der Waerden's theorem (from Erdős 138, dogfood/Erdos138MonoAP.lean): finite
monochromatic arithmetic progressions via Mathlib's Hales–Jewett theorem. -/

section VanDerWaerden

/-- Coordinate sum along a combinatorial line `l : Combinatorics.Line (Fin k) ι` evaluates to an
arithmetic progression `a + (x : ℕ) * d` with positive step `d` (the number of wildcard
coordinates). Use when reducing Hales–Jewett lines to arithmetic progressions on `ℕ`. -/
theorem line_sum_eq_add_mul {ι : Type*} [Fintype ι] {k : ℕ}
    (l : Combinatorics.Line (Fin k) ι) :
    ∃ a d : ℕ, 0 < d ∧ ∀ x : Fin k, ∑ i : ι, (l x i : ℕ) = a + (x : ℕ) * d := by
  let S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let a : ℕ := ∑ i : ι, match l.idxFun i with | none => 0 | some c => (c : ℕ)
  refine ⟨a, S.card, ?_, fun x => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  · have hcoord : ∀ i : ι, (l x i : ℕ) =
        (match l.idxFun i with | none => 0 | some c => (c : ℕ)) +
          if l.idxFun i = none then (x : ℕ) else 0 := by
      intro i
      rw [Combinatorics.Line.coe_apply]
      cases h : l.idxFun i with
      | none => simp
      | some c => simp
    simp_rw [hcoord, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]

/-- Finite Van der Waerden theorem on `[1, N]`: for every finite colour type `κ` and `k ≥ 1`, there
exists `N` such that every `κ`-colouring of `ℕ` contains a monochromatic `k`-term arithmetic
progression `a, a + d, ..., a + (k - 1) * d` with `1 ≤ a`, `0 < d`, and `a + (k - 1) * d ≤ N`.
Use to extract a finite monochromatic arithmetic progression from any finite colouring of `ℕ`. -/
theorem exists_mono_ap_nat {κ : Type*} [Finite κ] (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ c : ℕ → κ,
      ∃ a d : ℕ, ∃ col : κ,
        1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ N ∧ ∀ j < k, c (a + j * d) = col := by
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) κ
  let _ : Fintype ι := hι
  refine ⟨1 + Fintype.card ι * (k - 1), fun c => ?_⟩
  let C : (ι → Fin k) → κ := fun f => c (1 + ∑ i : ι, (f i : ℕ))
  obtain ⟨l, col, hmono⟩ := hHJ C
  obtain ⟨a₀, d, hd, hsum⟩ := line_sum_eq_add_mul l
  refine ⟨1 + a₀, d, col, by omega, hd, ?_, fun j hj => ?_⟩
  · have hsum_top := hsum ⟨k - 1, by omega⟩
    have hle : ∑ i : ι, (l ⟨k - 1, by omega⟩ i : ℕ) ≤ Fintype.card ι * (k - 1) := by
      calc ∑ i : ι, (l ⟨k - 1, by omega⟩ i : ℕ)
          ≤ ∑ _i : ι, (k - 1) := Finset.sum_le_sum fun i _ =>
            Nat.le_sub_one_of_lt (l ⟨k - 1, by omega⟩ i).isLt
        _ = Fintype.card ι * (k - 1) := by simp [Finset.sum_const, smul_eq_mul]
    simp only at hsum_top
    omega
  · have hcx := hmono ⟨j, hj⟩
    have hsumj := hsum ⟨j, hj⟩
    simp only [C] at hcx
    rw [hsumj, ← Nat.add_assoc] at hcx
    exact hcx

end VanDerWaerden

end AquiferMemo
