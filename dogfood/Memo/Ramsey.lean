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

end AquiferMemo
