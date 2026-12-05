/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/61.lean (Apache-2.0).
Proof plan following Chudnovsky–Scott–Seymour–Spirkl, arXiv:2102.04994, §§2–4.
Public prior proof: https://laxarchive.org/lax-54/.

Write κ(S) for the product of the independence and clique numbers on S.
Choose a least counterexample to κ(S) ≥ |S|^τ. Its proper subsets obey the bound.
Apply the fixed-density Rödl reduction, then pass to the complement if needed:
C₅ is self-complementary and κ is invariant under complementation.
Use the bipartite comb lemma and criticality (3.1) to find a stable set of teeth
with a common neighbor v and disjoint private blocks avoiding N(v).
An edge between two blocks closes an induced cycle through their teeth and v.
Sum the independence numbers over the anticomplete blocks, and bound each
block's κ below by criticality. Choose τ small enough for the sum to contradict
the original counterexample (4.4). The square root of the product gives the exponent τ/2.

次: §3.1 の最小反例に comb_of_width を Γ = 2|X| で適用し、歯が 2 本以上の comb を得る。
Rödl の集合 X では δ' := |X|/|G| ≥ δ とし、指数の選択は下限 δ で一様に行う。
-/
import FormalConjectures.ErdosProblems.«61»
import AquiferMemo.InducedFree
import AquiferMemo.InducedDensity
import AquiferMemo.InducedPath5

/-! The five-cycle case of the Erdős–Hajnal conjecture. -/

open SimpleGraph Filter Real Finset
open AquiferMemo AquiferMemo.Path5
open scoped Classical

namespace Erdos61C5Dogfood

/-- Doubling the labels identifies the five-cycle with its complement. -/
lemma cycleGraph_five_comap_compl :
    ∃ f : Fin 5 ↪ Fin 5, cycleGraph 5 = (cycleGraph 5)ᶜ.comap f := by
  let f : Fin 5 ↪ Fin 5 := ⟨fun i => 2 * i, by decide⟩
  refine ⟨f, ?_⟩
  have h : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
      2 * i ≠ 2 * j ∧ ¬ (cycleGraph 5).Adj (2 * i) (2 * j) := by decide
  ext i j
  simpa [f] using h i j

/-- Taking the complement preserves induced five-cycle freeness. -/
lemma c5_free_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ ∃ g : Fin 5 ↪ V, cycleGraph 5 = G.comap g) :
    ¬ ∃ g : Fin 5 ↪ V, cycleGraph 5 = Gᶜ.comap g := by
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := cycleGraph_five_comap_compl
  refine hG ⟨f.trans g, ?_⟩
  calc
    cycleGraph 5 = (cycleGraph 5)ᶜ.comap f := hf
    _ = (Gᶜ.comap g)ᶜ.comap f := by rw [hg]
    _ = G.comap (f.trans g) := by
      (rw [comap_compl_embedding G g, compl_compl]; rfl)

/-- Complementation preserves the product of the independence and clique numbers. -/
lemma indepNum_mul_cliqueNum_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Gᶜ.indepNum : ℝ) * (Gᶜ.cliqueNum : ℝ) =
      (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
  rw [indepNum_compl, cliqueNum_compl, mul_comm]

/-- Fixed-density Rödl reduction for five-cycle-free graphs, in maximum degree form.
The induced set has linear size, and the ambient graph can be complemented. -/
lemma c5_low_degree {ε : ℝ} (hε : 0 < ε) (hε₂ : ε < 1 / 2) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g) →
      ∃ X : Finset (Fin n), δ * n ≤ X.card ∧ (MaxSparse G ε X ∨ MaxSparse Gᶜ ε X) := by
  obtain ⟨δ, hδ, h⟩ := rodl (cycleGraph 5) ε hε hε₂
  refine ⟨δ, hδ, ?_⟩
  intro n G hG
  have hF : FreeOn (cycleGraph 5) G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  obtain ⟨X, -, hX, hGX⟩ := h G univ hF
  exact ⟨X, by simpa using hX, hGX⟩

/-- A comb of length at least two and width at least `δ * n / t²` contributes
more than `n^(1/q)` once `δ * 2^(q-2) > 1`. -/
lemma comb_rpow_gt {δ n t : ℝ} (hδ : 0 < δ) (hn : 0 < n) (ht : 2 ≤ t)
    {q : ℕ} (hq : 2 ≤ q) (hscale : 1 < δ * 2 ^ (q - 2)) :
    n ^ (1 / (q : ℝ)) < t * (δ * n / t ^ 2) ^ (1 / (q : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have htq : (1 : ℝ) < δ * t ^ (q - 2) :=
    hscale.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) hδ.le)
  have hbase : n < t ^ q * (δ * n / t ^ 2) := by
    rw [show q = 2 + (q - 2) by omega, pow_add]
    have heq : t ^ 2 * t ^ (q - 2) * (δ * n / t ^ 2) = n * (δ * t ^ (q - 2)) := by
      field_simp
    rw [heq]
    simpa using mul_lt_mul_of_pos_left htq hn
  have hpow := Real.rpow_lt_rpow hn.le hbase (show 0 < 1 / (q : ℝ) by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul ht0.le, mul_one_div_cancel hq0, Real.rpow_one] at hpow
  exact hpow

/-- A large reciprocal exponent makes the centre contribution at most one fourth. -/
lemma critical_density_rpow_le {δ n : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    {q : ℕ} (hq : 2 ≤ q) (hscale : 2 < δ * 2 ^ (q - 2))
    (hlarge : 2 ≤ n ^ (1 / (q : ℝ))) :
    n ^ (1 / (q : ℝ)) ≤ δ * n / 4 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  let u := n ^ (1 / (q : ℝ))
  have hu : 2 ≤ u := hlarge
  have hu0 : 0 ≤ u := by linarith
  have hun : u ^ q = n := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, one_div_mul_cancel hq0, Real.rpow_one]
  have hscale' : (4 : ℝ) ≤ δ * u ^ (q - 1) := by
    have heq : (2 : ℝ) ^ (q - 1) = 2 ^ (q - 2) * 2 := by
      conv_lhs => rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]
    calc
      4 ≤ δ * 2 ^ (q - 1) := by rw [heq]; linarith
      _ ≤ δ * u ^ (q - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu _) hδ.le
  change u ≤ δ * n / 4
  have hmul := mul_le_mul_of_nonneg_right hscale' hu0
  have heq : u ^ (q - 1) * u = n := by
    rw [← pow_succ, show q - 1 + 1 = q by omega, hun]
  rw [mul_assoc, heq] at hmul
  linarith

/-- With the same scale choice, the density raised to the reciprocal exponent exceeds one half. -/
lemma critical_density_rpow_ge {δ : ℝ}
    {q : ℕ} (hq : 2 ≤ q) (hscale : 2 < δ * 2 ^ (q - 2)) :
    (1 / 2 : ℝ) ≤ δ ^ (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have heq : δ * 2 ^ q = δ * 2 ^ (q - 2) * 4 := by
    conv_lhs => rw [show q = (q - 2) + 2 by omega, pow_add]
    ring
  have hbase : (1 / 2 : ℝ) ^ q ≤ δ := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    linarith [heq]
  have hpow := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ 1 / (q : ℝ) by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0,
    Real.rpow_one] at hpow
  exact hpow

/-- At relative degree at most `(1/100)^4`, the two removed neighbourhoods
can be charged to the first neighbourhood raised to a small exponent. -/
lemma small_neighbourhood_charge {x a τ : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (ha' : a ≤ (1 / 100 : ℝ) ^ (4 : ℕ) * x) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 4) :
    a + 20 * √(2 * x * a) ≤ x / 3 * (a / x) ^ τ := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp [Real.zero_rpow hτ.ne']
  let y := a / x
  have hy : 0 < y := div_pos ha hx
  have hya : y * x = a := div_mul_cancel₀ a hx.ne'
  have hyε : y ≤ (1 / 100 : ℝ) ^ (4 : ℕ) := (div_le_iff₀ hx).mpr ha'
  have hy1 : y ≤ 1 := hyε.trans (by norm_num)
  have hroot : √y ≤ y ^ τ / 100 := by
    have hyquarter : y ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
      have h := Real.rpow_le_rpow hy.le hyε (show 0 ≤ (1 / 4 : ℝ) by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 100 : ℝ))] at h
      norm_num at h
      exact h
    have hexp : y ^ (1 / 2 - τ) ≤ y ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = τ + (1 / 2 - τ) by ring, Real.rpow_add hy]
    simpa [div_eq_mul_inv, one_div] using
      mul_le_mul_of_nonneg_left (hexp.trans hyquarter) (Real.rpow_nonneg hy.le _)
  have hysq : y ≤ √y := by
    have h := Real.sq_sqrt hy.le
    have hs : 0 ≤ √y := Real.sqrt_nonneg _
    nlinarith
  have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hs : √(2 * x * a) = x * (√2 * √y) := by
    rw [← hya, show 2 * x * (y * x) = (x * x) * (2 * y) by ring,
      Real.sqrt_mul (mul_nonneg hx.le hx.le), Real.sqrt_mul_self hx.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : y + 20 * (√2 * √y) ≤ y ^ τ / 3 := by
    have h2 := mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg y)
    have hp := Real.rpow_nonneg hy.le τ
    linarith
  change a + 20 * √(2 * x * a) ≤ x / 3 * y ^ τ
  rw [hs, ← hya]
  have hmul := mul_le_mul_of_nonneg_left hsum hx.le
  linarith

/-- An integer reciprocal exponent can be chosen uniformly from the density lower bound. -/
lemma exists_critical_exponent {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 4 ≤ q ∧ 2 < δ * 2 ^ (q - 2) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m + 4, by omega, ?_⟩
  have h := (div_lt_iff₀ hδ).mp hm
  rw [show m + 4 - 2 = m + 2 by omega, pow_add]
  nlinarith

/-- The removal charge can be expressed in terms of the selected independent set. -/
lemma neighbourhood_charge_of_product {x a d τ c w : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (ha' : a ≤ (1 / 100 : ℝ) ^ (4 : ℕ) * x) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 4)
    (hd : d ≤ 20 * √(2 * x * a)) (hc : a ^ τ ≤ c * w) :
    a + d ≤ (x / (3 * x ^ τ) * w) * c := by
  calc
    a + d ≤ x / 3 * (a / x) ^ τ :=
      (add_le_add le_rfl hd).trans (small_neighbourhood_charge hx ha ha' hτ hτ')
    _ = x / (3 * x ^ τ) * a ^ τ := by
      rw [Real.div_rpow ha hx.le]
      ring
    _ ≤ x / (3 * x ^ τ) * (c * w) := by gcongr
    _ = _ := by ring

/-- The criticality and density bounds make the two independent-set charges too
small to account for the whole sparse set. -/
lemma critical_cover_charge_lt {δ n x α ω : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hn : 0 < n) (hx : δ * n ≤ x) (hα : 0 ≤ α) (hω : 1 ≤ ω)
    (hq : 2 ≤ q) (hscale : 2 < δ * 2 ^ (q - 2))
    (hprod : α * ω < n ^ (1 / (q : ℝ))) (hlarge : 2 ≤ n ^ (1 / (q : ℝ))) :
    α + (x / (3 * x ^ (1 / (q : ℝ))) * ω) * α < x := by
  have hx0 : 0 < x := (mul_pos hδ hn).trans_le hx
  have hτ : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hcenter : α ≤ x / 4 := by
    have h₁ : α ≤ α * ω := by nlinarith
    have h₂ := critical_density_rpow_le hδ hn hq hscale hlarge
    linarith [h₁, h₂]
  have hpow : n ^ (1 / (q : ℝ)) ≤ 2 * x ^ (1 / (q : ℝ)) := by
    have h₁ := critical_density_rpow_ge hq hscale
    have h₂ := Real.rpow_le_rpow (mul_nonneg hδ.le hn.le) hx hτ
    rw [Real.mul_rpow hδ.le hn.le] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hn.le (1 / (q : ℝ)))
    linarith
  have hcoeff : 0 < 3 * x ^ (1 / (q : ℝ)) := by positivity
  have hs : (x / (3 * x ^ (1 / (q : ℝ))) * ω) * α < 2 * x / 3 := by
    have h := mul_lt_mul_of_pos_left (hprod.trans_le hpow) hx0
    rw [show (x / (3 * x ^ (1 / (q : ℝ))) * ω) * α =
      x * (α * ω) / (3 * x ^ (1 / (q : ℝ))) by ring, div_lt_iff₀ hcoeff]
    convert h using 1; ring
  linarith

/-- An induced graph cannot have a larger clique number than its ambient graph. -/
lemma cliqueNum_comap_embedding_le {V W : Type*} [Finite W] (G : SimpleGraph W)
    (f : V ↪ W) : (G.comap f).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s, hs⟩ := (G.comap f).exists_isNClique_cliqueNum
  have hmap : G.IsClique (s.map f : Finset W) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact hs.1 hi hj (fun h => hab (congrArg f h))
  simpa [Finset.card_map, hs.2] using hmap.card_le_cliqueNum

/-- An induced graph cannot have a larger independence number than its ambient graph. -/
lemma indepNum_comap_embedding_le {V W : Type*} [Finite W] (G : SimpleGraph W)
    (f : V ↪ W) : (G.comap f).indepNum ≤ G.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl]
  have heq : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp only [compl_adj, comap_adj, f.injective.ne_iff]
  rw [heq]
  exact cliqueNum_comap_embedding_le Gᶜ f

/-- Minimality for finite vertex sets transfers from the increasingly sized graphs on `Fin`
to every proper induced subgraph of the selected counterexample. -/
lemma lower_bound_on_proper_induce {τ : ℝ} {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g)
    (hmin : ∀ m < n, ∀ H : SimpleGraph (Fin m),
      (¬ ∃ g : Fin 5 ↪ Fin m, cycleGraph 5 = H.comap g) →
      (m : ℝ) ^ τ ≤ (H.indepNum : ℝ) * (H.cliqueNum : ℝ))
    (S : Finset (Fin n)) (hS : S ≠ univ) :
    (S.card : ℝ) ^ τ ≤
      ((G.induce (S : Set (Fin n))).indepNum : ℝ) *
      ((G.induce (S : Set (Fin n))).cliqueNum : ℝ) := by
  let e : Fin S.card ↪ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding
  let H := (G.induce (S : Set (Fin n))).comap e
  have hH : ¬ ∃ g : Fin 5 ↪ Fin S.card, cycleGraph 5 = H.comap g := by
    rintro ⟨f, hf⟩
    exact hG ⟨(f.trans e).trans (Function.Embedding.subtype _), hf⟩
  have hcard : S.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hS⟩)
  refine (hmin S.card hcard H hH).trans ?_
  gcongr
  · exact indepNum_comap_embedding_le _ _
  · exact cliqueNum_comap_embedding_le _ _

/-- Any counterexample to the product bound has a vertex count whose power is larger than two. -/
lemma two_lt_rpow_of_product_lt {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (G : SimpleGraph (Fin n))
    (hbad : (G.indepNum : ℝ) * (G.cliqueNum : ℝ) < (n : ℝ) ^ τ) :
    (2 : ℝ) < (n : ℝ) ^ τ := by
  have hn : 0 < n := by
    by_contra! hn
    have : n = 0 := by omega
    subst n
    norm_num [Real.zero_rpow hτ.ne'] at hbad
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero (cliqueNum_ne_zero_of_finite G)
  have hi : 1 ≤ G.indepNum := by
    rw [← cliqueNum_compl]
    exact Nat.pos_of_ne_zero (cliqueNum_ne_zero_of_finite Gᶜ)
  have hprod1 : (1 : ℝ) ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
    exact_mod_cast (show 1 ≤ G.indepNum * G.cliqueNum by simpa using Nat.mul_le_mul hi hc)
  have hn₂ : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    subst n
    norm_num at hbad
    exact (not_lt_of_ge hprod1) hbad
  let a : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨1, hn₂⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    contradiction
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := card_pair hab
  have htwo : 2 ≤ G.indepNum * G.cliqueNum := by
    by_cases hadj : G.Adj a b
    · have hcSet : G.IsClique ({a, b} : Set (Fin n)) := isClique_pair.mpr (fun _ => hadj)
      have hcl : G.IsClique ({a, b} : Finset (Fin n)) := by simpa using hcSet
      have hcl₂ := hcl.card_le_cliqueNum
      rw [hcard] at hcl₂
      simpa using Nat.mul_le_mul hi hcl₂
    · have hcSet : Gᶜ.IsClique ({a, b} : Set (Fin n)) :=
        isClique_pair.mpr (fun _ => ⟨hab, hadj⟩)
      have hcl : Gᶜ.IsClique ({a, b} : Finset (Fin n)) := by simpa using hcSet
      have hcl₂ := hcl.card_le_cliqueNum
      rw [hcard, cliqueNum_compl] at hcl₂
      simpa using Nat.mul_le_mul hcl₂ hc
  exact (show (2 : ℝ) ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) by exact_mod_cast htwo).trans_lt hbad

/-- The product lower bound on an induced set supplies an independent subset
whose size times the ambient clique number is at least the same lower bound. -/
lemma exists_indep_subset_of_induce_product {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Finset V) {r : ℝ}
    (hprod : r ≤ ((G.induce (S : Set V)).indepNum : ℝ) *
      ((G.induce (S : Set V)).cliqueNum : ℝ)) :
    ∃ C : Finset V, C ⊆ S ∧ G.IsIndepSet C ∧ r ≤ (C.card : ℝ) * (G.cliqueNum : ℝ) := by
  let e : S ↪ V := Function.Embedding.subtype _
  obtain ⟨T, hT⟩ := (G.induce (S : Set V)).exists_isNIndepSet_indepNum
  refine ⟨T.map e, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp ha
    exact v.property
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    exact hT.1 hi hj (fun h => hab (congrArg e h))
  · rw [Finset.card_map, hT.2]
    refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact_mod_cast G.cliqueNum_induce_le (S : Set V)

/-- Five consecutive edges with no chords give an induced five-cycle, with
injectivity forced by the distinct rows of the cycle's adjacency matrix. -/
lemma exists_induced_cycleGraph_five {V : Type*} {G : SimpleGraph V} {v a b c d : V}
    (hva : G.Adj v a) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hdv : G.Adj d v)
    (hvb : ¬ G.Adj v b) (hvc : ¬ G.Adj v c) (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    ∃ g : Fin 5 ↪ V, cycleGraph 5 = G.comap g := by
  let f : Fin 5 → V := fun i => Fin.cases v
    (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))) i
  have h : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔ G.Adj (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact iff_of_true (by decide) (by assumption)
      | exact iff_of_true (by decide) (SimpleGraph.Adj.symm (by assumption))
      | exact iff_of_false (by decide) (by assumption)
      | exact iff_of_false (by decide) (fun h' => (by assumption : ¬ G.Adj _ _) h'.symm)
      | exact iff_of_false (by decide) (G.loopless.irrefl _)
  have hinj : Function.Injective f := by
    have distinguish : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5,
        (cycleGraph 5).Adj i k ∧ ¬ (cycleGraph 5).Adj j k := by decide
    intro i j heq
    by_contra hne
    obtain ⟨k, hik, hjk⟩ := distinguish i j hne
    exact hjk ((h j k).mpr (heq ▸ (h i k).mp hik))
  refine ⟨⟨f, hinj⟩, ?_⟩
  ext i j
  exact h i j

/-- Independent sets in pairwise anticomplete disjoint blocks add to an independent set. -/
lemma sum_card_le_indepNum_of_anticomplete {ι V : Type*} [Fintype ι] [Finite V]
    (G : SimpleGraph V) (C : ι → Finset V) (hC : ∀ i, G.IsIndepSet (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hantic : ∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, ¬ G.Adj a b) :
    (∑ i, (C i).card) ≤ G.indepNum := by
  have hind : G.IsIndepSet (univ.biUnion C : Finset V) := by
    intro a ha b hb hab
    obtain ⟨i, -, hai⟩ := mem_biUnion.mp ha
    obtain ⟨j, -, hbj⟩ := mem_biUnion.mp hb
    by_cases hij : i = j
    · subst j
      exact hC i hai hbj hab
    · exact hantic i j hij a hai b hbj
  rw [← card_biUnion]
  · exact hind.card_le_indepNum
  · exact fun _ _ _ _ hij => hdisj hij

/-- An edge across two comb blocks closes an induced five-cycle through their teeth
and the shared neighbour. -/
lemma c5_comb_blocks_anticomplete {V : Type} {G : SimpleGraph V}
    {A B : Finset V} {a : ℕ → V} {C : ℕ → Finset V} {k : ℕ} {w : ℝ}
    (hG : ¬ ∃ g : Fin 5 ↪ V, cycleGraph 5 = G.comap g) (hc : IsComb G A B a C k w)
    {v : V} (hv : ∀ i < k, G.Adj v (a i))
    (hstable : ∀ i < k, ∀ j < k, i ≠ j → ¬ G.Adj (a i) (a j))
    (havoid : ∀ i < k, ∀ c ∈ C i, ¬ G.Adj v c) :
    ∀ i < k, ∀ j < k, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y := by
  intro i hi j hj hij x hx y hy hxy
  exact hG (exists_induced_cycleGraph_five (hv i hi) (hc.adj i hi x hx) hxy
    (hc.adj j hj y hy).symm (hv j hj).symm (havoid i hi x hx) (havoid j hj y hy)
    (hc.nonadj i hi j hj hij y hy) (hstable i hi j hj hij)
    (fun h => hc.nonadj j hj i hi hij.symm x hx h.symm))

/-- For pairwise anticomplete disjoint blocks, a common lower bound on each
induced independence–clique product contributes once per block. -/
lemma mul_le_product_of_anticomplete {ι V : Type*} [Fintype ι] [Finite V]
    (G : SimpleGraph V) (S : ι → Finset V) {r : ℝ}
    (hprod : ∀ i, r ≤ ((G.induce (S i : Set V)).indepNum : ℝ) *
      ((G.induce (S i : Set V)).cliqueNum : ℝ))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hantic : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, ¬ G.Adj a b) :
    (Fintype.card ι : ℝ) * r ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
  choose C hsub hind hcard using fun i => exists_indep_subset_of_induce_product G (S i) (hprod i)
  have hsum := sum_card_le_indepNum_of_anticomplete G C hind
    (fun _ _ hij => (hdisj hij).mono (hsub _) (hsub _))
    (fun i j hij a ha b hb => hantic i j hij a (hsub i ha) b (hsub j hb))
  calc
    (Fintype.card ι : ℝ) * r = ∑ _i : ι, r := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : ι, (C i).card * (G.cliqueNum : ℝ) :=
      Finset.sum_le_sum fun i _ => hcard i
    _ ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (Nat.cast_nonneg _)

/-- A sparse induced set of linear size in a critical graph contains a comb
whose teeth are independent and have a common neighbour outside the blocks. -/
lemma exists_critical_comb {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    {δ : ℝ} (hδ : 0 < δ) (hX : δ * n ≤ X.card) {q : ℕ} (hq : 4 ≤ q)
    (hscale : 2 < δ * 2 ^ (q - 2))
    (hbad : (G.indepNum : ℝ) * (G.cliqueNum : ℝ) < (n : ℝ) ^ (1 / (q : ℝ)))
    (hmin : ∀ S : Finset (Fin n), S ≠ univ →
      (S.card : ℝ) ^ (1 / (q : ℝ)) ≤
        ((G.induce (S : Set (Fin n))).indepNum : ℝ) *
        ((G.induce (S : Set (Fin n))).cliqueNum : ℝ))
    (hsparse : MaxSparse G ((1 / 100 : ℝ) ^ (4 : ℕ)) X) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (v : Fin n) (a : ℕ → Fin n) (C : ℕ → Finset (Fin n)),
      IsComb G X X a C k (2 * (X.card : ℝ) / (k : ℝ) ^ 2) ∧
      (∀ i < k, G.Adj v (a i)) ∧
      (∀ i < k, ∀ j < k, i ≠ j → ¬ G.Adj (a i) (a j)) ∧
      (∀ i < k, ∀ c ∈ C i, ¬ G.Adj v c) ∧
      (∀ i < k, v ∉ C i) := by
  sorry

/-- The product form of the Erdős–Hajnal bound for induced-five-cycle-free graphs. -/
lemma c5_product :
    ∃ τ > (0 : ℝ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g) →
      (n : ℝ) ^ τ ≤ (G.indepNum : ℝ) * (G.cliqueNum : ℝ) := by
  let ε : ℝ := (1 / 100 : ℝ) ^ (4 : ℕ)
  obtain ⟨δ, hδ, hrodl⟩ := c5_low_degree (ε := ε) (by norm_num [ε]) (by norm_num [ε])
  obtain ⟨q, hq, hscale⟩ := exists_critical_exponent hδ
  let τ : ℝ := 1 / (q : ℝ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨τ, hτ, ?_⟩
  let Bad (n : ℕ) := ∃ G : SimpleGraph (Fin n),
    (¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = G.comap g) ∧
      (G.indepNum : ℝ) * (G.cliqueNum : ℝ) < (n : ℝ) ^ τ
  by_contra! hbad
  have hex : ∃ n, Bad n := by
    obtain ⟨m, H, hH, hlt⟩ := hbad
    exact ⟨m, H, (fun ⟨g, hg⟩ => hH g hg), hlt⟩
  let n := Nat.find hex
  obtain ⟨G, hG, hlt⟩ := Nat.find_spec hex
  have hmin (m : ℕ) (hm : m < n) (H : SimpleGraph (Fin m))
      (hH : ¬ ∃ g : Fin 5 ↪ Fin m, cycleGraph 5 = H.comap g) :
      (m : ℝ) ^ τ ≤ (H.indepNum : ℝ) * (H.cliqueNum : ℝ) :=
    le_of_not_gt (fun h => Nat.find_min hex hm ⟨H, hH, h⟩)
  obtain ⟨X, hX, hsparse⟩ := hrodl n G hG
  have contradiction_of_sparse (H : SimpleGraph (Fin n))
      (hH : ¬ ∃ g : Fin 5 ↪ Fin n, cycleGraph 5 = H.comap g)
      (hHlt : (H.indepNum : ℝ) * (H.cliqueNum : ℝ) < (n : ℝ) ^ τ)
      (hs : MaxSparse H ε X) : False := by
    obtain ⟨k, hk, v, a, C, hc, hv, hstable, havoid, hnotmem⟩ :=
      exists_critical_comb H X hδ hX hq hscale hHlt
        (lower_bound_on_proper_induce H hH hmin) hs
    have hn : (0 : ℝ) < n := by
      by_contra! hn
      have h0 : n = 0 := by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg n))
      have h := two_lt_rpow_of_product_lt hτ H hHlt
      norm_num [h0, Real.zero_rpow hτ.ne'] at h
    have hw : (δ * (n : ℝ) / (k : ℝ) ^ 2) ≤ 2 * (X.card : ℝ) / (k : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ X.card by positivity]) (sq_nonneg _)
    have hpow (i : Fin k) : (δ * (n : ℝ) / (k : ℝ) ^ 2) ^ τ ≤
        (((H.induce (C i : Set (Fin n))).indepNum : ℝ) *
        ((H.induce (C i : Set (Fin n))).cliqueNum : ℝ)) := by
      refine (Real.rpow_le_rpow (by positivity) (hw.trans (hc.card i i.isLt)) hτ.le).trans ?_
      exact lower_bound_on_proper_induce H hH hmin (C i)
        (fun h => hnotmem i i.isLt (h ▸ mem_univ v))
    have hantic := c5_comb_blocks_anticomplete hH hc hv hstable havoid
    have hsum := mul_le_product_of_anticomplete H (fun i : Fin k => C i) hpow
      (fun i j hij => hc.disj i i.isLt j j.isLt (fun he => hij (Fin.ext he)))
      (fun i j hij => hantic i i.isLt j j.isLt (fun he => hij (Fin.ext he)))
    rw [Fintype.card_fin] at hsum
    exact (not_lt_of_ge hsum) (hHlt.trans (comb_rpow_gt hδ hn
      (by exact_mod_cast hk) (by omega) (by linarith)))
  rcases hsparse with hsparse | hsparse
  · exact contradiction_of_sparse G hG hlt hsparse
  · exact contradiction_of_sparse Gᶜ (c5_free_compl hG)
      (by simpa only [indepNum_mul_cliqueNum_compl] using hlt) hsparse

/-- The Erdős–Hajnal conjecture for the five-cycle. -/
theorem c5 : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (cycleGraph 5)
    (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨τ, hτ, hprod⟩ := c5_product
  refine ⟨τ / 2, by positivity, Filter.Eventually.of_forall ?_⟩
  intro n G hG
  have h := hprod n G hG
  have hs : ((n : ℝ) ^ (τ / 2)) ^ 2 = (n : ℝ) ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  by_contra! hfail
  obtain ⟨hi, hc⟩ := hfail
  have hgi : 0 ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
  have hgc : 0 ≤ (G.cliqueNum : ℝ) := Nat.cast_nonneg _
  have hq := mul_lt_mul_of_pos_left hc (hgi.trans_lt hi)
  have hh := (mul_le_mul_of_nonneg_right hi.le hgc).trans_lt hq
  rw [← pow_two, hs] at hh
  exact (not_lt_of_ge h) hh

end Erdos61C5Dogfood
