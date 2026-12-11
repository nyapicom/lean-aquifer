/-
Statement from formal-conjectures, FormalConjectures/ErdosProblems/82.lean (Apache-2.0):
`Erdos82.erdos_82.variants.F_upper_bound`, every `n`-vertex graph has a regular induced subgraph
on `F n` vertices, and `F n = O(√n log^{3/4} n)` (Alon–Krivelevich–Sudakov, arXiv:0710.2106,
Theorem 1.4, §3.1). The proof below is an elementary (weighted counting) redesign of §3.1.

Model: `ω : Fin n × Fin n → Bool × Bool`, weight `∏ p, mu n p (ω p)`. For `i < j` the pair is
fair (`fst = true`, weight 1/2, `snd` a fair bit) or not (`snd = true` with weight
`α = (i+j)/(4n)`, else `1/2 - α`); edge `{i,j}` iff `snd`. Edge probability `1/4 + α`.
1. Product weights: `wsum`, `prob`, linearity, `wsum_split` (condition on the coordinates off `s`).
2. Binomials: `C(N, N/2)² (N+1) ≤ 4^N`, `∑_N C(m,N)/(2^m (N+1)) ≤ 2/(m+1)`.
3. Star anti-concentration: `P(#{i ∈ F | snd} = s) ≤ √(2/(#F+1))` for biased coins on `F`.
4. Degrees: `P(∀ v ∈ U, deg_U v = τ v) ≤ ∏_{m ∈ [1, #U)} √(2/(m+1))` (induction, remove `min U`);
   `P(U regular) ≤ (#U+1) √((2e/#U)^#U)`.
5. Hoeffding-lite: `P(cnt B - cnt A ≤ c) ≤ exp(-(M - c)²/(4N))` for `c ≤ M ≤ mean`.
6. Case 2 combinatorics: halves `U1`, `U2` of sorted `U`; regular ⇒ `e(U2) - e(U1) ≤ h/2`;
   mean `≥ (h-1) L t / (4n)` with `t` the spread `u_{k-L} - u_{L-1}` (0-indexed).
7. Case 1 counting: `#{U | #U = k, spread ≤ T} ≤ n^(2L) C(T, k-2L)`.
8. Union bound over `U` of size `k`.
9. Arithmetic: `K n = ⌈100 √n log^{3/4} n⌉`, `L = ⌊k / log n⌋`, `T = ⌊e^{-5} k^{3/2}⌋`.
10. A good graph exists; `F n ≤ K n`; `IsBigO`.

Next: Work 2 (§2 binomials). Paper summary with the full redesign and constants: scratchpad of
session f25df770, `erdos82/paper-summary.md` (path shortened: the full one would open a nested comment).
-/
import FormalConjectures.ErdosProblems.«82»

open Finset Real Filter Asymptotics

namespace Erdos82Upper

open scoped Classical

/-! ## 1. Product weights -/

section Weights

variable {ι : Type*} [Fintype ι] {Ω : Type*} [Fintype Ω]

/-- Expectation of `f` under the product weights `μ`. -/
noncomputable def wsum (μ : ι → Ω → ℝ) (f : (ι → Ω) → ℝ) : ℝ :=
  ∑ ω, (∏ i, μ i (ω i)) * f ω

/-- Weight of an event. -/
noncomputable def prob (μ : ι → Ω → ℝ) (P : (ι → Ω) → Prop) : ℝ :=
  wsum μ (fun ω => if P ω then 1 else 0)

/-- Each `μ i` is a probability vector. -/
structure IsProb (μ : ι → Ω → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ μ i x
  sum_one : ∀ i, ∑ x, μ i x = 1

/-- Each product weight is nonnegative. -/
theorem weight_nonneg {μ : ι → Ω → ℝ} (hμ : IsProb μ) (ω : ι → Ω) : 0 ≤ ∏ i, μ i (ω i) :=
  prod_nonneg fun i _ => hμ.nonneg i (ω i)

/-- The product weights sum to one (`Fintype.prod_sum`). -/
theorem sum_weight_eq_one {μ : ι → Ω → ℝ} (hμ : IsProb μ) : ∑ ω : ι → Ω, ∏ i, μ i (ω i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hμ.sum_one]

theorem wsum_const {μ : ι → Ω → ℝ} (hμ : IsProb μ) (c : ℝ) : wsum μ (fun _ => c) = c := by
  rw [wsum, ← sum_mul, sum_weight_eq_one hμ, one_mul]

theorem wsum_mono {μ : ι → Ω → ℝ} (hμ : IsProb μ) {f g : (ι → Ω) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    wsum μ f ≤ wsum μ g := by
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (weight_nonneg hμ ω)

theorem wsum_add (μ : ι → Ω → ℝ) (f g : (ι → Ω) → ℝ) :
    wsum μ (fun ω => f ω + g ω) = wsum μ f + wsum μ g := by
  simp only [wsum, mul_add, sum_add_distrib]

theorem wsum_sum {κ : Type*} (μ : ι → Ω → ℝ) (s : Finset κ) (f : κ → (ι → Ω) → ℝ) :
    wsum μ (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, wsum μ (f j) := by
  simp only [wsum, mul_sum]
  exact sum_comm

theorem wsum_mul_const (μ : ι → Ω → ℝ) (f : (ι → Ω) → ℝ) (c : ℝ) :
    wsum μ (fun ω => f ω * c) = wsum μ f * c := by
  simp only [wsum, sum_mul, mul_assoc]

/-- Conditioning on the coordinates outside `s`: resample the coordinates in `s`. -/
theorem wsum_split {μ : ι → Ω → ℝ} (hμ : IsProb μ) (s : Finset ι) (f : (ι → Ω) → ℝ) :
    wsum μ f = wsum μ (fun ω => wsum μ (fun ω' => f (fun i => if i ∈ s then ω' i else ω i))) := by
  set W : (ι → Ω) → ℝ := fun ω => ∏ i, μ i (ω i) with hW
  let m : (ι → Ω) → (ι → Ω) → (ι → Ω) := fun a b i => if i ∈ s then b i else a i
  have hinv : Function.Involutive (fun p : (ι → Ω) × (ι → Ω) => (m p.1 p.2, m p.2 p.1)) := by
    intro p
    ext i <;> simp only [m] <;> split_ifs <;> rfl
  have hWm : ∀ a b, W (m a b) * W (m b a) = W a * W b := by
    intro a b
    simp only [W, m, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have key := Equiv.sum_comp (hinv.toPerm _) (fun p => W p.1 * W p.2 * f p.1)
  simp only [Function.Involutive.coe_toPerm, hWm, Fintype.sum_prod_type] at key
  have hone : ∑ y, W y = 1 := sum_weight_eq_one hμ
  unfold wsum
  calc ∑ ω, W ω * f ω = ∑ x, ∑ y, W x * W y * f x := by
        refine sum_congr rfl fun x _ => ?_
        calc W x * f x = W x * f x * ∑ y, W y := by rw [hone, mul_one]
          _ = _ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, W x * W y * f (m x y) := key.symm
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring

/-- Independence: `f` reads only `s`, `g` only `sᶜ`. -/
theorem wsum_mul_indep {μ : ι → Ω → ℝ} (hμ : IsProb μ) (s : Finset ι) (f g : (ι → Ω) → ℝ)
    (hf : ∀ ω ω', (∀ i ∈ s, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω', (∀ i ∉ s, ω i = ω' i) → g ω = g ω') :
    wsum μ (fun ω => f ω * g ω) = wsum μ f * wsum μ g := by
  rw [wsum_split hμ s]
  have h : ∀ ω, wsum μ (fun ω' => f (fun i => if i ∈ s then ω' i else ω i) *
      g (fun i => if i ∈ s then ω' i else ω i)) = g ω * wsum μ f := by
    intro ω
    have : ∀ ω', f (fun i => if i ∈ s then ω' i else ω i) * g (fun i => if i ∈ s then ω' i else ω i)
        = f ω' * g ω := by
      intro ω'
      rw [hf _ ω' (fun i hi => by simp [hi]), hg _ ω (fun i hi => by simp [hi])]
    simp only [this]
    rw [wsum_mul_const, mul_comm]
  simp only [h]
  rw [wsum_mul_const, mul_comm]

theorem prob_le_one {μ : ι → Ω → ℝ} (hμ : IsProb μ) (P : (ι → Ω) → Prop) : prob μ P ≤ 1 := by
  calc prob μ P ≤ wsum μ (fun _ => 1) := wsum_mono hμ fun ω => by split_ifs <;> norm_num
    _ = 1 := wsum_const hμ 1

theorem prob_mono {μ : ι → Ω → ℝ} (hμ : IsProb μ) {P Q : (ι → Ω) → Prop}
    (h : ∀ ω, P ω → Q ω) : prob μ P ≤ prob μ Q := by
  refine wsum_mono hμ fun ω => ?_
  by_cases hP : P ω
  · simp [hP, h ω hP]
  · simp only [hP, ite_false]; split_ifs <;> norm_num

theorem prob_exists_le {κ : Type*} {μ : ι → Ω → ℝ} (hμ : IsProb μ) (s : Finset κ)
    (P : κ → (ι → Ω) → Prop) : prob μ (fun ω => ∃ j ∈ s, P j ω) ≤ ∑ j ∈ s, prob μ (P j) := by
  unfold prob
  rw [← wsum_sum]
  refine wsum_mono hμ fun ω => ?_
  split_ifs with hω
  · obtain ⟨j, hj, hP⟩ := hω
    calc (1 : ℝ) = if P j ω then 1 else 0 := by simp [hP]
      _ ≤ _ := single_le_sum (f := fun j => if P j ω then (1 : ℝ) else 0)
          (fun k _ => by split_ifs <;> norm_num) hj
  · exact sum_nonneg fun k _ => by split_ifs <;> norm_num

/-- If an event has weight `< 1`, its complement has a witness. -/
theorem exists_not_of_prob_lt_one {μ : ι → Ω → ℝ} (hμ : IsProb μ) (P : (ι → Ω) → Prop)
    (h : prob μ P < 1) : ∃ ω, ¬ P ω := by
  by_contra hne
  have hne : ∀ ω, P ω := fun ω => not_not.mp fun hω => hne ⟨ω, hω⟩
  have : prob μ P = 1 := by
    unfold prob
    simp only [hne, ite_true]
    exact wsum_const hμ 1
  linarith

end Weights

/-! ## The model -/

/-- A pair coin: fair with weight 1/2, else `snd = true` with weight `a`. -/
noncomputable def coin (a : ℝ) : Bool × Bool → ℝ
  | (true, _) => 1 / 4
  | (false, true) => a
  | (false, false) => 1 / 2 - a

noncomputable def alpha (n : ℕ) (p : Fin n × Fin n) : ℝ := ((p.1 : ℝ) + p.2) / (4 * n)

noncomputable def mu (n : ℕ) (p : Fin n × Fin n) : Bool × Bool → ℝ :=
  if p.1 < p.2 then coin (alpha n p) else coin 0

theorem isProb_coin {ι : Type*} (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1 / 2) :
    IsProb (fun i => coin (a i)) := by
  refine ⟨fun i x => ?_, fun i => ?_⟩
  · rcases x with ⟨_ | _, _ | _⟩ <;> simp [coin] <;> linarith [h0 i, h1 i]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, coin]
    ring

theorem isProb_mu (n : ℕ) : IsProb (mu n) := by
  have hmu : mu n = fun p => coin (if p.1 < p.2 then alpha n p else 0) := by
    funext p
    unfold mu
    split_ifs <;> rfl
  rw [hmu]
  refine isProb_coin _ (fun p => ?_) (fun p => ?_)
  · split_ifs
    · unfold alpha; positivity
    · exact le_rfl
  · split_ifs
    · unfold alpha
      have h1 : ((p.1 : ℕ) : ℝ) < n := by exact_mod_cast p.1.isLt
      have h2 : ((p.2 : ℕ) : ℝ) < n := by exact_mod_cast p.2.isLt
      have hn : (0 : ℝ) < n := by linarith [(p.1 : ℕ).cast_nonneg (α := ℝ)]
      rw [div_le_iff₀ (by positivity)]
      linarith
    · norm_num

/-- The ordered pair of two vertices. -/
def sym {n : ℕ} (u v : Fin n) : Fin n × Fin n := (min u v, max u v)

def graphOf {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (ω (sym u v)).2 = true
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa [sym, min_comm, max_comm] using h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Degree of `v` inside `U`. -/
noncomputable def degU {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (U : Finset (Fin n))
    (v : Fin n) : ℕ :=
  #{w ∈ U | (graphOf ω).Adj v w}

def RegularIn {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (U : Finset (Fin n)) : Prop :=
  ∃ d, ∀ v ∈ U, degU ω U v = d

/-- Ordered pairs inside `W`. -/
def pairsIn {n : ℕ} (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (W ×ˢ W).filter (fun p => p.1 < p.2)

/-- Number of pairs of `A` whose bit is set. -/
noncomputable def cnt {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (A : Finset (Fin n × Fin n)) :
    ℕ :=
  #{p ∈ A | (ω p).2 = true}

/-! ## 2. Binomials -/

theorem choose_half_sq_mul_le (N : ℕ) : (N.choose (N / 2)) ^ 2 * (N + 1) ≤ 4 ^ N := by
  sorry

theorem sum_choose_div_succ_le (m : ℕ) :
    ∑ N ∈ range (m + 1), (m.choose N : ℝ) / (2 ^ m * (N + 1)) ≤ 2 / (m + 1) := by
  sorry

/-! ## 3. Star anti-concentration -/

theorem star_anticoncentration {ι : Type*} [Fintype ι] (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1 / 2) (F : Finset ι) (s : ℕ) :
    prob (fun i => coin (a i)) (fun ω => #{i ∈ F | (ω i).2 = true} = s) ≤
      √(2 / (#F + 1)) := by
  sorry

/-! ## 4. Degrees -/

theorem prob_degrees_le {n : ℕ} (U : Finset (Fin n)) (τ : Fin n → ℕ) :
    prob (mu n) (fun ω => ∀ v ∈ U, degU ω U v = τ v) ≤
      ∏ m ∈ Ico 1 #U, √(2 / (m + 1)) := by
  sorry

theorem prod_sqrt_le (k : ℕ) (hk : 1 ≤ k) :
    ∏ m ∈ Ico 1 k, √(2 / ((m : ℝ) + 1)) ≤ √((2 * exp 1 / k) ^ k) := by
  sorry

theorem prob_regular_le {n : ℕ} (U : Finset (Fin n)) (hU : 1 ≤ #U) :
    prob (mu n) (fun ω => RegularIn ω U) ≤ (#U + 1) * √((2 * exp 1 / #U) ^ #U) := by
  sorry

/-! ## 5. Hoeffding-lite -/

/-- Lower tail of `cnt B - cnt A` for disjoint sets of biased pairs. -/
theorem prob_diff_le {n : ℕ} (A B : Finset (Fin n × Fin n)) (hAB : Disjoint A B)
    (hA : ∀ p ∈ A, p.1 < p.2) (hB : ∀ p ∈ B, p.1 < p.2) (c M : ℝ) (hc : 0 ≤ c) (hcM : c ≤ M)
    (hM : M ≤ ∑ p ∈ B, (1 / 4 + alpha n p) - ∑ p ∈ A, (1 / 4 + alpha n p))
    (hN : 0 < #A + #B) :
    prob (mu n) (fun ω => (cnt ω B : ℝ) - cnt ω A ≤ c) ≤
      exp (-(M - c) ^ 2 / (4 * (#A + #B))) := by
  sorry

/-! ## 6. Case 2 combinatorics -/

/-- The `i`-th smallest element of `U` (0-indexed), as a number. -/
noncomputable def nthv {n : ℕ} (U : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : i < #U then ((U.orderEmbOfFin rfl ⟨i, h⟩ : Fin n) : ℕ) else 0

/-- `u_{k-L} - u_{L-1}` for `U = {u_0 < … < u_{k-1}}`. -/
noncomputable def spread {n : ℕ} (U : Finset (Fin n)) (L : ℕ) : ℕ :=
  nthv U (#U - L) - nthv U (L - 1)

/-- Smallest `#U / 2` elements. -/
noncomputable def lowHalf {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter (fun v => nthv U (#U / 2) > v)

/-- Largest `#U / 2` elements. -/
noncomputable def highHalf {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter (fun v => nthv U (#U - #U / 2) ≤ v)

theorem diff_le_of_regular {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (U : Finset (Fin n))
    (hU : RegularIn ω U) :
    (cnt ω (pairsIn (highHalf U)) : ℝ) - cnt ω (pairsIn (lowHalf U)) ≤ (#U / 2 : ℕ) / 2 := by
  sorry

theorem mean_diff_ge {n : ℕ} (U : Finset (Fin n)) (L : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ #U) :
    ((#U / 2 : ℕ) - 1 : ℝ) * L * spread U L / (4 * n) ≤
      ∑ p ∈ pairsIn (highHalf U), (1 / 4 + alpha n p) -
        ∑ p ∈ pairsIn (lowHalf U), (1 / 4 + alpha n p) := by
  sorry

theorem disjoint_pairsIn_halves {n : ℕ} (U : Finset (Fin n)) :
    Disjoint (pairsIn (lowHalf U)) (pairsIn (highHalf U)) := by
  sorry

theorem card_pairsIn_halves {n : ℕ} (U : Finset (Fin n)) (hU : 4 ≤ #U) :
    0 < #(pairsIn (lowHalf U)) + #(pairsIn (highHalf U)) ∧
      4 * ((#(pairsIn (lowHalf U)) + #(pairsIn (highHalf U)) : ℕ) : ℝ) ≤ (#U : ℝ) ^ 2 := by
  sorry

/-! ## 7. Case 1 counting -/

theorem card_small_spread_le (n k L T : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ k) :
    #{U ∈ powersetCard k (univ : Finset (Fin n)) | spread U L ≤ T} ≤
      n ^ (2 * L) * T.choose (k - 2 * L) := by
  sorry

/-! ## 8. Union bound -/

theorem prob_exists_regular_le (n k L T : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ k)
    (hM : ((k / 2 : ℕ) : ℝ) / 2 ≤ ((k / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n)) :
    prob (mu n) (fun ω => ∃ U : Finset (Fin n), #U = k ∧ RegularIn ω U) ≤
      n ^ (2 * L) * T.choose (k - 2 * L) * ((k + 1) * √((2 * exp 1 / k) ^ k)) +
        n ^ k * exp (-(((k / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n) - ((k / 2 : ℕ) : ℝ) / 2) ^ 2
          / k ^ 2) := by
  sorry

/-! ## 9. Arithmetic -/

noncomputable def K (n : ℕ) : ℕ := ⌈100 * √n * log n ^ (3 / 4 : ℝ)⌉₊

noncomputable def Lp (n k : ℕ) : ℕ := ⌊(k : ℝ) / log n⌋₊

noncomputable def Tp (k : ℕ) : ℕ := ⌊exp (-5) * (k : ℝ) ^ (3 / 2 : ℝ)⌋₊

theorem arith : ∀ᶠ n : ℕ in atTop, ∀ k, K n ≤ k → k ≤ n →
    1 ≤ Lp n k ∧ 4 * Lp n k ≤ k ∧
    ((k / 2 : ℕ) : ℝ) / 2 ≤ ((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) ∧
    n ^ (2 * Lp n k) * (Tp k).choose (k - 2 * Lp n k) * ((k + 1) * √((2 * exp 1 / k) ^ k)) +
        n ^ k * exp (-(((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) -
          ((k / 2 : ℕ) : ℝ) / 2) ^ 2 / k ^ 2) ≤ 1 / (n + 1) := by
  sorry

theorem K_le : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ 200 * √n * log n ^ (3 / 4 : ℝ) := by
  sorry

/-! ## 10. Assembly -/

theorem exists_good_graph : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ∀ U : Finset (Fin n), (∃ d, ∀ v ∈ U, #{w ∈ U | G.Adj v w} = d) → #U < K n := by
  sorry

theorem F_le : ∀ᶠ n : ℕ in atTop, Erdos82.F n ≤ K n := by
  sorry

theorem F_upper_bound :
    (fun n => (Erdos82.F n : ℝ)) =O[atTop] (fun n => √n * (log n) ^ (3 / 4 : ℝ)) := by
  sorry

theorem matches_upstream :
    type_of% @F_upper_bound = type_of% @Erdos82.erdos_82.variants.F_upper_bound := by
  rfl

end Erdos82Upper
