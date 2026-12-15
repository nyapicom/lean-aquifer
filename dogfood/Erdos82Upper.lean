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
9. Arithmetic: `K n = ⌈200 √n log^{3/4} n⌉`, `L = ⌊k / log n⌋`, `T = ⌊e^{-5} k^{3/2}⌋`;
   for `n ≥ 10000`, `k ∈ [K n, n]` both terms of §8 are `≤ 1/(2(n+1))` (`arith_at`).
10. A good graph exists; `F n ≤ K n`; `IsBigO`.

Next: Finish (verify done: `F_upper_bound` is L1; memo sync, log numbers).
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

/-- `c_n² (2n+1) ≤ 16^n` for the central binomial coefficient `c_n = C(2n, n)`. -/
theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hq : (2 * n + 1) * (2 * n + 3) ≤ 4 * (n + 1) ^ 2 := by ring_nf; omega
    have key : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1)) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have e : (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1)) =
          (2 * (2 * n + 1) * n.centralBinom) ^ 2 * (2 * n + 3) := by
        rw [← h]; ring
      rw [e]
      calc (2 * (2 * n + 1) * n.centralBinom) ^ 2 * (2 * n + 3)
          = 4 * n.centralBinom ^ 2 * (2 * n + 1) * ((2 * n + 1) * (2 * n + 3)) := by ring
        _ ≤ 4 * n.centralBinom ^ 2 * (2 * n + 1) * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hq
        _ = 16 * (n + 1) ^ 2 * (n.centralBinom ^ 2 * (2 * n + 1)) := by ring
        _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem choose_half_sq_mul_le (N : ℕ) : (N.choose (N / 2)) ^ 2 * (N + 1) ≤ 4 ^ N := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h2 : 2 * n / 2 = n := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    simpa using centralBinom_sq_mul_le n
  · have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h2]
    have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have hb := centralBinom_sq_mul_le (n + 1)
    rw [hc] at hb
    have : 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1 + 1)) ≤ 4 * 4 ^ (2 * n + 1) := by
      calc 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1 + 1))
          ≤ (2 * (2 * n + 1).choose n) ^ 2 * (2 * (n + 1) + 1) := by ring_nf; omega
        _ ≤ 16 ^ (n + 1) := hb
        _ = 4 * 4 ^ (2 * n + 1) := by rw [pow_succ, pow_succ 4, pow_mul]; ring
    omega

theorem sum_choose_div_succ_le (m : ℕ) :
    ∑ N ∈ range (m + 1), (m.choose N : ℝ) / (2 ^ m * (N + 1)) ≤ 2 / (m + 1) := by
  have hS : (∑ N ∈ range (m + 1), ((m + 1).choose (N + 1) : ℝ)) ≤ 2 ^ (m + 1) := by
    have h := Nat.sum_range_choose (m + 1)
    rw [sum_range_succ'] at h
    simp only [Nat.choose_zero_right] at h
    have : ∑ N ∈ range (m + 1), (m + 1).choose (N + 1) ≤ 2 ^ (m + 1) := by omega
    exact_mod_cast this
  have hterm : ∀ N ∈ range (m + 1), (m.choose N : ℝ) / (2 ^ m * (N + 1)) =
      ((m + 1).choose (N + 1) : ℝ) / (2 ^ m * (m + 1)) := by
    intro N _
    have h' : ((m : ℝ) + 1) * m.choose N = (m + 1).choose (N + 1) * (N + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m N
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc (m.choose N : ℝ) * (2 ^ m * (m + 1)) = 2 ^ m * (((m : ℝ) + 1) * m.choose N) := by ring
      _ = _ := by rw [h']; ring
  rw [sum_congr rfl hterm, ← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ N ∈ range (m + 1), ((m + 1).choose (N + 1) : ℝ)) * (m + 1) ≤ 2 ^ (m + 1) * (m + 1) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 2 * (2 ^ m * (m + 1)) := by ring

/-- Pascal's rule under a sum: `∑ C(N+1,k) h k = ∑ C(N,k) (h k + h (k+1))`. -/
theorem sum_range_choose_succ_mul (h : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 2), ((N + 1).choose k : ℝ) * h k =
      ∑ k ∈ range (N + 1), (N.choose k : ℝ) * (h k + h (k + 1)) := by
  rw [sum_range_succ']
  have h3 := sum_range_succ' (fun k => (N.choose k : ℝ) * h k) (N + 1)
  have h4 := sum_range_succ (fun k => (N.choose k : ℝ) * h k) (N + 1)
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, mul_add,
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul] at h3 h4 ⊢
  linarith

/-- Binomial average: `E[h(Bin(N, 1/2) + c)]`. -/
noncomputable def bsum (h : ℕ → ℝ) (N c : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), (N.choose k : ℝ) * h (k + c) / 2 ^ N

/-- One more fair coin: `bsum h (N+1) c` is the average of the two shifts. -/
theorem bsum_succ (h : ℕ → ℝ) (N c : ℕ) :
    bsum h (N + 1) c = (bsum h N c + bsum h N (c + 1)) / 2 := by
  have e : ∀ k, k + 1 + c = k + (c + 1) := by intro k; omega
  simp only [bsum, ← sum_div, sum_range_choose_succ_mul (fun k => h (k + c)) N, e, mul_add,
    sum_add_distrib, pow_succ]
  ring

/-- A point mass of `Bin(N, 1/2)` shifted by `c` is at most `1/√(N+1)`. -/
theorem bsum_indicator_le (N c s : ℕ) :
    bsum (fun t => if t = s then 1 else 0) N c ≤ √(1 / (N + 1)) := by
  have hmid : (N.choose (N / 2) : ℝ) / 2 ^ N ≤ √(1 / (N + 1)) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have h' : ((N.choose (N / 2) : ℝ)) ^ 2 * (N + 1) ≤ 4 ^ N := by
      exact_mod_cast choose_half_sq_mul_le N
    have h4 : ((2 : ℝ) ^ N) ^ 2 = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), h4]
    linarith
  refine le_trans ?_ hmid
  unfold bsum
  beta_reduce
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hcs : c ≤ s
  · have e : ∀ k ∈ range (N + 1), (N.choose k : ℝ) * (if k + c = s then 1 else 0) =
        if k = s - c then (N.choose k : ℝ) else 0 := by
      intro k _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [sum_congr rfl e, sum_ite_eq']
    split_ifs
    · exact_mod_cast Nat.choose_le_middle _ _
    · positivity
  · rw [sum_eq_zero fun k _ => by split_ifs <;> first | (exfalso; omega) | ring]
    positivity

/-! ## 3. Star anti-concentration -/

section Star

variable {ι : Type*} [Fintype ι] {Ω : Type*} [Fintype Ω]

theorem wsum_const_mul (μ : ι → Ω → ℝ) (f : (ι → Ω) → ℝ) (c : ℝ) :
    wsum μ (fun ω => c * f ω) = c * wsum μ f := by
  simp only [wsum, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

/-- The expectation of a product of coordinate functions factorizes. -/
theorem wsum_prod (μ : ι → Ω → ℝ) (g : ι → Ω → ℝ) :
    wsum μ (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ x, μ i x * g i x := by
  rw [Fintype.prod_sum]
  unfold wsum
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

/-- Expectation of a function of one coordinate. -/
theorem wsum_coord {μ : ι → Ω → ℝ} (hμ : IsProb μ) (j : ι) (φ : Ω → ℝ) :
    wsum μ (fun ω => φ (ω j)) = ∑ x, μ j x * φ x := by
  let g : ι → Ω → ℝ := fun i => if i = j then φ else fun _ => 1
  have h1 : (fun ω : ι → Ω => φ (ω j)) = fun ω => ∏ i, g i (ω i) := by
    funext ω
    rw [Fintype.prod_eq_single j (fun i hi => by simp [g, hi])]
    simp [g]
  rw [h1, wsum_prod, Fintype.prod_eq_single j (fun i hi => by simp [g, hi, hμ.sum_one])]
  simp [g]

/-- Adding a coordinate `j ∉ F` to a function that reads only the coordinates in `F`. -/
theorem wsum_insert {μ : ι → Ω → ℝ} (hμ : IsProb μ) {F : Finset ι} {j : ι} (hj : j ∉ F)
    (G : (ι → Ω) → Ω → ℝ) (hG : ∀ ω ω' x, (∀ i ∈ F, ω i = ω' i) → G ω x = G ω' x) :
    wsum μ (fun ω => G ω (ω j)) = wsum μ (fun ω => ∑ x, μ j x * G ω x) := by
  have h1 : (fun ω : ι → Ω => G ω (ω j)) =
      fun ω => ∑ x, (if ω j = x then (1 : ℝ) else 0) * G ω x := by
    funext ω
    simp
  rw [h1, wsum_sum, wsum_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [wsum_mul_indep hμ {j} _ _ ?_ ?_, wsum_const_mul]
  · congr 1
    have := wsum_coord hμ j (fun y => if y = x then (1 : ℝ) else 0)
    rw [this]
    simp
  · intro ω ω' h
    simp [h j (mem_singleton_self j)]
  · intro ω ω' h
    refine hG ω ω' x fun i hi => h i ?_
    intro hij
    rw [mem_singleton] at hij
    subst hij
    exact hj hi

/-- Jensen for the square: `(E f)² ≤ E f²`. -/
theorem sq_wsum_le {μ : ι → Ω → ℝ} (hμ : IsProb μ) (f : (ι → Ω) → ℝ) :
    wsum μ f ^ 2 ≤ wsum μ (fun ω => f ω ^ 2) := by
  have h0 : 0 ≤ wsum μ (fun ω => (f ω - wsum μ f) ^ 2) := by
    calc (0 : ℝ) = wsum μ (fun _ => 0) := (wsum_const hμ 0).symm
      _ ≤ _ := wsum_mono hμ fun ω => sq_nonneg _
  have h1 : wsum μ (fun ω => (f ω - wsum μ f) ^ 2) =
      wsum μ (fun ω => f ω ^ 2) + (wsum μ f * (-2 * wsum μ f) + wsum μ f ^ 2) := by
    have : (fun ω => (f ω - wsum μ f) ^ 2) =
        fun ω => f ω ^ 2 + (f ω * (-2 * wsum μ f) + wsum μ f ^ 2) := by
      funext ω; ring
    rw [this, wsum_add, wsum_add, wsum_mul_const, wsum_const hμ]
  nlinarith

end Star

/-- `#{x ∈ insert a s | p x}` when `a ∉ s`. -/
theorem card_filter_insert_of_not_mem' {α : Type*} {s : Finset α} {a : α} (ha : a ∉ s)
    (p : α → Prop) [DecidablePred p] :
    #{x ∈ insert a s | p x} = #{x ∈ s | p x} + if p a then 1 else 0 := by
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
  · rw [add_zero]

section Coins

variable {ι : Type*} [Fintype ι]

/-- Number of fair coins (`fst = true`) in `F`. -/
noncomputable def nF (F : Finset ι) (ω : ι → Bool × Bool) : ℕ := #{i ∈ F | (ω i).1 = true}

/-- Number of biased coins in `F` showing `true`. -/
noncomputable def cF (F : Finset ι) (ω : ι → Bool × Bool) : ℕ :=
  #{i ∈ F | (ω i).1 = false ∧ (ω i).2 = true}

omit [Fintype ι] in
/-- Counting on `F` only reads the coordinates in `F`. -/
theorem card_filter_congr_fun {F : Finset ι} {ω ω' : ι → Bool × Bool} (h : ∀ i ∈ F, ω i = ω' i)
    (P : Bool × Bool → Prop) [DecidablePred P] : #{i ∈ F | P (ω i)} = #{i ∈ F | P (ω' i)} := by
  congr 1
  exact filter_congr fun i hi => by rw [h i hi]

omit [Fintype ι] in
theorem nF_congr {F : Finset ι} {ω ω' : ι → Bool × Bool} (h : ∀ i ∈ F, ω i = ω' i) :
    nF F ω = nF F ω' :=
  card_filter_congr_fun h (fun y => y.1 = true)

omit [Fintype ι] in
theorem cF_congr {F : Finset ι} {ω ω' : ι → Bool × Bool} (h : ∀ i ∈ F, ω i = ω' i) :
    cF F ω = cF F ω' :=
  card_filter_congr_fun h (fun y => y.1 = false ∧ y.2 = true)

omit [Fintype ι] in
theorem cnt_congr {F : Finset ι} {ω ω' : ι → Bool × Bool} (h : ∀ i ∈ F, ω i = ω' i) :
    #{i ∈ F | (ω i).2 = true} = #{i ∈ F | (ω' i).2 = true} :=
  card_filter_congr_fun h (fun y => y.2 = true)

/-- The number of fair coins in `F` is `Bin(#F, 1/2)`. -/
theorem fair_dist (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1 / 2) (F : Finset ι) :
    ∀ h : ℕ → ℝ, wsum (fun i => coin (a i)) (fun ω => h (nF F ω)) =
      ∑ k ∈ range (#F + 1), ((#F).choose k : ℝ) * h k / 2 ^ #F := by
  have hμ := isProb_coin a h0 h1
  induction F using Finset.induction_on with
  | empty => intro h; simp [nF, wsum_const hμ]
  | insert j F hj ih =>
    intro h
    have e : (fun ω => h (nF (insert j F) ω)) =
        fun ω => (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
          h (nF F ω + if x.1 = true then 1 else 0)) ω (ω j) := by
      funext ω
      simp only [nF, card_filter_insert_of_not_mem' hj]
    rw [e, wsum_insert hμ hj (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
      h (nF F ω + if x.1 = true then 1 else 0)) (fun ω ω' x hω => by simp only [nF_congr hω])]
    have hc : ∀ t, ∑ x : Bool × Bool, coin (a j) x * h (t + if x.1 = true then 1 else 0) =
        (h t + h (t + 1)) / 2 := by
      intro t
      simp [Fintype.sum_prod_type, coin]
      ring
    simp only [hc]
    rw [show (fun ω => (h (nF F ω) + h (nF F ω + 1)) / 2) =
      fun ω => (fun t => (h t + h (t + 1)) / 2) (nF F ω) from rfl, ih (fun t => (h t + h (t + 1)) / 2),
      card_insert_of_notMem hj]
    rw [show ∑ k ∈ range (#F + 1 + 1), ((#F + 1).choose k : ℝ) * h k / 2 ^ (#F + 1) =
        (∑ k ∈ range (#F + 2), ((#F + 1).choose k : ℝ) * h k) / 2 ^ (#F + 1) by rw [sum_div],
      sum_range_choose_succ_mul, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    field_simp

/-- Adding one coin to `bsum`: the identity behind the induction step of `count_dist`. -/
theorem bsum_coin_step (a : ℝ) (h : ℕ → ℝ) (N c : ℕ) :
    bsum (fun t => ∑ x : Bool × Bool, coin a x * h (t + if x.2 = true then 1 else 0)) N c =
      ∑ x : Bool × Bool, coin a x * bsum h (N + if x.1 = true then 1 else 0)
        (c + if x.1 = false ∧ x.2 = true then 1 else 0) := by
  have hc : ∀ t, ∑ x : Bool × Bool, coin a x * h (t + if x.2 = true then 1 else 0) =
      (1 / 4 + a) * h (t + 1) + (3 / 4 - a) * h t := by
    intro t
    simp [Fintype.sum_prod_type, coin]
    ring
  have hlin : bsum (fun t => (1 / 4 + a) * h (t + 1) + (3 / 4 - a) * h t) N c =
      (1 / 4 + a) * bsum h N (c + 1) + (3 / 4 - a) * bsum h N c := by
    simp only [bsum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show k + c + 1 = k + (c + 1) by omega]
    ring
  simp only [hc, hlin]
  simp [Fintype.sum_prod_type, coin, bsum_succ]
  ring

/-- Conditioning on which coins are fair: the count of `true` bits on `F` is a binomial
`Bin(nF, 1/2)` shifted by `cF`. -/
theorem count_dist (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1 / 2) (F : Finset ι) :
    ∀ h : ℕ → ℝ, wsum (fun i => coin (a i)) (fun ω => h #{i ∈ F | (ω i).2 = true}) =
      wsum (fun i => coin (a i)) (fun ω => bsum h (nF F ω) (cF F ω)) := by
  have hμ := isProb_coin a h0 h1
  induction F using Finset.induction_on with
  | empty => intro h; simp [nF, cF, bsum]
  | insert j F hj ih =>
    intro h
    have e : (fun ω => h #{i ∈ insert j F | (ω i).2 = true}) =
        fun ω => (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
          h (#{i ∈ F | (ω i).2 = true} + if x.2 = true then 1 else 0)) ω (ω j) := by
      funext ω
      simp only [card_filter_insert_of_not_mem' hj]
    rw [e, wsum_insert hμ hj (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
      h (#{i ∈ F | (ω i).2 = true} + if x.2 = true then 1 else 0))
      (fun ω ω' x hω => by simp only [cnt_congr hω])]
    have ih' := ih (fun t => ∑ x : Bool × Bool, coin (a j) x * h (t + if x.2 = true then 1 else 0))
    rw [ih']
    simp only [bsum_coin_step]
    have e2 : (fun ω => bsum h (nF (insert j F) ω) (cF (insert j F) ω)) =
        fun ω => (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
          bsum h (nF F ω + if x.1 = true then 1 else 0)
            (cF F ω + if x.1 = false ∧ x.2 = true then 1 else 0)) ω (ω j) := by
      funext ω
      simp only [nF, cF, card_filter_insert_of_not_mem' hj]
    rw [e2, wsum_insert hμ hj (fun (ω : ι → Bool × Bool) (x : Bool × Bool) =>
      bsum h (nF F ω + if x.1 = true then 1 else 0)
        (cF F ω + if x.1 = false ∧ x.2 = true then 1 else 0))
      (fun ω ω' x hω => by simp only [nF_congr hω, cF_congr hω])]

end Coins

theorem star_anticoncentration {ι : Type*} [Fintype ι] (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1 / 2) (F : Finset ι) (s : ℕ) :
    prob (fun i => coin (a i)) (fun ω => #{i ∈ F | (ω i).2 = true} = s) ≤
      √(2 / (#F + 1)) := by
  have hμ := isProb_coin a h0 h1
  have e : prob (fun i => coin (a i)) (fun ω => #{i ∈ F | (ω i).2 = true} = s) =
      wsum (fun i => coin (a i))
        (fun ω => (fun t : ℕ => if t = s then (1 : ℝ) else 0) #{i ∈ F | (ω i).2 = true}) := by
    unfold prob
    congr 1
    funext ω
    by_cases hω : #{i ∈ F | (ω i).2 = true} = s <;> simp [hω]
  rw [e, count_dist a h0 h1 F (fun t => if t = s then 1 else 0)]
  calc wsum (fun i => coin (a i)) (fun ω => bsum (fun t => if t = s then 1 else 0) (nF F ω) (cF F ω))
      ≤ wsum (fun i => coin (a i)) (fun ω => √(1 / ((nF F ω : ℝ) + 1))) :=
        wsum_mono hμ fun ω => bsum_indicator_le _ _ _
    _ ≤ √(wsum (fun i => coin (a i)) (fun ω => √(1 / ((nF F ω : ℝ) + 1)) ^ 2)) :=
        le_trans (le_abs_self _) (Real.abs_le_sqrt (sq_wsum_le hμ _))
    _ = √(wsum (fun i => coin (a i)) (fun ω => (fun k : ℕ => 1 / ((k : ℝ) + 1)) (nF F ω))) := by
        congr 1
        congr 1
        funext ω
        rw [Real.sq_sqrt (by positivity)]
    _ = √(∑ k ∈ range (#F + 1), ((#F).choose k : ℝ) * (1 / ((k : ℝ) + 1)) / 2 ^ #F) := by
        rw [fair_dist a h0 h1 F (fun k : ℕ => 1 / ((k : ℝ) + 1))]
    _ ≤ √(2 / (#F + 1)) := by
        refine Real.sqrt_le_sqrt ?_
        calc ∑ k ∈ range (#F + 1), ((#F).choose k : ℝ) * (1 / ((k : ℝ) + 1)) / 2 ^ #F
            = ∑ k ∈ range (#F + 1), ((#F).choose k : ℝ) / (2 ^ #F * (k + 1)) :=
              sum_congr rfl fun k _ => by field_simp
          _ ≤ _ := sum_choose_div_succ_le _

/-! ## 4. Degrees -/

/-- `mu n` as a family of coins with biases in `[0, 1/2]`. -/
theorem mu_eq_coin (n : ℕ) :
    mu n = fun p => coin (if p.1 < p.2 then alpha n p else 0) := by
  funext p
  unfold mu
  split_ifs <;> rfl

theorem bias_nonneg (n : ℕ) (p : Fin n × Fin n) :
    0 ≤ (if p.1 < p.2 then alpha n p else 0) := by
  split_ifs
  · unfold alpha; positivity
  · exact le_rfl

theorem bias_le_half (n : ℕ) (p : Fin n × Fin n) :
    (if p.1 < p.2 then alpha n p else 0) ≤ 1 / 2 := by
  split_ifs
  · unfold alpha
    have h1 : ((p.1 : ℕ) : ℝ) < n := by exact_mod_cast p.1.isLt
    have h2 : ((p.2 : ℕ) : ℝ) < n := by exact_mod_cast p.2.isLt
    have hn : (0 : ℝ) < n := by linarith [(p.1 : ℕ).cast_nonneg (α := ℝ)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  · norm_num

/-- `card_filter_insert_of_not_mem'` with the decidability instance taken by unification (the
filters in this section carry classical instances that instance synthesis does not reproduce). -/
theorem card_filter_insert_any {α : Type*} {_ : DecidableEq α} {s : Finset α} {a : α} (ha : a ∉ s)
    {p : α → Prop} {_ : DecidablePred p} :
    #{x ∈ insert a s | p x} = #{x ∈ s | p x} + if p a then 1 else 0 := by
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
  · rw [add_zero]

/-- The configuration with the pairs inside `s` from `ω'` and the others from `ω`. -/
noncomputable def mixIn {n : ℕ} (s : Finset (Fin n)) (ω ω' : Fin n × Fin n → Bool × Bool) :
    Fin n × Fin n → Bool × Bool :=
  fun i => if i ∈ pairsIn s then ω' i else ω i

/-- `wsum_split` on the pairs inside `s`, written with `mixIn`. -/
theorem wsum_split_pairs {n : ℕ} (s : Finset (Fin n)) (f : (Fin n × Fin n → Bool × Bool) → ℝ) :
    wsum (mu n) f = wsum (mu n) (fun ω => wsum (mu n) (fun ω' => f (mixIn s ω ω'))) := by
  rw [wsum_split (isProb_mu n) (pairsIn s)]
  unfold mixIn
  congr!

/-- Inside `s`, the mixed configuration (pairs of `s` from `ω'`, the rest from `ω`) has the
edges of `ω'`. -/
theorem adj_mix_in {n : ℕ} {s : Finset (Fin n)} {ω ω' : Fin n × Fin n → Bool × Bool}
    {u v : Fin n} (hu : u ∈ s) (hv : v ∈ s) :
    (graphOf (mixIn s ω ω')).Adj u v ↔ (graphOf ω').Adj u v := by
  by_cases huv : u = v
  · simp [graphOf, mixIn, huv]
  · have hm : sym u v ∈ pairsIn s := by
      rcases le_total u v with h | h
      · simp [pairsIn, sym, h, hu, hv, lt_of_le_of_ne h huv]
      · simp [pairsIn, sym, h, hu, hv, lt_of_le_of_ne h (Ne.symm huv)]
    simp [graphOf, mixIn, hm]

/-- A pair touching a vertex outside `s` keeps the edge of `ω`. -/
theorem adj_mix_out {n : ℕ} {s : Finset (Fin n)} {ω ω' : Fin n × Fin n → Bool × Bool}
    {u v : Fin n} (hu : u ∉ s) :
    (graphOf (mixIn s ω ω')).Adj u v ↔ (graphOf ω).Adj u v := by
  have hm : sym u v ∉ pairsIn s := by
    rcases le_total u v with h | h
    · simp [pairsIn, sym, h, hu]
    · simp [pairsIn, sym, h, hu]
  simp [graphOf, mixIn, hm]

/-- Degree of the added vertex `a ∉ s` in the mixed configuration: only the star of `ω`. -/
theorem degU_mix_new {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (has : a ∉ s)
    (ω ω' : Fin n × Fin n → Bool × Bool) :
    degU (mixIn s ω ω') (insert a s) a =
      #{w ∈ s | (graphOf ω).Adj a w} := by
  unfold degU
  rw [card_filter_insert_any has]
  simp only [SimpleGraph.irrefl, ite_false, add_zero]
  congr 1
  exact filter_congr fun w _ => adj_mix_out has

/-- Degree of an old vertex `v ∈ s` in the mixed configuration. -/
theorem degU_mix_old {n : ℕ} {s : Finset (Fin n)} {a v : Fin n} (has : a ∉ s) (hv : v ∈ s)
    (ω ω' : Fin n × Fin n → Bool × Bool) :
    degU (mixIn s ω ω') (insert a s) v =
      degU ω' s v + if (graphOf ω).Adj v a then 1 else 0 := by
  unfold degU
  rw [card_filter_insert_any has]
  congr 1
  · congr 1
    exact filter_congr fun w hw => adj_mix_in hv hw
  · rw [SimpleGraph.adj_comm, adj_mix_out has, SimpleGraph.adj_comm]

/-- Star anti-concentration for the degree of a vertex below all of `s`. -/
theorem prob_star_le {n : ℕ} (a : Fin n) (s : Finset (Fin n)) (ha : ∀ x ∈ s, a < x) (t : ℕ) :
    prob (mu n) (fun ω => #{w ∈ s | (graphOf ω).Adj a w} = t) ≤ √(2 / (#s + 1)) := by
  have inj : Function.Injective (fun w : Fin n => (a, w)) := fun x y h => (Prod.mk.inj h).2
  have hF : #(s.image (fun w => (a, w))) = #s := card_image_of_injective _ inj
  have e : ∀ ω : Fin n × Fin n → Bool × Bool, #{w ∈ s | (graphOf ω).Adj a w} =
      #{p ∈ s.image (fun w => (a, w)) | (ω p).2 = true} := by
    intro ω
    rw [filter_image, card_image_of_injective _ inj]
    congr 1
    refine filter_congr fun w hw => ?_
    simp [graphOf, sym, (ha w hw).ne, min_eq_left (ha w hw).le, max_eq_right (ha w hw).le]
  simp only [e]
  rw [mu_eq_coin, ← hF]
  exact star_anticoncentration _ (bias_nonneg n) (bias_le_half n) _ t

theorem prob_degrees_le {n : ℕ} (U : Finset (Fin n)) (τ : Fin n → ℕ) :
    prob (mu n) (fun ω => ∀ v ∈ U, degU ω U v = τ v) ≤
      ∏ m ∈ Ico 1 #U, √(2 / (m + 1)) := by
  have hμ := isProb_mu n
  induction U using Finset.induction_on_min generalizing τ with
  | empty => simpa using prob_le_one hμ _
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem has]
    rcases Nat.eq_zero_or_pos #s with hs | hs
    · simpa [hs] using prob_le_one hμ _
    rw [prod_Ico_succ_top hs]
    set C := ∏ m ∈ Ico 1 #s, √(2 / ((m : ℝ) + 1)) with hC
    have hC0 : 0 ≤ C := prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have key : prob (mu n) (fun ω => ∀ v ∈ insert a s, degU ω (insert a s) v = τ v) ≤
        prob (mu n) (fun ω => #{w ∈ s | (graphOf ω).Adj a w} = τ a) * C := by
      unfold prob
      rw [wsum_split_pairs s, ← wsum_mul_const]
      refine wsum_mono hμ fun ω => ?_
      by_cases hω : #{w ∈ s | (graphOf ω).Adj a w} = τ a
      · simp only [hω, ite_true, one_mul]
        refine le_trans (wsum_mono hμ fun ω' => ?_)
          (ih (fun v => τ v - if (graphOf ω).Adj v a then 1 else 0))
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          refine h2 fun v hv => ?_
          have := h1 v (mem_insert_of_mem hv)
          rw [degU_mix_old has hv] at this
          omega
        · norm_num
        · exact le_rfl
      · simp only [hω, ite_false, zero_mul]
        calc _ ≤ wsum (mu n) (fun _ => (0 : ℝ)) := wsum_mono hμ fun ω' => by
                split_ifs with h1
                · exact absurd (by simpa [degU_mix_new has] using h1 a (mem_insert_self a s)) hω
                · exact le_rfl
          _ = 0 := wsum_const hμ 0
    calc _ ≤ _ := key
      _ ≤ √(2 / (#s + 1)) * C := mul_le_mul_of_nonneg_right (prob_star_le a s ha _) hC0
      _ = _ := mul_comm _ _

theorem prod_sqrt_le (k : ℕ) (hk : 1 ≤ k) :
    ∏ m ∈ Ico 1 k, √(2 / ((m : ℝ) + 1)) ≤ √((2 * exp 1 / k) ^ k) := by
  have hprod : ∏ m ∈ Ico 1 k, (2 / ((m : ℝ) + 1)) = 2 ^ k / (2 * k.factorial) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [prod_Ico_succ_top hk, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  rw [← Real.sqrt_prod _ (fun m _ => by positivity), hprod]
  refine Real.sqrt_le_sqrt ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
  have h2 : exp (k : ℝ) = exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf, h2] at h1
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hpos : 0 < exp 1 ^ k * (k.factorial : ℝ) := by positivity
  calc (2 : ℝ) ^ k * k ^ k ≤ 2 ^ k * (exp 1 ^ k * k.factorial) :=
        mul_le_mul_of_nonneg_left h1 h2k.le
    _ ≤ 2 ^ k * (exp 1 ^ k * k.factorial) * 2 := by nlinarith
    _ = _ := by ring

theorem prob_regular_le {n : ℕ} (U : Finset (Fin n)) (hU : 1 ≤ #U) :
    prob (mu n) (fun ω => RegularIn ω U) ≤ (#U + 1) * √((2 * exp 1 / #U) ^ #U) := by
  have hμ := isProb_mu n
  obtain ⟨v0, hv0⟩ := card_pos.mp hU
  calc prob (mu n) (fun ω => RegularIn ω U)
      ≤ prob (mu n) (fun ω => ∃ d ∈ range (#U + 1), ∀ v ∈ U, degU ω U v = (fun _ => d) v) := by
        refine prob_mono hμ fun ω ⟨d, hd⟩ => ⟨d, ?_, hd⟩
        rw [mem_range, Nat.lt_succ_iff, ← hd v0 hv0]
        exact card_filter_le _ _
    _ ≤ ∑ d ∈ range (#U + 1), prob (mu n) (fun ω => ∀ v ∈ U, degU ω U v = (fun _ => d) v) :=
        prob_exists_le hμ _ (fun d ω => ∀ v ∈ U, degU ω U v = (fun _ => d) v)
    _ ≤ ∑ d ∈ range (#U + 1), ∏ m ∈ Ico 1 #U, √(2 / ((m : ℝ) + 1)) :=
        sum_le_sum fun d _ => prob_degrees_le U _
    _ = (#U + 1) * ∏ m ∈ Ico 1 #U, √(2 / ((m : ℝ) + 1)) := by simp
    _ ≤ (#U + 1) * √((2 * exp 1 / #U) ^ #U) := by
        gcongr
        exact prod_sqrt_le _ hU

/-! ## 5. Hoeffding-lite -/

/-- Expectation of a product over `S` of functions of single coordinates. -/
theorem wsum_prod_finset {ι : Type*} [Fintype ι] {Ω : Type*} [Fintype Ω] {μ : ι → Ω → ℝ}
    (hμ : IsProb μ) (S : Finset ι) (g : ι → Ω → ℝ) :
    wsum μ (fun ω => ∏ i ∈ S, g i (ω i)) = ∏ i ∈ S, ∑ x, μ i x * g i x := by
  have h := wsum_prod μ (fun i => if i ∈ S then g i else fun _ => 1)
  have e1 : (fun ω : ι → Ω => ∏ i, (if i ∈ S then g i else fun _ => 1) (ω i)) =
      fun ω => ∏ i ∈ S, g i (ω i) := by
    funext ω
    rw [← prod_subset (subset_univ S) (fun i _ hi => by simp [hi])]
    exact prod_congr rfl fun i hi => by simp [hi]
  rw [e1] at h
  rw [h, ← prod_subset (subset_univ S) (fun i _ hi => by simp [hi, hμ.sum_one])]
  exact prod_congr rfl fun i hi => by simp [hi]

/-- One centred `{0,1}` coin with mean `q`: `E e^{t(Y - q)} ≤ e^{t²}` for `|t| ≤ 1`. -/
theorem coin_mgf_le (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    q * exp (t * (1 - q)) + (1 - q) * exp (t * (0 - q)) ≤ exp (t ^ 2) := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → exp (t * y) ≤ 1 + t * y + t ^ 2 * y ^ 2 ∧
      exp (t * -y) ≤ 1 - t * y + t ^ 2 * y ^ 2 := by
    intro y hy0 hy1
    have hb : ∀ x : ℝ, |x| ≤ |t| * y → exp x ≤ 1 + x + x ^ 2 := by
      intro x hx
      have hx1 : |x| ≤ 1 := hx.trans (by nlinarith [abs_nonneg t])
      have := Real.abs_exp_sub_one_sub_id_le hx1
      linarith [le_abs_self (exp x - 1 - x)]
    refine ⟨?_, ?_⟩
    · have := hb (t * y) (by rw [abs_mul, abs_of_nonneg hy0])
      nlinarith
    · have := hb (t * -y) (by rw [abs_mul, abs_neg, abs_of_nonneg hy0])
      nlinarith
  obtain ⟨h1, -⟩ := key (1 - q) (by linarith) (by linarith)
  obtain ⟨-, h2⟩ := key q hq0 hq1
  rw [zero_sub]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hsum : q * exp (t * (1 - q)) + (1 - q) * exp (t * -q) ≤ 1 + t ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hq0
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - q)
    nlinarith [sq_nonneg t, mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 1 - q)]
  linarith [Real.add_one_le_exp (t ^ 2)]

/-- The bit of a biased pair under `mu n`, centred: `E e^{t(Y - q)} ≤ e^{t²}`. -/
theorem mu_mgf_le {n : ℕ} (p : Fin n × Fin n) (hp : p.1 < p.2) (t : ℝ) (ht : |t| ≤ 1) :
    ∑ x, mu n p x * exp (t * ((if x.2 = true then (1 : ℝ) else 0) - (1 / 4 + alpha n p))) ≤
      exp (t ^ 2) := by
  have h0 := bias_nonneg n p
  have h1 := bias_le_half n p
  simp only [hp, ite_true] at h0 h1
  have := coin_mgf_le (1 / 4 + alpha n p) t (by linarith) (by linarith) ht
  simp only [mu, hp, ite_true, Fintype.sum_prod_type, Fintype.sum_bool, coin]
  simp only [Bool.false_eq_true, ite_false]
  linarith

/-- Lower tail of `cnt B - cnt A` for disjoint sets of biased pairs. -/
theorem prob_diff_le {n : ℕ} (A B : Finset (Fin n × Fin n)) (hAB : Disjoint A B)
    (hA : ∀ p ∈ A, p.1 < p.2) (hB : ∀ p ∈ B, p.1 < p.2) (c M : ℝ) (hc : 0 ≤ c) (hcM : c ≤ M)
    (hM : M ≤ ∑ p ∈ B, (1 / 4 + alpha n p) - ∑ p ∈ A, (1 / 4 + alpha n p))
    (hN : 0 < #A + #B) :
    prob (mu n) (fun ω => (cnt ω B : ℝ) - cnt ω A ≤ c) ≤
      exp (-(M - c) ^ 2 / (4 * (#A + #B))) := by
  have hμ := isProb_mu n
  set N : ℝ := (#A : ℝ) + #B with hNdef
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast hN
  set q : Fin n × Fin n → ℝ := fun p => 1 / 4 + alpha n p with hq
  set Y : Bool × Bool → ℝ := fun y => if y.2 = true then 1 else 0 with hY
  set m0 := ∑ p ∈ B, q p - ∑ p ∈ A, q p with hm0
  have hqA : ∀ p ∈ A, 0 ≤ q p := fun p hp => by
    have := bias_nonneg n p; simp only [hA p hp, ite_true] at this; simp only [hq]; linarith
  have hqB : ∀ p ∈ B, q p ≤ 1 := fun p hp => by
    have := bias_le_half n p; simp only [hB p hp, ite_true] at this; simp only [hq]; linarith
  have hMN : M ≤ N := by
    have h1 : ∑ p ∈ B, q p ≤ #B := by
      simpa using sum_le_sum hqB
    have h2 : 0 ≤ ∑ p ∈ A, q p := sum_nonneg hqA
    have : (0 : ℝ) ≤ #A := by positivity
    linarith
  set lam := (M - c) / (2 * N) with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by positivity)
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]; linarith
  set σ : Fin n × Fin n → ℝ := fun p => if p ∈ B then -lam else lam with hσ
  have hcnt : ∀ (ω : Fin n × Fin n → Bool × Bool) (S : Finset (Fin n × Fin n)),
      (cnt ω S : ℝ) = ∑ p ∈ S, Y (ω p) := by
    intro ω S
    simp only [cnt, card_filter, hY]
    push_cast
    rfl
  -- pointwise Chernoff bound
  have hpt : ∀ ω : Fin n × Fin n → Bool × Bool,
      (if (cnt ω B : ℝ) - cnt ω A ≤ c then (1 : ℝ) else 0) ≤
        exp (lam * (c - m0)) * ∏ p ∈ A ∪ B, exp (σ p * (Y (ω p) - q p)) := by
    intro ω
    rw [← Real.exp_sum, ← Real.exp_add, sum_union hAB]
    have eA : ∑ p ∈ A, σ p * (Y (ω p) - q p) = lam * ∑ p ∈ A, (Y (ω p) - q p) := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by simp [hσ, disjoint_left.mp hAB hp]
    have eB : ∑ p ∈ B, σ p * (Y (ω p) - q p) = -lam * ∑ p ∈ B, (Y (ω p) - q p) := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by simp [hσ, hp]
    rw [eA, eB, sum_sub_distrib, sum_sub_distrib]
    split_ifs with h
    · rw [hcnt, hcnt] at h
      refine Real.one_le_exp ?_
      rw [hm0]
      nlinarith
    · exact (exp_pos _).le
  have hexp : wsum (mu n) (fun ω => ∏ p ∈ A ∪ B, exp (σ p * (Y (ω p) - q p))) ≤
      exp (N * lam ^ 2) := by
    rw [wsum_prod_finset hμ (A ∪ B) (fun p y => exp (σ p * (Y y - q p)))]
    calc ∏ p ∈ A ∪ B, ∑ x, mu n p x * exp (σ p * (Y x - q p))
        ≤ ∏ p ∈ A ∪ B, exp (lam ^ 2) := by
          refine prod_le_prod₀ (fun p _ => sum_nonneg fun x _ =>
            mul_nonneg (hμ.nonneg p x) (exp_pos _).le) fun p hp => ?_
          have hp' : p.1 < p.2 := by
            rcases mem_union.mp hp with h | h
            · exact hA p h
            · exact hB p h
          have hs : |σ p| ≤ 1 := by
            simp only [hσ]; split_ifs <;> simp [abs_of_nonneg hlam0, hlam1]
          have hs2 : σ p ^ 2 = lam ^ 2 := by simp only [hσ]; split_ifs <;> ring
          have := mu_mgf_le p hp' (σ p) hs
          rw [hs2] at this
          exact this
      _ = exp (N * lam ^ 2) := by
          rw [prod_const, ← Real.exp_nat_mul, card_union_of_disjoint hAB, hNdef]
          push_cast
          ring_nf
  calc prob (mu n) (fun ω => (cnt ω B : ℝ) - cnt ω A ≤ c)
      ≤ wsum (mu n) (fun ω => exp (lam * (c - m0)) *
          ∏ p ∈ A ∪ B, exp (σ p * (Y (ω p) - q p))) := wsum_mono hμ hpt
    _ = exp (lam * (c - m0)) *
          wsum (mu n) (fun ω => ∏ p ∈ A ∪ B, exp (σ p * (Y (ω p) - q p))) := wsum_const_mul _ _ _
    _ ≤ exp (lam * (c - M)) * exp (N * lam ^ 2) := by
          have h0 : 0 ≤ wsum (mu n) (fun ω => ∏ p ∈ A ∪ B, exp (σ p * (Y (ω p) - q p))) := by
            calc (0 : ℝ) = wsum (mu n) (fun _ => 0) := (wsum_const hμ 0).symm
              _ ≤ _ := wsum_mono hμ fun ω => (prod_pos fun p _ => exp_pos _).le
          refine mul_le_mul (exp_le_exp.mpr ?_) hexp h0 (exp_pos _).le
          nlinarith
    _ = exp (-(M - c) ^ 2 / (4 * (#A + #B))) := by
          rw [← Real.exp_add]
          congr 1
          rw [← hNdef, hlam]
          field_simp
          ring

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

/-- `nthv U i` is the `i`-th value of the order embedding, for `i < #U`. -/
theorem nthv_eq {n : ℕ} (U : Finset (Fin n)) {i : ℕ} (hi : i < #U) :
    nthv U i = ((U.orderEmbOfFin rfl ⟨i, hi⟩ : Fin n) : ℕ) := by
  simp [nthv, hi]

/-- `nthv U` is strictly increasing on `[0, #U)`. -/
theorem nthv_lt_nthv {n : ℕ} (U : Finset (Fin n)) {i j : ℕ} (hij : i < j) (hj : j < #U) :
    nthv U i < nthv U j := by
  rw [nthv_eq U (hij.trans hj), nthv_eq U hj]
  exact Fin.lt_def.mp ((U.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij))

/-- `nthv U` is monotone on `[0, #U)`. -/
theorem nthv_le_nthv {n : ℕ} (U : Finset (Fin n)) {i j : ℕ} (hij : i ≤ j) (hj : j < #U) :
    nthv U i ≤ nthv U j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (nthv_lt_nthv U h hj).le
  · exact le_rfl

/-- Every element of `U` is `nthv U j` for some `j < #U`. -/
theorem exists_nthv {n : ℕ} {U : Finset (Fin n)} {v : Fin n} (hv : v ∈ U) :
    ∃ j < #U, nthv U j = (v : ℕ) := by
  have hr : v ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact hv
  obtain ⟨j, rfl⟩ := hr
  exact ⟨j, j.isLt, nthv_eq U j.isLt⟩

/-- `#{v ∈ U | v < u_i} = i` for `i < #U`. -/
theorem card_filter_lt_nthv {n : ℕ} (U : Finset (Fin n)) {i : ℕ} (hi : i < #U) :
    #(U.filter (fun v : Fin n => (v : ℕ) < nthv U i)) = i := by
  have h : U.filter (fun v : Fin n => (v : ℕ) < nthv U i) =
      (Iio (⟨i, hi⟩ : Fin #U)).map (U.orderEmbOfFin rfl).toEmbedding := by
    ext v
    simp only [mem_filter, Finset.mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hv, hlt⟩
      have hr : v ∈ Set.range (U.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hv
      obtain ⟨j, rfl⟩ := hr
      refine ⟨j, ?_, rfl⟩
      rw [nthv_eq U hi] at hlt
      exact (U.orderEmbOfFin rfl).lt_iff_lt.mp (Fin.lt_def.mpr hlt)
    · rintro ⟨j, hj, rfl⟩
      refine ⟨orderEmbOfFin_mem U rfl j, ?_⟩
      rw [nthv_eq U hi]
      exact Fin.lt_def.mp ((U.orderEmbOfFin rfl).lt_iff_lt.mpr hj)
  rw [h, card_map, Fin.card_Iio]

/-- `#{v ∈ U | u_i ≤ v} = #U - i` for `i < #U`. -/
theorem card_filter_nthv_le {n : ℕ} (U : Finset (Fin n)) {i : ℕ} (hi : i < #U) :
    #(U.filter (fun v : Fin n => nthv U i ≤ (v : ℕ))) = #U - i := by
  have h := card_filter_add_card_filter_not (s := U) (fun v : Fin n => (v : ℕ) < nthv U i)
  have h' : U.filter (fun v : Fin n => ¬ (v : ℕ) < nthv U i) =
      U.filter (fun v : Fin n => nthv U i ≤ (v : ℕ)) := by
    ext v; simp
  rw [card_filter_lt_nthv U hi, h'] at h
  omega

/-- The low half has `#U / 2` elements. -/
theorem card_lowHalf {n : ℕ} (U : Finset (Fin n)) (hk : 1 ≤ #U) : #(lowHalf U) = #U / 2 :=
  card_filter_lt_nthv U (by omega)

/-- The high half has `#U / 2` elements. -/
theorem card_highHalf {n : ℕ} (U : Finset (Fin n)) (hk : 2 ≤ #U) : #(highHalf U) = #U / 2 := by
  unfold highHalf
  rw [card_filter_nthv_le U (by omega)]
  omega

/-- The two halves are disjoint. -/
theorem disjoint_halves {n : ℕ} (U : Finset (Fin n)) : Disjoint (lowHalf U) (highHalf U) := by
  rw [disjoint_left]
  intro v hA hB
  simp only [lowHalf, highHalf, mem_filter] at hA hB
  obtain ⟨j, hj, hjv⟩ := exists_nthv hA.1
  by_cases hk : 2 ≤ #U
  · have := nthv_le_nthv U (show #U / 2 ≤ #U - #U / 2 by omega) (by omega)
    omega
  · have h0 : #U / 2 = 0 := by omega
    have := nthv_le_nthv U (Nat.zero_le j) hj
    rw [h0] at hA
    omega

/-- Splitting a double sum over `W × W` into the pairs `p.1 < p.2` (both orders) and the
diagonal. -/
theorem sum_sum_eq_pairsIn {n : ℕ} {M : Type*} [AddCommMonoid M] (W : Finset (Fin n))
    (g : Fin n → Fin n → M) :
    ∑ v ∈ W, ∑ w ∈ W, g v w = ∑ p ∈ pairsIn W, (g p.1 p.2 + g p.2 p.1) + ∑ v ∈ W, g v v := by
  have hp : ∀ f : Fin n × Fin n → M, ∑ p ∈ pairsIn W, f p =
      ∑ v ∈ W, ∑ w ∈ W, if v < w then f (v, w) else 0 := by
    intro f
    rw [pairsIn, sum_filter, sum_product]
  have hsplit : ∀ v w, g v w = (if v < w then g v w else 0) + (if w < v then g v w else 0) +
      (if v = w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy v w with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hswap : ∑ v ∈ W, ∑ w ∈ W, (if w < v then g v w else 0) =
      ∑ v ∈ W, ∑ w ∈ W, (if v < w then g w v else 0) := sum_comm
  have hdiag : ∑ v ∈ W, ∑ w ∈ W, (if v = w then g v w else 0) = ∑ v ∈ W, g v v :=
    sum_congr rfl fun v hv => by rw [sum_ite_eq]; simp [hv]
  have hpair : ∑ p ∈ pairsIn W, (g p.1 p.2 + g p.2 p.1) =
      ∑ v ∈ W, ∑ w ∈ W, (if v < w then g v w else 0) +
        ∑ v ∈ W, ∑ w ∈ W, (if v < w then g w v else 0) := by
    rw [hp (fun p => g p.1 p.2 + g p.2 p.1), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have hall : ∑ v ∈ W, ∑ w ∈ W, g v w = ∑ v ∈ W, ∑ w ∈ W, (if v < w then g v w else 0) +
      ∑ v ∈ W, ∑ w ∈ W, (if w < v then g v w else 0) +
      ∑ v ∈ W, ∑ w ∈ W, (if v = w then g v w else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => hsplit v w
  rw [hall, hpair, hswap, hdiag]

/-- `2 #(pairsIn W) + #W = #W²`, i.e. `#(pairsIn W) = C(#W, 2)`. -/
theorem two_mul_card_pairsIn {n : ℕ} (W : Finset (Fin n)) :
    2 * #(pairsIn W) + #W = #W * #W := by
  have h := sum_sum_eq_pairsIn W (fun _ _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  linarith

/-- The adjacency indicator of `graphOf ω`. -/
noncomputable def adjN {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (v w : Fin n) : ℕ :=
  if (graphOf ω).Adj v w then 1 else 0

theorem graphOf_adj {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (u v : Fin n) :
    (graphOf ω).Adj u v ↔ u ≠ v ∧ (ω (sym u v)).2 = true := Iff.rfl

theorem adjN_comm {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (v w : Fin n) :
    adjN ω v w = adjN ω w v := by
  simp [adjN, (graphOf ω).adj_comm]

theorem adjN_le_one {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (v w : Fin n) : adjN ω v w ≤ 1 := by
  unfold adjN; split_ifs <;> simp

/-- The degree as a sum of adjacency indicators. -/
theorem degU_eq_sum {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (U : Finset (Fin n)) (v : Fin n) :
    degU ω U v = ∑ w ∈ U, adjN ω v w := by
  rw [degU, card_filter]; rfl

/-- `∑_{v,w ∈ W} [v ~ w] = 2 e(W)`. -/
theorem sum_sum_adjN {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (W : Finset (Fin n)) :
    ∑ v ∈ W, ∑ w ∈ W, adjN ω v w = 2 * cnt ω (pairsIn W) := by
  rw [sum_sum_eq_pairsIn, cnt, card_filter, mul_sum]
  have hd : ∑ v ∈ W, adjN ω v v = 0 :=
    sum_eq_zero fun v _ => by simp [adjN]
  rw [hd, add_zero]
  refine sum_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (mem_filter.mp hp).2
  have h1 : sym p.1 p.2 = p := by simp [sym, min_eq_left hlt.le, max_eq_right hlt.le]
  have h2 : sym p.2 p.1 = p := by simp [sym, min_eq_right hlt.le, max_eq_left hlt.le]
  simp only [adjN, graphOf_adj, h1, h2, ne_eq, hlt.ne, hlt.ne', not_false_eq_true, true_and]
  split_ifs <;> simp

theorem diff_le_of_regular {n : ℕ} (ω : Fin n × Fin n → Bool × Bool) (U : Finset (Fin n))
    (hU : RegularIn ω U) :
    (cnt ω (pairsIn (highHalf U)) : ℝ) - cnt ω (pairsIn (lowHalf U)) ≤ (#U / 2 : ℕ) / 2 := by
  obtain ⟨d, hd⟩ := hU
  by_cases hk : 2 ≤ #U
  · have hA := card_lowHalf U (by omega)
    have hB := card_highHalf U hk
    have hAU : lowHalf U ⊆ U := filter_subset _ _
    have hBU : highHalf U ⊆ U := filter_subset _ _
    have hAB : lowHalf U ∪ highHalf U ⊆ U := union_subset hAU hBU
    have hR : #(U \ (lowHalf U ∪ highHalf U)) ≤ 1 := by
      rw [card_sdiff_of_subset hAB, card_union_of_disjoint (disjoint_halves U)]
      omega
    have hexp : ∀ X : Finset (Fin n), ∑ v ∈ X, degU ω U v =
        ∑ v ∈ X, ∑ w ∈ lowHalf U, adjN ω v w + ∑ v ∈ X, ∑ w ∈ highHalf U, adjN ω v w +
          ∑ v ∈ X, ∑ w ∈ U \ (lowHalf U ∪ highHalf U), adjN ω v w := by
      intro X
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [degU_eq_sum, ← sum_sdiff hAB, sum_union (disjoint_halves U)]
      ring
    have hdeg : ∀ X ⊆ U, ∑ v ∈ X, degU ω U v = #X * d := by
      intro X hX
      rw [sum_congr rfl fun v hv => hd v (hX hv), sum_const, smul_eq_mul]
    have hsymm : ∑ v ∈ lowHalf U, ∑ w ∈ highHalf U, adjN ω v w =
        ∑ v ∈ highHalf U, ∑ w ∈ lowHalf U, adjN ω v w := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => adjN_comm ω _ _
    have hrest : ∑ v ∈ lowHalf U, ∑ w ∈ U \ (lowHalf U ∪ highHalf U), adjN ω v w ≤
        #(lowHalf U) := by
      calc _ ≤ ∑ v ∈ lowHalf U, ∑ w ∈ U \ (lowHalf U ∪ highHalf U), 1 :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => adjN_le_one ω _ _
        _ = #(lowHalf U) * #(U \ (lowHalf U ∪ highHalf U)) := by simp
        _ ≤ #(lowHalf U) * 1 := Nat.mul_le_mul_left _ hR
        _ = _ := mul_one _
    have eA := hexp (lowHalf U)
    have eB := hexp (highHalf U)
    rw [hdeg _ hAU, sum_sum_adjN] at eA
    rw [hdeg _ hBU, sum_sum_adjN, ← hsymm] at eB
    rw [hA] at eA hrest
    rw [hB] at eB
    have key : 2 * cnt ω (pairsIn (highHalf U)) ≤ 2 * cnt ω (pairsIn (lowHalf U)) + #U / 2 := by
      omega
    have key' : (2 * cnt ω (pairsIn (highHalf U)) : ℝ) ≤
        2 * cnt ω (pairsIn (lowHalf U)) + ((#U / 2 : ℕ) : ℝ) := by exact_mod_cast key
    linarith
  · have hB1 : #(highHalf U) ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    have hpc := two_mul_card_pairsIn (highHalf U)
    have hB0 : #(pairsIn (highHalf U)) = 0 := by
      interval_cases h : #(highHalf U) <;> omega
    have hc : cnt ω (pairsIn (highHalf U)) = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans hB0.le)
    rw [hc, show #U / 2 = 0 by omega]
    simp

theorem mean_diff_ge {n : ℕ} (U : Finset (Fin n)) (L : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ #U) :
    ((#U / 2 : ℕ) - 1 : ℝ) * L * spread U L / (4 * n) ≤
      ∑ p ∈ pairsIn (highHalf U), (1 / 4 + alpha n p) -
        ∑ p ∈ pairsIn (lowHalf U), (1 / 4 + alpha n p) := by
  have hn : 0 < n := by
    obtain ⟨v, _⟩ : U.Nonempty := card_pos.mp (by omega)
    exact v.pos
  have hA := card_lowHalf U (by omega)
  have hB := card_highHalf U (by omega)
  have hps : ∀ W : Finset (Fin n), ∑ p ∈ pairsIn W, (((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ)) =
      ((#W : ℝ) - 1) * ∑ v ∈ W, ((v : ℕ) : ℝ) := by
    intro W
    have h := sum_sum_eq_pairsIn W (fun v _ => ((v : ℕ) : ℝ))
    simp only [sum_const, nsmul_eq_mul] at h
    rw [← mul_sum] at h
    rw [sub_mul, one_mul]
    linarith
  have hal : ∀ W : Finset (Fin n), ∑ p ∈ pairsIn W, (1 / 4 + alpha n p) =
      (#(pairsIn W) : ℝ) / 4 + ((#W : ℝ) - 1) * (∑ v ∈ W, ((v : ℕ) : ℝ)) / (4 * n) := by
    intro W
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← hps W, sum_div]
    simp only [alpha]
    ring
  have hpAB : #(pairsIn (lowHalf U)) = #(pairsIn (highHalf U)) := by
    have h1 := two_mul_card_pairsIn (lowHalf U)
    have h2 := two_mul_card_pairsIn (highHalf U)
    rw [hA] at h1
    rw [hB] at h2
    omega
  -- the key bound `L · spread ≤ ΣB - ΣA`
  have hA'c : #(U.filter (fun v : Fin n => (v : ℕ) < nthv U L)) = L :=
    card_filter_lt_nthv U (by omega)
  have hB'c : #(U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ))) = L := by
    rw [card_filter_nthv_le U (by omega)]; omega
  have hA'A : U.filter (fun v : Fin n => (v : ℕ) < nthv U L) ⊆ lowHalf U := by
    intro v hv
    have hv' := mem_filter.mp hv
    have := nthv_le_nthv U (show L ≤ #U / 2 by omega) (by omega)
    unfold lowHalf
    exact mem_filter.mpr ⟨hv'.1, by omega⟩
  have hB'B : U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ)) ⊆ highHalf U := by
    intro v hv
    have hv' := mem_filter.mp hv
    have := nthv_le_nthv U (show #U - #U / 2 ≤ #U - L by omega) (by omega)
    unfold highHalf
    exact mem_filter.mpr ⟨hv'.1, by omega⟩
  have hc1 : nthv U (#U / 2) ≤ nthv U (#U - #U / 2) := nthv_le_nthv U (by omega) (by omega)
  have hsA' : ∑ v ∈ U.filter (fun v : Fin n => (v : ℕ) < nthv U L), ((v : ℕ) : ℝ) ≤
      #(U.filter (fun v : Fin n => (v : ℕ) < nthv U L)) • ((nthv U (L - 1) : ℕ) : ℝ) := by
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    have hv' := mem_filter.mp hv
    obtain ⟨j, hj, hjv⟩ := exists_nthv hv'.1
    have hjL : j < L := by
      by_contra hc
      have := nthv_le_nthv U (not_lt.mp hc) hj
      omega
    have := nthv_le_nthv U (show j ≤ L - 1 by omega) (by omega)
    exact_mod_cast (show (v : ℕ) ≤ nthv U (L - 1) by omega)
  have hsA : ∑ v ∈ lowHalf U \ U.filter (fun v : Fin n => (v : ℕ) < nthv U L), ((v : ℕ) : ℝ) ≤
      #(lowHalf U \ U.filter (fun v : Fin n => (v : ℕ) < nthv U L)) •
        ((nthv U (#U / 2) : ℕ) : ℝ) := by
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    have hv' := mem_filter.mp (mem_sdiff.mp hv).1
    exact_mod_cast hv'.2.le
  have hsB' : #(U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ))) •
      ((nthv U (#U - L) : ℕ) : ℝ) ≤
        ∑ v ∈ U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ)), ((v : ℕ) : ℝ) := by
    refine card_nsmul_le_sum _ _ _ fun v hv => ?_
    exact_mod_cast (mem_filter.mp hv).2
  have hsB : #(highHalf U \ U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ))) •
      ((nthv U (#U / 2) : ℕ) : ℝ) ≤
        ∑ v ∈ highHalf U \ U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ)),
          ((v : ℕ) : ℝ) := by
    refine card_nsmul_le_sum _ _ _ fun v hv => ?_
    have hv' := mem_filter.mp (mem_sdiff.mp hv).1
    exact_mod_cast hc1.trans hv'.2
  have hcd : #(highHalf U \ U.filter (fun v : Fin n => nthv U (#U - L) ≤ (v : ℕ))) =
      #(lowHalf U \ U.filter (fun v : Fin n => (v : ℕ) < nthv U L)) := by
    rw [card_sdiff_of_subset hA'A, card_sdiff_of_subset hB'B, hA, hB, hA'c, hB'c]
  have hspread : (spread U L : ℝ) = (nthv U (#U - L) : ℝ) - (nthv U (L - 1) : ℝ) := by
    rw [spread, Nat.cast_sub (nthv_le_nthv U (by omega) (by omega))]
  have hsumA := sum_sdiff hA'A (f := fun v : Fin n => ((v : ℕ) : ℝ))
  have hsumB := sum_sdiff hB'B (f := fun v : Fin n => ((v : ℕ) : ℝ))
  rw [nsmul_eq_mul] at hsA' hsA hsB' hsB
  rw [hcd] at hsB
  rw [hA'c] at hsA'
  rw [hB'c] at hsB'
  have key : (L : ℝ) * spread U L ≤
      ∑ v ∈ highHalf U, ((v : ℕ) : ℝ) - ∑ v ∈ lowHalf U, ((v : ℕ) : ℝ) := by
    rw [hspread]; linarith
  rw [hal, hal, hpAB, hA, hB]
  have hh1 : (1 : ℝ) ≤ ((#U / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ #U / 2 by omega)
  have hfin : (((#U / 2 : ℕ) : ℝ) - 1) * L * spread U L / (4 * n) ≤
      ((((#U / 2 : ℕ) : ℝ) - 1) * ∑ v ∈ highHalf U, ((v : ℕ) : ℝ) -
        (((#U / 2 : ℕ) : ℝ) - 1) * ∑ v ∈ lowHalf U, ((v : ℕ) : ℝ)) / (4 * n) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have e : ((((#U / 2 : ℕ) : ℝ) - 1) * ∑ v ∈ highHalf U, ((v : ℕ) : ℝ) -
        (((#U / 2 : ℕ) : ℝ) - 1) * ∑ v ∈ lowHalf U, ((v : ℕ) : ℝ)) / (4 * n) =
      (((#U / 2 : ℕ) : ℝ) - 1) * (∑ v ∈ highHalf U, ((v : ℕ) : ℝ)) / (4 * n) -
        (((#U / 2 : ℕ) : ℝ) - 1) * (∑ v ∈ lowHalf U, ((v : ℕ) : ℝ)) / (4 * n) := by ring
  linarith

theorem disjoint_pairsIn_halves {n : ℕ} (U : Finset (Fin n)) :
    Disjoint (pairsIn (lowHalf U)) (pairsIn (highHalf U)) := by
  rw [disjoint_left]
  intro p hA hB
  have h1 := (mem_product.mp (mem_filter.mp hA).1).1
  have h2 := (mem_product.mp (mem_filter.mp hB).1).1
  exact disjoint_left.mp (disjoint_halves U) h1 h2

theorem card_pairsIn_halves {n : ℕ} (U : Finset (Fin n)) (hU : 4 ≤ #U) :
    0 < #(pairsIn (lowHalf U)) + #(pairsIn (highHalf U)) ∧
      4 * ((#(pairsIn (lowHalf U)) + #(pairsIn (highHalf U)) : ℕ) : ℝ) ≤ (#U : ℝ) ^ 2 := by
  have h1 := two_mul_card_pairsIn (lowHalf U)
  have h2 := two_mul_card_pairsIn (highHalf U)
  rw [card_lowHalf U (by omega)] at h1
  rw [card_highHalf U (by omega)] at h2
  obtain ⟨h, hh⟩ : ∃ h, #U / 2 = h := ⟨_, rfl⟩
  rw [hh] at h1 h2
  have hk2 : 2 * h ≤ #U := by omega
  have h2le : 2 ≤ h := by omega
  constructor
  · nlinarith
  · have : 4 * (#(pairsIn (lowHalf U)) + #(pairsIn (highHalf U))) ≤ #U ^ 2 := by
      nlinarith [Nat.mul_le_mul hk2 hk2]
    exact_mod_cast this

/-! ## 7. Case 1 counting -/

/-- `nthv U i` is a value of `U`, for `i < #U`. -/
theorem nthv_mem_image {n : ℕ} (U : Finset (Fin n)) {i : ℕ} (hi : i < #U) :
    nthv U i ∈ U.image (fun v : Fin n => (v : ℕ)) := by
  rw [nthv_eq U hi]
  exact mem_image_of_mem _ (orderEmbOfFin_mem U rfl _)

/-- `nthv U i < n`, for `i < #U`. -/
theorem nthv_lt {n : ℕ} (U : Finset (Fin n)) {i : ℕ} (hi : i < #U) : nthv U i < n := by
  rw [nthv_eq U hi]; exact Fin.isLt _

/-- `nthv U` is injective on `[0, #U)`. -/
theorem nthv_inj {n : ℕ} (U : Finset (Fin n)) {i j : ℕ} (hi : i < #U) (hj : j < #U)
    (h : nthv U i = nthv U j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (nthv_lt_nthv U hij hj).ne
  · exact hij
  · exact absurd h (nthv_lt_nthv U hij hi).ne'

/-- Code of a `k`-set with small spread: its first `L` values, its last `L` values, and the
offsets of the middle values from `u_{L-1}`. -/
noncomputable def spreadCode {n : ℕ} (k L : ℕ) (U : Finset (Fin n)) :
    (Fin L → ℕ) × (Fin L → ℕ) × Finset ℕ :=
  (fun i => nthv U i, fun i => nthv U (k - L + i),
    (Ico L (k - L)).image (fun i => nthv U i - nthv U (L - 1) - 1))

/-- Decoding `spreadCode` gives back the values of `U`. -/
theorem decode_spreadCode {n : ℕ} (k L : ℕ) (hL : 1 ≤ L) (hLk : 2 * L ≤ k) (U : Finset (Fin n))
    (hU : #U = k) :
    univ.image (spreadCode k L U).1 ∪ univ.image (spreadCode k L U).2.1 ∪
      (spreadCode k L U).2.2.image (fun m => m + (spreadCode k L U).1 ⟨L - 1, by omega⟩ + 1) =
      U.image (fun v : Fin n => (v : ℕ)) := by
  subst hU
  ext x
  rw [mem_image (s := U)]
  simp only [spreadCode, mem_union, mem_image, mem_univ, true_and, mem_Ico]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨m, ⟨i, ⟨hi1, hi2⟩, rfl⟩, rfl⟩)
    · exact mem_image.mp (nthv_mem_image U (i := i) (by omega))
    · exact mem_image.mp (nthv_mem_image U (i := #U - L + i) (by omega))
    · have := nthv_lt_nthv U (show L - 1 < i by omega) (by omega)
      rw [show nthv U i - nthv U (L - 1) - 1 + nthv U (L - 1) + 1 = nthv U i by omega]
      exact mem_image.mp (nthv_mem_image U (i := i) (by omega))
  · intro hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨j, hj, hjv⟩ := exists_nthv hv
    rw [← hjv]
    by_cases h1 : j < L
    · exact Or.inl (Or.inl ⟨⟨j, h1⟩, rfl⟩)
    by_cases h2 : #U - L ≤ j
    · exact Or.inl (Or.inr ⟨⟨j - (#U - L), by omega⟩, by simp only; congr 1; omega⟩)
    · right
      have := nthv_lt_nthv U (show L - 1 < j by omega) hj
      exact ⟨_, ⟨j, ⟨by omega, by omega⟩, rfl⟩, by omega⟩

theorem card_small_spread_le (n k L T : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ k) :
    #{U ∈ powersetCard k (univ : Finset (Fin n)) | spread U L ≤ T} ≤
      n ^ (2 * L) * T.choose (k - 2 * L) := by
  set P : Finset (Fin L → ℕ) := Fintype.piFinset fun _ => range n
  have hP : #P = n ^ L := by simp [P]
  calc #{U ∈ powersetCard k (univ : Finset (Fin n)) | spread U L ≤ T}
      ≤ #(P ×ˢ P ×ˢ powersetCard (k - 2 * L) (range T)) := by
        refine card_le_card_of_injOn (spreadCode k L) ?_ ?_
        · intro U hU
          simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hU
          obtain ⟨hk, hs⟩ := hU
          simp only [coe_product, Set.mem_prod, mem_coe, P, Fintype.mem_piFinset, mem_range,
            spreadCode, mem_powersetCard]
          refine ⟨fun i => nthv_lt U (by omega), fun i => nthv_lt U (by omega), ?_, ?_⟩
          · intro m hm
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
            rw [mem_Ico] at hi
            have h1 := nthv_lt_nthv U (show L - 1 < i by omega) (by omega)
            have h2 := nthv_lt_nthv U (show i < k - L by omega) (by omega)
            unfold spread at hs
            rw [hk] at hs
            rw [mem_range]; omega
          · rw [card_image_of_injOn, Nat.card_Ico]
            · omega
            · intro i hi j hj hij
              simp only [coe_Ico, Set.mem_Ico] at hi hj
              have h1 := nthv_lt_nthv U (show L - 1 < i by omega) (by omega)
              have h2 := nthv_lt_nthv U (show L - 1 < j by omega) (by omega)
              exact nthv_inj U (by omega) (by omega) (by simp only at hij; omega)
        · intro U hU V hV hUV
          simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hU hV
          have e := decode_spreadCode k L hL (by omega) U hU.1
          rw [hUV, decode_spreadCode k L hL (by omega) V hV.1] at e
          exact (image_injective Fin.val_injective e).symm
    _ = n ^ (2 * L) * T.choose (k - 2 * L) := by
        rw [card_product, card_product, hP, card_powersetCard, card_range]; ring

/-! ## 8. Union bound -/

/-- Case 2 for one set: if `spread U L ≥ T + 1`, the event `cnt high - cnt low ≤ h/2` is rare. -/
theorem prob_case2_le {n : ℕ} (U : Finset (Fin n)) (L T : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ #U)
    (hs : T + 1 ≤ spread U L)
    (hM : ((#U / 2 : ℕ) : ℝ) / 2 ≤ ((#U / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n)) :
    prob (mu n) (fun ω => (cnt ω (pairsIn (highHalf U)) : ℝ) - cnt ω (pairsIn (lowHalf U)) ≤
        ((#U / 2 : ℕ) : ℝ) / 2) ≤
      exp (-(((#U / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n) - ((#U / 2 : ℕ) : ℝ) / 2) ^ 2
        / (#U : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < n := by
    obtain ⟨v, _⟩ : U.Nonempty := card_pos.mp (by omega)
    exact_mod_cast v.pos
  have hh : (1 : ℝ) ≤ ((#U / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ #U / 2 by omega)
  obtain ⟨hN, h4N⟩ := card_pairsIn_halves U (by omega)
  have hmean := mean_diff_ge U L hL hLk
  set M := ((#U / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n) with hMdef
  have hMm : M ≤ ((#U / 2 : ℕ) - 1 : ℝ) * L * spread U L / (4 * n) := by
    rw [hMdef]
    gcongr
    exact_mod_cast hs
  refine (prob_diff_le _ _ (disjoint_pairsIn_halves U) (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => (mem_filter.mp hp).2) _ M (by positivity) hM (hMm.trans hmean) hN).trans ?_
  rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  push_cast at h4N
  have hN' : (0 : ℝ) < 4 * ((#(pairsIn (lowHalf U)) : ℝ) + #(pairsIn (highHalf U))) := by
    have : (0 : ℝ) < #(pairsIn (lowHalf U)) + #(pairsIn (highHalf U)) := by exact_mod_cast hN
    linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) hN' h4N

theorem prob_exists_regular_le (n k L T : ℕ) (hL : 1 ≤ L) (hLk : 4 * L ≤ k)
    (hM : ((k / 2 : ℕ) : ℝ) / 2 ≤ ((k / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n)) :
    prob (mu n) (fun ω => ∃ U : Finset (Fin n), #U = k ∧ RegularIn ω U) ≤
      n ^ (2 * L) * T.choose (k - 2 * L) * ((k + 1) * √((2 * exp 1 / k) ^ k)) +
        n ^ k * exp (-(((k / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n) - ((k / 2 : ℕ) : ℝ) / 2) ^ 2
          / k ^ 2) := by
  have hμ := isProb_mu n
  set S := powersetCard k (univ : Finset (Fin n))
  set a : ℝ := (k + 1) * √((2 * exp 1 / k) ^ k)
  set b : ℝ := exp (-(((k / 2 : ℕ) - 1 : ℝ) * L * (T + 1) / (4 * n) - ((k / 2 : ℕ) : ℝ) / 2) ^ 2
    / k ^ 2)
  let P : Finset (Fin n) → (Fin n × Fin n → Bool × Bool) → Prop := fun U =>
    if spread U L ≤ T then fun ω => RegularIn ω U else fun ω =>
      (cnt ω (pairsIn (highHalf U)) : ℝ) - cnt ω (pairsIn (lowHalf U)) ≤ ((#U / 2 : ℕ) : ℝ) / 2
  have hP : ∀ U ∈ S, prob (mu n) (P U) ≤ if spread U L ≤ T then a else b := by
    intro U hU
    have hk : #U = k := (mem_powersetCard.mp hU).2
    by_cases hs : spread U L ≤ T
    · simp only [P, hs, ite_true, a]
      rw [← hk]
      exact prob_regular_le U (by omega)
    · simp only [P, hs, ite_false, b]
      rw [← hk] at hM ⊢
      exact prob_case2_le U L T hL (by omega) (by omega) hM
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  calc prob (mu n) (fun ω => ∃ U : Finset (Fin n), #U = k ∧ RegularIn ω U)
      ≤ prob (mu n) (fun ω => ∃ U ∈ S, P U ω) := by
        refine prob_mono hμ fun ω ⟨U, hk, hreg⟩ => ⟨U, mem_powersetCard.mpr ⟨subset_univ _, hk⟩, ?_⟩
        by_cases hs : spread U L ≤ T
        · simp only [P, hs, ite_true]; exact hreg
        · simp only [P, hs, ite_false]; exact diff_le_of_regular ω U hreg
    _ ≤ ∑ U ∈ S, prob (mu n) (P U) := prob_exists_le hμ S P
    _ ≤ ∑ U ∈ S, (if spread U L ≤ T then a else b) := sum_le_sum hP
    _ = #{U ∈ S | spread U L ≤ T} * a + #{U ∈ S | ¬ spread U L ≤ T} * b := by
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ n ^ (2 * L) * T.choose (k - 2 * L) * a + n ^ k * b := by
        gcongr
        · exact_mod_cast card_small_spread_le n k L T hL hLk
        · have h1 : #{U ∈ S | ¬ spread U L ≤ T} ≤ n ^ k :=
            (card_filter_le _ _).trans (by
              rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow n k)
          exact_mod_cast h1

/-! ## 9. Arithmetic -/

noncomputable def K (n : ℕ) : ℕ := ⌈200 * √n * log n ^ (3 / 4 : ℝ)⌉₊

noncomputable def Lp (n k : ℕ) : ℕ := ⌊(k : ℝ) / log n⌋₊

noncomputable def Tp (k : ℕ) : ℕ := ⌊exp (-5) * (k : ℝ) ^ (3 / 2 : ℝ)⌋₊

/-- `exp 1 ^ j` with the numeric upper bound `exp 1 < 2.7182818286`. -/
theorem exp_nat_le (j : ℕ) : exp j ≤ 2.7182818286 ^ j := by
  rw [← mul_one (j : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le j

/-- `log n ≥ 4` for `n ≥ 10000`. -/
theorem four_le_log {n : ℕ} (hn : 10000 ≤ n) : (4 : ℝ) ≤ log n := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := exp_nat_le 4
  norm_num at this ⊢
  linarith

/-- `log x ≤ 2 √x` for `x ≥ 0`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : log x ≤ 2 * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h1 : log x = 2 * log √x := by rw [Real.log_sqrt hx.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

/-- `k ^ (3/2) = k √k`. -/
theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `C(T, m) ≤ (e T / m)^m`. -/
theorem choose_le_exp_mul_pow (T m : ℕ) (hm : 0 < m) :
    (T.choose m : ℝ) ≤ (exp 1 * T / m) ^ m := by
  have h1 : (T.choose m : ℝ) ≤ (T : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m T
  have h2 := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  refine h1.trans ?_
  rw [div_le_iff₀ hf, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hf] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (T : ℝ) ^ m * (m : ℝ) ^ m ≤ T ^ m * (exp m * m.factorial) := by gcongr
    _ = exp m * T ^ m * m.factorial := by ring

/-- Case 2 numerics: with `h ≈ k/2`, `L ≥ k/(2ℓ)`, `T + 1 ≥ e^{-5} k √k` and `k` large compared
to `n ℓ^{3/2}`, the mean `M = (h-1) L (T+1)/(4n)` is at least `h/2` and
`(M - h/2)²/k² ≥ 2 k ℓ`. -/
theorem case2_real (n ℓ k h L T : ℝ) (hn : 0 < n) (hℓ : 1 ≤ ℓ) (hk : 6 ≤ k)
    (hh : k / 2 - 1 / 2 ≤ h) (hh' : h ≤ k / 2) (hL : k / (2 * ℓ) ≤ L)
    (hT : exp (-5) * (k * √k) ≤ T + 1) (hk2 : 16 * n * ℓ * exp 5 ≤ k ^ 2)
    (hk4 : 8192 * n ^ 2 * ℓ ^ 3 * exp 10 ≤ k ^ 4) :
    h / 2 ≤ (h - 1) * L * (T + 1) / (4 * n) ∧
      2 * k * ℓ ≤ ((h - 1) * L * (T + 1) / (4 * n) - h / 2) ^ 2 / k ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hk0 : 0 < k := by linarith
  have hs : 1 ≤ √k := Real.one_le_sqrt.mpr (by linarith)
  have hss : √k ^ 2 = k := Real.sq_sqrt hk0.le
  set M := (h - 1) * L * (T + 1) / (4 * n) with hMdef
  set M0 := exp (-5) * k ^ 3 * √k / (32 * n * ℓ) with hM0def
  have hM0 : M0 ≤ M := by
    have e : M0 = (k / 4) * (k / (2 * ℓ)) * (exp (-5) * (k * √k)) / (4 * n) := by
      rw [hM0def]; field_simp; ring
    have h1 : 0 ≤ h - 1 := by linarith
    have hL0 : 0 ≤ L := le_trans (by positivity) hL
    rw [e, hMdef]
    gcongr
    linarith
  have e5 : exp (-5) * exp 5 = 1 := by rw [← Real.exp_add]; norm_num
  have e10 : exp (-5) ^ 2 * exp 10 = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hk2' : 16 * n * ℓ ≤ exp (-5) * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk2 (exp_pos (-5)).le
    have e : exp (-5) * (16 * n * ℓ * exp 5) = 16 * n * ℓ := by
      rw [show exp (-5) * (16 * n * ℓ * exp 5) = 16 * n * ℓ * (exp (-5) * exp 5) by ring, e5,
        mul_one]
    linarith
  have hM0k : k / 2 ≤ M0 := by
    rw [hM0def, le_div_iff₀ (by positivity)]
    have : k ≤ k * √k := le_mul_of_one_le_right hk0.le hs
    calc k / 2 * (32 * n * ℓ) = (16 * n * ℓ) * k := by ring
      _ ≤ (exp (-5) * k ^ 2) * (k * √k) := by gcongr
      _ = exp (-5) * k ^ 3 * √k := by ring
  have hM : h ≤ M := by linarith
  have h0 : 0 ≤ h := by linarith
  refine ⟨by linarith, ?_⟩
  have hdiff : M0 / 2 ≤ M - h / 2 := by linarith
  have hM0pos : 0 ≤ M0 / 2 := by linarith
  have hsq : (M0 / 2) ^ 2 ≤ (M - h / 2) ^ 2 := pow_le_pow_left₀ hM0pos hdiff 2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hsq
  have hM0sq : (M0 / 2) ^ 2 = exp (-5) ^ 2 * k ^ 7 / (4096 * n ^ 2 * ℓ ^ 2) := by
    rw [hM0def]; field_simp
    rw [show (√k) ^ 2 = k from hss]; ring
  rw [hM0sq, le_div_iff₀ (by positivity)]
  have hk4' : 8192 * n ^ 2 * ℓ ^ 3 ≤ exp (-5) ^ 2 * k ^ 4 := by
    have := mul_le_mul_of_nonneg_left hk4 (sq_nonneg (exp (-5)))
    have e : exp (-5) ^ 2 * (8192 * n ^ 2 * ℓ ^ 3 * exp 10) = 8192 * n ^ 2 * ℓ ^ 3 := by
      rw [show exp (-5) ^ 2 * (8192 * n ^ 2 * ℓ ^ 3 * exp 10) =
        8192 * n ^ 2 * ℓ ^ 3 * (exp (-5) ^ 2 * exp 10) by ring, e10, mul_one]
    linarith
  calc 2 * k * ℓ * k ^ 2 * (4096 * n ^ 2 * ℓ ^ 2) = (8192 * n ^ 2 * ℓ ^ 3) * k ^ 3 := by ring
    _ ≤ (exp (-5) ^ 2 * k ^ 4) * k ^ 3 := by gcongr
    _ = exp (-5) ^ 2 * k ^ 7 := by ring

/-- `√(x^k) = (√x)^k` for `x ≥ 0`. -/
theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = √x ^ k := by
  rw [show x ^ k = (√x ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx],
    Real.sqrt_sq (by positivity)]

/-- `2 (n+1)(k+1) (2/3)^k ≤ 1` for `k ≥ 20000` and `n ≤ k²`. -/
theorem two_thirds_pow_small (n k : ℕ) (hk : 20000 ≤ k) (hnk : n ≤ k ^ 2) :
    ((k : ℝ) + 1) * (2 / 3) ^ k ≤ 1 / (2 * (n + 1)) := by
  have hk' : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk' : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnk
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlog : (1 : ℝ) / 3 ≤ log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢; linarith
  have hQ : exp (k / 3) ≤ (3 / 2 : ℝ) ^ k := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num), ← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by nlinarith)
  have hE := Real.pow_div_factorial_le_exp ((k : ℝ) / 3) (by positivity) 4
  norm_num [Nat.factorial] at hE
  have hqQ : (3 / 2 : ℝ) ^ k * (2 / 3) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hq : (0 : ℝ) ≤ (2 / 3) ^ k := by positivity
  have hX : 2 * (n + 1) * ((k : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ k := by
    have h1 : 2 * (n + 1) * ((k : ℝ) + 1) ≤ 8 * (k : ℝ) ^ 3 := by nlinarith
    have h2 : 8 * (k : ℝ) ^ 3 ≤ (k / 3) ^ 4 / 24 := by
      have : (k : ℝ) ^ 4 = k * k ^ 3 := by ring
      rw [div_pow, this]
      have h3 : (0 : ℝ) ≤ k ^ 3 := by positivity
      nlinarith
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Case 1 numerics: for `k ≥ 20000`, `n ≤ k²`, `4L ≤ k`, `L log n ≤ k` and
`T ≤ e^{-5} k √k`, `n^{2L} C(T, k-2L) (k+1) √((2e/k)^k) ≤ 1/(2(n+1))`. The bound is
`(k+1) ρ^k` with `ρ = 2 √(2e) / e² ≤ 2/3`. -/
theorem case1_bound (n k L T : ℕ) (hn : 2 ≤ n) (hk : 20000 ≤ k) (hnk : n ≤ k ^ 2)
    (hLk : 4 * L ≤ k) (hLl : (L : ℝ) * log n ≤ k) (hT : (T : ℝ) ≤ exp (-5) * (k * √k)) :
    (n : ℝ) ^ (2 * L) * (T.choose (k - 2 * L) : ℝ) * ((k + 1) * √((2 * exp 1 / k) ^ k)) ≤
      1 / (2 * (n + 1)) := by
  have hk' : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((k - 2 * L : ℕ) : ℝ) = k - 2 * L := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hLk' : (4 * L : ℝ) ≤ k := by exact_mod_cast hLk
  have hmk : (k : ℝ) / 2 ≤ ((k - 2 * L : ℕ) : ℝ) := by rw [hm]; linarith
  have hm0 : 0 < k - 2 * L := by omega
  have hsk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  -- (a) `n^{2L} ≤ e^{2k}`
  have ha : (n : ℝ) ^ (2 * L) ≤ exp 2 ^ k := by
    have e : (n : ℝ) ^ (2 * L) = exp (((2 * L : ℕ) : ℝ) * log n) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [e, ← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by push_cast; nlinarith)
  -- (b) `C(T, m) ≤ B^k` with `B = 2 √k / e⁴`
  set B : ℝ := 2 * √k / exp 4 with hB
  have e45 : exp 1 * exp 4 = exp 5 := by rw [← Real.exp_add]; norm_num
  have e55 : exp (-5) * exp 5 = 1 := by rw [← Real.exp_add]; norm_num
  have hbase : exp 1 * T / ((k - 2 * L : ℕ) : ℝ) ≤ B := by
    rw [hB, div_le_div_iff₀ (by linarith) (exp_pos 4)]
    have hT5 : (T : ℝ) * exp 5 ≤ k * √k := by
      have := mul_le_mul_of_nonneg_right hT (exp_pos 5).le
      rw [show exp (-5) * (k * √k) * exp 5 = k * √k * (exp (-5) * exp 5) by ring, e55,
        mul_one] at this
      exact this
    calc exp 1 * T * exp 4 = T * (exp 1 * exp 4) := by ring
      _ = T * exp 5 := by rw [e45]
      _ ≤ k * √k := hT5
      _ = 2 * √k * (k / 2) := by ring
      _ ≤ 2 * √k * ((k - 2 * L : ℕ) : ℝ) := by gcongr
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (exp_pos 4)]
    have h4 := exp_nat_le 4
    have hs : (100 : ℝ) ≤ √k := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    norm_num at h4 ⊢; linarith
  have hb : (T.choose (k - 2 * L) : ℝ) ≤ B ^ k :=
    (choose_le_exp_mul_pow T _ hm0).trans <|
      (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hB1 (by omega))
  -- (c) the regular-set factor
  have hc : √((2 * exp 1 / k) ^ k) = √(2 * exp 1 / k) ^ k := sqrt_pow_eq (by positivity) k
  -- (d) `ρ ≤ 2/3`
  have hρ : exp 2 * B * √(2 * exp 1 / k) ≤ 2 / 3 := by
    have e1 : √k * √(2 * exp 1 / k) = √(2 * exp 1) := by
      rw [← Real.sqrt_mul hk0.le]; congr 1; field_simp
    have e2 : exp 2 * B * √(2 * exp 1 / k) = 2 * √(2 * exp 1) / exp 2 := by
      rw [hB, show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      field_simp
      rw [← e1]
    rw [e2, div_le_iff₀ (exp_pos 2)]
    have hs : √(2 * exp 1) ≤ 2.34 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.exp_one_lt_d9; norm_num; linarith
    have h2 : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
    norm_num at h2; linarith
  have hρ0 : 0 ≤ exp 2 * B * √(2 * exp 1 / k) := by positivity
  calc (n : ℝ) ^ (2 * L) * (T.choose (k - 2 * L) : ℝ) * ((k + 1) * √((2 * exp 1 / k) ^ k))
      ≤ exp 2 ^ k * B ^ k * ((k + 1) * √(2 * exp 1 / k) ^ k) := by
        rw [hc]; gcongr
    _ = (k + 1) * (exp 2 * B * √(2 * exp 1 / k)) ^ k := by rw [mul_pow, mul_pow]; ring
    _ ≤ (k + 1) * (2 / 3) ^ k := by gcongr
    _ ≤ 1 / (2 * (n + 1)) := two_thirds_pow_small n k hk hnk

/-- Size of `k ≥ K n` for `n ≥ 10000` (with `ℓ = log n`): `k ≥ 20000`, `n ≤ k²`, `100 ℓ ≤ k`,
`16 n ℓ e⁵ ≤ k²` and `8192 n² ℓ³ e¹⁰ ≤ k⁴`. -/
theorem K_bounds {n k : ℕ} (hn : 10000 ≤ n) (hKk : K n ≤ k) :
    20000 ≤ k ∧ n ≤ k ^ 2 ∧ 100 * log (n : ℝ) ≤ k ∧
      16 * n * log (n : ℝ) * exp 5 ≤ (k : ℝ) ^ 2 ∧
      8192 * n ^ 2 * log (n : ℝ) ^ 3 * exp 10 ≤ (k : ℝ) ^ 4 := by
  have hℓ : 4 ≤ log (n : ℝ) := four_le_log hn
  set ℓ := log (n : ℝ) with hℓdef
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy : 1 ≤ ℓ ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hy4 : (ℓ ^ (3 / 4 : ℝ)) ^ 4 = ℓ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  set y := ℓ ^ (3 / 4 : ℝ) with hydef
  have hsn : 100 ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hk0 : 200 * √(n : ℝ) * y ≤ k := by
    have h1 := Nat.le_ceil (200 * √(n : ℝ) * y)
    have h2 : (K n : ℝ) ≤ k := by exact_mod_cast hKk
    exact h1.trans h2
  have hsy : √(n : ℝ) ≤ √(n : ℝ) * y := le_mul_of_one_le_right (by positivity) hy
  have hk' : (20000 : ℝ) ≤ k := by linarith
  have hsk : √(n : ℝ) ≤ k := by linarith
  have hℓs : ℓ ≤ 2 * √(n : ℝ) := log_le_two_sqrt hn0.le
  refine ⟨by exact_mod_cast hk', ?_, by linarith, ?_, ?_⟩
  · have : (n : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← hsn2]; gcongr
    exact_mod_cast this
  · have e5 : exp 5 ≤ 149 := by have := exp_nat_le 5; norm_num at this; linarith
    have hy2 : ℓ ≤ y ^ 2 := by
      have h1 : ℓ ^ 2 ≤ (y ^ 2) ^ 2 := by
        rw [← pow_mul, hy4]; nlinarith [sq_nonneg ℓ]
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul'' hc hc (by positivity) (by positivity)]
    have h1 : (200 * √(n : ℝ) * y) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk0 2
    have h2 : (200 * √(n : ℝ) * y) ^ 2 = 40000 * n * y ^ 2 := by
      rw [mul_pow, mul_pow, hsn2]; ring
    have h3 := mul_le_mul_of_nonneg_left hy2 (show (0 : ℝ) ≤ 40000 * n by positivity)
    have h4 := mul_le_mul_of_nonneg_left e5 (show (0 : ℝ) ≤ 16 * n * ℓ by positivity)
    have h0 : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  · have e10 : exp 10 ≤ 22100 := by have := exp_nat_le 10; norm_num at this; linarith
    have h1 : (200 * √(n : ℝ) * y) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hk0 4
    have h2 : (200 * √(n : ℝ) * y) ^ 4 = 1600000000 * n ^ 2 * ℓ ^ 3 := by
      rw [mul_pow, mul_pow, hy4, show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, hsn2]; ring
    have h3 : 0 ≤ (n : ℝ) ^ 2 * ℓ ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left e10 (show (0 : ℝ) ≤ 8192 * n ^ 2 * ℓ ^ 3 by positivity)
    linarith

/-- `L = ⌊k / log n⌋` for `log n ≥ 4` and `k ≥ 2 log n`: `1 ≤ L`, `4L ≤ k`, `k/(2 log n) ≤ L`
and `L log n ≤ k`. -/
theorem Lp_bounds {n k : ℕ} (hℓ : 4 ≤ log (n : ℝ)) (hk : 2 * log (n : ℝ) ≤ k) :
    1 ≤ Lp n k ∧ 4 * Lp n k ≤ k ∧ (k : ℝ) / (2 * log n) ≤ Lp n k ∧
      (Lp n k : ℝ) * log n ≤ k := by
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  have hkℓ : 2 ≤ (k : ℝ) / ℓ := by rw [le_div_iff₀ hℓ0]; linarith
  have hL1 : (Lp n k : ℝ) ≤ k / ℓ := Nat.floor_le (by positivity)
  have hL2 : (k : ℝ) / ℓ - 1 < Lp n k := Nat.sub_one_lt_floor _
  have hk4ℓ : (k : ℝ) / ℓ ≤ k / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hℓ
  refine ⟨Nat.le_floor (by push_cast; linarith), ?_, ?_, by rwa [le_div_iff₀ hℓ0] at hL1⟩
  · have : ((4 * Lp n k : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  · rw [show (k : ℝ) / (2 * ℓ) = k / ℓ / 2 by field_simp]; linarith

/-- `T = ⌊e^{-5} k^{3/2}⌋` satisfies `T ≤ e^{-5} k √k ≤ T + 1`. -/
theorem Tp_bounds (k : ℕ) :
    (Tp k : ℝ) ≤ exp (-5) * (k * √k) ∧ exp (-5) * (k * √k) ≤ Tp k + 1 := by
  have hkk : (k : ℝ) ^ (3 / 2 : ℝ) = k * √k := rpow_three_halves _ (by positivity)
  unfold Tp
  rw [← hkk]
  exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

/-- `k/2 - 1/2 ≤ ⌊k/2⌋ ≤ k/2` in `ℝ`. -/
theorem half_bounds (k : ℕ) :
    (k : ℝ) / 2 - 1 / 2 ≤ ((k / 2 : ℕ) : ℝ) ∧ ((k / 2 : ℕ) : ℝ) ≤ k / 2 := by
  refine ⟨?_, Nat.cast_div_le⟩
  have h1 : k ≤ 2 * (k / 2) + 1 := by omega
  have h2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-- The case 2 term: if `2 k log n ≤ X²/k²` then `n^k e^{-X²/k²} ≤ 1/(2(n+1))` (`n ≥ 3`). -/
theorem case2_term (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (X : ℝ)
    (hX : 2 * k * log (n : ℝ) ≤ X ^ 2 / k ^ 2) :
    (n : ℝ) ^ k * exp (-X ^ 2 / k ^ 2) ≤ 1 / (2 * (n + 1)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ℓ := log (n : ℝ)
  set P := (n : ℝ) ^ k with hPdef
  have hP : exp (k * ℓ) = P := by rw [Real.exp_nat_mul, Real.exp_log hn0]
  have hEP : exp (-(2 * k * ℓ)) * P ^ 2 = 1 := by
    rw [← hP, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  have hPn : (n : ℝ) ^ 2 ≤ P := pow_le_pow_right₀ (by linarith) hk
  have h1 : exp (-X ^ 2 / k ^ 2) ≤ exp (-(2 * k * ℓ)) := by
    rw [exp_le_exp, neg_div, neg_le_neg_iff]; exact hX
  have hP0 : 0 ≤ P := by positivity
  have h2 : P * exp (-X ^ 2 / k ^ 2) ≤ P * exp (-(2 * k * ℓ)) := by gcongr
  refine h2.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h3 : 0 ≤ P * exp (-(2 * k * ℓ)) := by positivity
  have hP2 : 2 * ((n : ℝ) + 1) ≤ P := by nlinarith
  calc P * exp (-(2 * k * ℓ)) * (2 * (n + 1)) ≤ P * exp (-(2 * k * ℓ)) * P :=
        mul_le_mul_of_nonneg_left hP2 h3
    _ = 1 := by rw [← hEP]; ring

/-- Pointwise form of `arith` for one `n ≥ 10000` and one `k ∈ [K n, n]`. -/
theorem arith_at {n k : ℕ} (hn : 10000 ≤ n) (hKk : K n ≤ k) :
    1 ≤ Lp n k ∧ 4 * Lp n k ≤ k ∧
    ((k / 2 : ℕ) : ℝ) / 2 ≤ ((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) ∧
    n ^ (2 * Lp n k) * (Tp k).choose (k - 2 * Lp n k) * ((k + 1) * √((2 * exp 1 / k) ^ k)) +
        n ^ k * exp (-(((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) -
          ((k / 2 : ℕ) : ℝ) / 2) ^ 2 / k ^ 2) ≤ 1 / (n + 1) := by
  have hℓ : 4 ≤ log (n : ℝ) := four_le_log hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hk20, hnk, hkℓ, hk2, hk4⟩ := K_bounds hn hKk
  obtain ⟨hL1, h4L, hLge, hLl⟩ := Lp_bounds hℓ (by linarith)
  obtain ⟨hT1, hT2⟩ := Tp_bounds k
  obtain ⟨hh2, hh1⟩ := half_bounds k
  have hk' : (20000 : ℝ) ≤ k := by exact_mod_cast hk20
  obtain ⟨hM, hX⟩ := case2_real n (log n) k (k / 2 : ℕ) (Lp n k) (Tp k) hn0 (by linarith)
    (by linarith) hh2 hh1 hLge hT2 hk2 hk4
  refine ⟨hL1, h4L, hM, ?_⟩
  have hA := case1_bound n k (Lp n k) (Tp k) (by omega) hk20 hnk h4L hLl hT1
  have hB := case2_term n k (by omega) (by omega) _ hX
  calc _ ≤ (1 : ℝ) / (2 * (n + 1)) + 1 / (2 * (n + 1)) := add_le_add hA hB
    _ = 1 / (n + 1) := by field_simp; ring

theorem arith : ∀ᶠ n : ℕ in atTop, ∀ k, K n ≤ k → k ≤ n →
    1 ≤ Lp n k ∧ 4 * Lp n k ≤ k ∧
    ((k / 2 : ℕ) : ℝ) / 2 ≤ ((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) ∧
    n ^ (2 * Lp n k) * (Tp k).choose (k - 2 * Lp n k) * ((k + 1) * √((2 * exp 1 / k) ^ k)) +
        n ^ k * exp (-(((k / 2 : ℕ) - 1 : ℝ) * Lp n k * (Tp k + 1) / (4 * n) -
          ((k / 2 : ℕ) : ℝ) / 2) ^ 2 / k ^ 2) ≤ 1 / (n + 1) := by
  filter_upwards [eventually_ge_atTop 10000] with n hn k hKk _
  exact arith_at hn hKk

theorem K_le : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ 400 * √n * log n ^ (3 / 4 : ℝ) := by
  filter_upwards [eventually_ge_atTop 10000] with n hn
  have hℓ := four_le_log hn
  have hy : 1 ≤ log (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 200 * √(n : ℝ) * log n ^ (3 / 4 : ℝ) by positivity)
  have h2 : 1 ≤ √(n : ℝ) * log n ^ (3 / 4 : ℝ) := one_le_mul_of_one_le_of_one_le hs hy
  unfold K
  nlinarith

/-! ## 10. Assembly -/

/-- `K n ≥ 1` for `n ≥ 2`. -/
theorem one_le_K {n : ℕ} (hn : 2 ≤ n) : 1 ≤ K n := by
  have h1 : (0 : ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have h2 : (0 : ℝ) < log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have : (0 : ℝ) < 200 * √n * log n ^ (3 / 4 : ℝ) := by positivity
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'

/-- For large `n` some `n`-vertex graph has no regular induced subgraph on `≥ K n` vertices. -/
theorem exists_good_graph : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    ∀ U : Finset (Fin n), (∃ d, ∀ v ∈ U, #{w ∈ U | G.Adj v w} = d) → #U < K n := by
  filter_upwards [arith, eventually_ge_atTop 2] with n hA hn
  have hμ := isProb_mu n
  have hK := one_le_K hn
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hP : prob (mu n) (fun ω => ∃ k ∈ Icc (K n) n, ∃ U : Finset (Fin n), #U = k ∧ RegularIn ω U)
      < 1 := by
    calc _ ≤ ∑ k ∈ Icc (K n) n, prob (mu n) (fun ω => ∃ U : Finset (Fin n), #U = k ∧ RegularIn ω U) :=
          prob_exists_le hμ _ _
      _ ≤ ∑ k ∈ Icc (K n) n, (1 : ℝ) / (n + 1) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
          obtain ⟨hL, hLk, hM, hB⟩ := hA k hk1 hk2
          exact (prob_exists_regular_le n k _ _ hL hLk hM).trans hB
      _ = (n + 1 - K n : ℕ) * (1 / (n + 1)) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ n * (1 / (n + 1)) := by
          gcongr
          exact_mod_cast (by omega : n + 1 - K n ≤ n)
      _ < 1 := by rw [mul_one_div, div_lt_one hn0]; linarith
  obtain ⟨ω, hω⟩ := exists_not_of_prob_lt_one hμ _ hP
  refine ⟨graphOf ω, fun U hU => ?_⟩
  by_contra hlt
  have hle : #U ≤ n := by simpa using card_le_univ U
  exact hω ⟨#U, mem_Icc.mpr ⟨by omega, hle⟩, U, rfl, hU⟩

/-- The degree of `v` in an induced subgraph `S` counts the `G`-neighbours of `v` in `S.verts`. -/
theorem degree_induced {n : ℕ} {G : SimpleGraph (Fin n)} (S : G.Subgraph) (hS : S.IsInduced)
    {v : Fin n} (hv : v ∈ S.verts) [Fintype (S.neighborSet v)] :
    S.degree v = #{w ∈ S.verts.toFinset | G.Adj v w} := by
  rw [← SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree]
  congr 1
  ext w
  simp only [Set.mem_toFinset, SimpleGraph.Subgraph.mem_neighborSet, mem_filter]
  exact ⟨fun h => ⟨S.edge_vert h.symm, S.adj_sub h⟩, fun h => hS hv h.1 h.2⟩

theorem F_le : ∀ᶠ n : ℕ in atTop, Erdos82.F n ≤ K n := by
  filter_upwards [exists_good_graph] with n ⟨G, hG⟩
  unfold Erdos82.F
  refine csSup_le' fun k hk => ?_
  obtain ⟨S, ⟨hind, d, hreg⟩, hkS⟩ := hk G
  have hU := hG S.verts.toFinset ⟨d, fun v hv => by
    rw [Set.mem_toFinset] at hv
    have h := hreg.degree_eq ⟨v, hv⟩
    rw [SimpleGraph.Subgraph.coe_degree] at h
    rw [← degree_induced S hind hv]
    convert h⟩
  rw [Set.ncard_eq_toFinset_card'] at hkS
  omega

theorem F_upper_bound :
    (fun n => (Erdos82.F n : ℝ)) =O[atTop] (fun n => √n * (log n) ^ (3 / 4 : ℝ)) := by
  refine IsBigO.of_bound 400 ?_
  filter_upwards [F_le, K_le, eventually_ge_atTop 1] with n hF hK hn
  have hl : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have : (Erdos82.F n : ℝ) ≤ K n := by exact_mod_cast hF
  linarith [show 400 * √(n : ℝ) * log n ^ (3 / 4 : ℝ) = 400 * (√n * log n ^ (3 / 4 : ℝ)) by ring]

theorem matches_upstream :
    type_of% @F_upper_bound = type_of% @Erdos82.erdos_82.variants.F_upper_bound := by
  rfl

end Erdos82Upper
