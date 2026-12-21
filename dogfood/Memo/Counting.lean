/-
Memo entries on counting and averages (Aquifer dogfooding, 2026-12).
From the proof of Erdős 168 `variants.limit_exists` (dogfood/Erdos168Limit.lean), and the second
moment and lattice-point entries from Erdős 80 `parts.i` (dogfood/Erdos80Books.lean), and the
averaging and mapped-out entries from Erdős 81 for split graphs (dogfood/Erdos81Split.lean),
and the trace entries from Erdős 83 `variants.extremal` (dogfood/Erdos83Extremal.lean),
and the triple-sum counting entry from Erdős 156 `variants.ruzsa_upper_bound`
(dogfood/Erdos156Ruzsa.lean).
Apache-2.0.
-/
import Mathlib

open Filter Topology Finset

namespace AquiferMemo

section General
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

open Classical in
/-- **Maximum over independent blocks.** If a property of finite sets holds exactly when it holds
on every block `{x | f x = i}` (and holds for `∅`), then the largest size of a subset of `U` with
the property is the sum over the blocks of the largest sizes inside each block. Use it to compute
the extremal size of a set avoiding a pattern that never mixes two blocks. -/
theorem sup_card_eq_sum_fiber (P : Finset α → Prop) (f : α → ι) (U : Finset α)
    (hP : ∀ S, P S ↔ ∀ i, P (S.filter (f · = i))) (h0 : P ∅) :
    (U.powerset.filter P).sup card =
      ∑ i ∈ U.image f, ((U.filter (f · = i)).powerset.filter P).sup card := by
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    rw [card_eq_sum_card_fiberwise (f := f) (t := U.image f)
      (fun x hx => mem_image_of_mem f (hS.1 hx))]
    refine sum_le_sum fun i _ => le_sup (f := card) ?_
    rw [mem_filter, mem_powerset]
    exact ⟨fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hS.1 hx.1, hx.2⟩, (hP S).1 hS.2 i⟩
  · have hne : ∀ i, (((U.filter (f · = i)).powerset.filter P)).Nonempty := fun i =>
      ⟨∅, by simp [h0]⟩
    choose T hT hTeq using fun i => exists_mem_eq_sup _ (hne i) card
    have hTsub : ∀ i, T i ⊆ U.filter (f · = i) := fun i => (mem_powerset.1 (mem_filter.1 (hT i)).1)
    have hfib : ∀ i, ∀ x ∈ T i, f x = i := fun i x hx => (mem_filter.1 (hTsub i hx)).2
    set S := (U.image f).biUnion T with hS
    have hdisj : (↑(U.image f) : Set ι).PairwiseDisjoint T := by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun x hxi hxj => hij ?_
      rw [← hfib i x hxi, hfib j x hxj]
    have hcard : S.card = ∑ i ∈ U.image f, (T i).card := card_biUnion hdisj
    have hSfilter : ∀ j, S.filter (f · = j) = if j ∈ U.image f then T j else ∅ := by
      intro j
      ext x
      simp only [hS, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨i, hi, hx⟩, rfl⟩
        obtain rfl := hfib i x hx
        simp [hi, hx]
      · intro hx
        split_ifs at hx with hj
        · exact ⟨⟨j, hj, hx⟩, hfib j x hx⟩
        · simp at hx
    have hPS : P S := by
      rw [hP]
      intro j
      rw [hSfilter]
      split_ifs
      · exact (mem_filter.1 (hT j)).2
      · exact h0
    have hSU : S ⊆ U := by
      intro x hx
      obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
      exact (mem_filter.1 (hTsub i hx)).1
    calc ∑ i ∈ U.image f, ((U.filter (f · = i)).powerset.filter P).sup card
        = S.card := by rw [hcard]; exact sum_congr rfl fun i _ => hTeq i
      _ ≤ _ := le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hSU, hPS⟩)

open Classical in
/-- The largest size of a subset with a property is unchanged by an injective relabelling that
preserves the property. -/
theorem sup_card_image (P : Finset α → Prop) (g : α → α) (hg : Function.Injective g)
    (hP : ∀ S, P (S.image g) ↔ P S) (V : Finset α) :
    ((V.image g).powerset.filter P).sup card = (V.powerset.filter P).sup card := by
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    have hSV : S = (V.filter fun x => g x ∈ S).image g := by
      ext y
      simp only [mem_image, mem_filter]
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS.1 hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        exact hx
    have hP' : P (V.filter fun x => g x ∈ S) := by rw [← hP, ← hSV]; exact hS.2
    rw [hSV, card_image_of_injective _ hg]
    exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hP'⟩)
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    rw [← card_image_of_injective S hg]
    exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (image_subset_image hS.1),
      (hP S).2 hS.2⟩)

end General

/-- Numbers up to `y` coprime to `n`: between `φ n · ⌊y / n⌋` and `φ n · (⌊y / n⌋ + 1)`.
Use it for the density `φ(n)/n` of integers coprime to `n`. -/
theorem card_coprime_Icc_bounds (n y : ℕ) (hn : 0 < n) :
    n.totient * (y / n) ≤ ((Icc 1 y).filter (Nat.Coprime n)).card ∧
      ((Icc 1 y).filter (Nat.Coprime n)).card ≤ n.totient * (y / n + 1) := by
  have hq : ∀ q, ((Ico 1 (1 + q * n)).filter (Nat.Coprime n)).card = n.totient * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 1 + (q + 1) * n = 1 + q * n + n by ring,
        ← Ico_union_Ico_eq_Ico (show 1 ≤ 1 + q * n by omega) (show 1 + q * n ≤ 1 + q * n + n by omega),
        filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
        ih, Nat.filter_coprime_Ico_eq_totient]
      ring
  have hmono : ∀ a b, a ≤ b → ((Ico 1 a).filter (Nat.Coprime n)).card ≤
      ((Ico 1 b).filter (Nat.Coprime n)).card := fun a b hab =>
    card_le_card (filter_subset_filter _ (Ico_subset_Ico_right hab))
  have hIcc : Icc 1 y = Ico 1 (y + 1) := rfl
  rw [hIcc]
  constructor
  · rw [← hq]
    exact hmono _ _ (by have := Nat.div_mul_le_self y n; omega)
  · rw [← hq]
    exact hmono _ _ (by have := Nat.lt_div_mul_add hn (a := y); nlinarith)

/-- **Averages of a Dirichlet convolution with a counting function.** If `c y / y → κ`,
`c y ≤ C y` and `Σ |a t| / t < ∞`, then `(1/N) Σ_{t ≤ N} a t · c ⌊N/t⌋ → κ Σ a t / t`.
Use it for the density of a set built multiplicatively from a sparse set and a set of known
density (dominated convergence for series, Tannery). -/
theorem tendsto_sum_mul_count_div (a : ℕ → ℝ) (c : ℕ → ℕ) (κ C : ℝ)
    (ha : Summable fun t : ℕ => |a t| / t)
    (hc : Tendsto (fun y : ℕ => (c y : ℝ) / y) atTop (𝓝 κ)) (hcC : ∀ y, (c y : ℝ) ≤ C * y) :
    Tendsto (fun N : ℕ => (∑ t ∈ Icc 1 N, a t * c (N / t)) / (N : ℝ)) atTop
      (𝓝 (κ * ∑' t : ℕ, a t / t)) := by
  have hc0 : c 0 = 0 := by
    have h := hcC 0
    rw [Nat.cast_zero, mul_zero] at h
    exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
  set f : ℕ → ℕ → ℝ := fun N t => a t * c (N / t) / N with hf
  have hsum : (fun N : ℕ => (∑ t ∈ Icc 1 N, a t * c (N / t)) / (N : ℝ)) =
      fun N => ∑' t, f N t := by
    funext N
    rw [tsum_eq_sum (s := Icc 1 N)]
    · rw [sum_div]
    · intro t ht
      simp only [mem_Icc, not_and_or, not_le] at ht
      have : N / t = 0 := by
        rcases ht with h | h
        · simp [show t = 0 by omega]
        · exact Nat.div_eq_of_lt h
      simp [f, this, hc0]
  rw [hsum, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (bound := fun t => |C| * (|a t| / t))
    (ha.mul_left |C|) (fun t => ?_) ?_
  · rcases eq_or_ne t 0 with rfl | ht
    · simp [f, hc0]
    have ht' : (0 : ℝ) < t := by positivity
    have hdiv : Tendsto (fun N : ℕ => N / t) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b * t, fun N hN => (Nat.le_div_iff_mul_le (by omega)).2 hN⟩
    have h1 : Tendsto (fun N : ℕ => (c (N / t) : ℝ) / ((N / t : ℕ) : ℝ)) atTop (𝓝 κ) :=
      hc.comp hdiv
    have hz : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h2 : Tendsto (fun N : ℕ => ((N / t : ℕ) : ℝ) / N) atTop (𝓝 (1 / t)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hz)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have hlt : N < (N / t + 1) * t := by
          have := Nat.lt_div_mul_add (a := N) (show 0 < t by omega); nlinarith
        have hlt' : (N : ℝ) < (((N / t : ℕ) : ℝ) + 1) * t := by exact_mod_cast hlt
        rw [show (t : ℝ)⁻¹ - (N : ℝ)⁻¹ = (N - t) / (t * N) by field_simp,
          div_le_div_iff₀ (by positivity) hN']
        nlinarith
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have hle : ((N / t : ℕ) : ℝ) * t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
        rw [div_le_iff₀ hN', one_div, inv_mul_eq_div, le_div_iff₀ ht']
        exact hle
    have := (h1.mul h2).const_mul (a t)
    convert this.congr' ?_ using 2
    · ring
    · filter_upwards [eventually_ge_atTop t] with N hN
      have hq : ((N / t : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ N / t := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        exact_mod_cast (by omega : N / t ≠ 0)
      simp only [f]
      field_simp
  · filter_upwards with N t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [f, hc0]
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [f, Nat.cast_zero, div_zero, norm_zero]; positivity
    have ht' : (0 : ℝ) < t := by positivity
    have hN' : (0 : ℝ) < N := by positivity
    have hq : ((N / t : ℕ) : ℝ) * t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
    have key : (c (N / t) : ℝ) * t ≤ |C| * N := by
      calc (c (N / t) : ℝ) * t ≤ C * ((N / t : ℕ) : ℝ) * t := by gcongr; exact hcC _
        _ ≤ |C| * ((N / t : ℕ) : ℝ) * t := by gcongr; exact le_abs_self C
        _ = |C| * (((N / t : ℕ) : ℝ) * t) := by ring
        _ ≤ |C| * N := by gcongr
    simp only [f, Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast]
    rw [div_le_iff₀ hN', mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ ht']
    calc |a t| * (c (N / t) : ℝ) * t = |a t| * ((c (N / t) : ℝ) * t) := by ring
      _ ≤ |a t| * (|C| * N) := by gcongr
      _ = |C| * |a t| * N := by ring

/-- **Discrete intermediate values.** A sequence of naturals moving by at most one per step takes
every value between `g 0` and `g n` at some `t ≤ n`. -/
lemma exists_eq_of_step_le_one (g : ℕ → ℕ) (hg : ∀ t, g (t + 1) ≤ g t + 1 ∧ g t ≤ g (t + 1) + 1)
    (n v : ℕ) (h : (g 0 ≤ v ∧ v ≤ g n) ∨ (g n ≤ v ∧ v ≤ g 0)) : ∃ t ≤ n, g t = v := by
  induction n with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    have := hg n
    by_cases hv : (g 0 ≤ v ∧ v ≤ g n) ∨ (g n ≤ v ∧ v ≤ g 0)
    · obtain ⟨t, ht, e⟩ := ih hv; exact ⟨t, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by omega⟩

/-- **Counting by the Chinese remainder theorem.** For coprime `m`, `n`, counting `k < m n` by a
condition on `(k % m, k % n)` is counting pairs `(a, b)` with `a < m`, `b < n`. -/
theorem card_range_mul_filter_mod {m n : ℕ} (hmn : m.Coprime n) (F : ℕ → ℕ → Prop)
    [DecidableRel F] :
    #{k ∈ range (m * n) | F (k % m) (k % n)} = ∑ b ∈ range n, #{a ∈ range m | F a b} := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set f : ℕ → ℕ × ℕ := fun k => (k % m, k % n) with hf
  have hinj : Set.InjOn f (range (m * n)) := by
    intro k hk k' hk' h
    simp only [hf, Prod.mk.injEq] at h
    have := (Nat.modEq_and_modEq_iff_modEq_mul hmn).1 ⟨h.1, h.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt this (mem_range.1 hk) (mem_range.1 hk')
  have himg : (range (m * n)).image f = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨k, -, rfl⟩ := mem_image.1 hq
      simp [hf, Nat.mod_lt _ hm, Nat.mod_lt _ hn]
    · rw [card_image_of_injOn hinj, card_product, card_range, card_range, card_range]
  rw [card_filter, ← sum_image (f := fun q : ℕ × ℕ => if F q.1 q.2 then 1 else 0)
    (fun x hx y hy h => hinj hx hy h), himg, sum_product_right]
  simp only [card_filter]

/-- **Integrating out one coordinate.** A sum over `ι → Ω` of (a function of the `i`-th
coordinate) times (a function of the other coordinates) is the product of the two sums. Use it
for moments of sums of independent uniform coordinates on a finite power. -/
theorem sum_pi_eval_mul {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (i : ι)
    (g : Ω → ℤ) (h : ({j // j ≠ i} → Ω) → ℤ) :
    ∑ p : ι → Ω, g (p i) * h (fun j => p j) = (∑ x, g x) * ∑ q, h q := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.funSplitAt i Ω) _ _ (fun p => rfl)

/-- **Second moment of a sum of independent copies.** For a centred `f : Ω → ℤ` (`∑ f = 0`),
`∑_{p : Fin d → Ω} (∑_i f (p i))² = d |Ω|^(d-1) ∑ f²`: the variance of a sum of `d` independent
uniform copies, without probability. Use it with Chebyshev to show that most points of a
power `Ω^d` have a sum near its mean (concentration by counting). -/
theorem sum_sq_sum_eq {Ω : Type*} [Fintype Ω] (d : ℕ) (f : Ω → ℤ) (hf : ∑ x, f x = 0) :
    ∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = d * Fintype.card Ω ^ (d - 1) * ∑ x, f x ^ 2 := by
  have hdiag : ∀ i : Fin d, ∑ p : Fin d → Ω, f (p i) * f (p i) =
      Fintype.card Ω ^ (d - 1) * ∑ x, f x ^ 2 := by
    intro i
    have := sum_pi_eval_mul i (fun x => f x * f x) (fun _ => (1 : ℤ))
    simp only [mul_one] at this
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp [sq, mul_comm]
  have hoff : ∀ i j : Fin d, j ≠ i → ∑ p : Fin d → Ω, f (p i) * f (p j) = 0 := by
    intro i j hji
    rw [sum_pi_eval_mul i f (fun q => f (q ⟨j, hji⟩)), hf, zero_mul]
  calc ∑ p : Fin d → Ω, (∑ i, f (p i)) ^ 2 = ∑ p : Fin d → Ω, ∑ i, ∑ j, f (p i) * f (p j) := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ p : Fin d → Ω, f (p i) * f (p j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ p : Fin d → Ω, f (p i) * f (p i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => hoff i j hji) (by simp)]
    _ = _ := by simp [hdiag]; ring

/-- `∑_{|k| ≤ M} 2 ^ (-|k|) = 3 - 2 · 2 ^ (-M)`: the two-sided geometric sum over a symmetric
integer interval. -/
theorem sum_Icc_half_pow_natAbs (M : ℕ) :
    ∑ k ∈ Icc (-(M : ℤ)) M, (1 / 2 : ℝ) ^ k.natAbs = 3 - 2 * (1 / 2) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert ((M : ℤ) + 1) (Icc (-(M : ℤ)) M)) := by
      ext k; simp only [mem_Icc, mem_insert]; push_cast; omega
    have h1 : (-((M : ℤ) + 1)).natAbs = M + 1 := by omega
    have h2 : ((M : ℤ) + 1).natAbs = M + 1 := by omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, h1, h2, pow_succ]
    ring

/-- **Lattice points in a ball.** Integer vectors in the box `[-M, M]^d` with `∑ w_i² ≤ R` number
at most `2^R 3^d` (generating function `∑ 2^(-k²) ≤ 3` per coordinate). A crude count of
integer points of small Euclidean norm, independent of `M`. -/
theorem card_lattice_le (d M R : ℕ) :
    #{w ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M) | ∑ i, w i ^ 2 ≤ (R : ℤ)} ≤
      2 ^ R * 3 ^ d := by
  classical
  set box := Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M)
  let g : ℤ → ℝ := fun k => (1 / 2 : ℝ) ^ (k.natAbs ^ 2)
  have hnsq : ∀ w : Fin d → ℤ, ∑ i, w i ^ 2 = ((∑ i, (w i).natAbs ^ 2 : ℕ) : ℤ) := by
    intro w; simp
  have h1 : ∀ w ∈ box.filter (fun w => ∑ i, w i ^ 2 ≤ (R : ℤ)),
      (1 : ℝ) ≤ 2 ^ R * ∏ i, g (w i) := by
    intro w hw
    have hle : ∑ i, (w i).natAbs ^ 2 ≤ R := by
      have := (mem_filter.1 hw).2; rw [hnsq] at this; exact_mod_cast this
    simp only [g, Finset.prod_pow_eq_pow_sum]
    calc (1 : ℝ) = 2 ^ R * (1 / 2) ^ R := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ R * (1 / 2) ^ (∑ i, (w i).natAbs ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
          (by positivity)
  have h2 : ∑ k ∈ Icc (-(M : ℤ)) M, g k ≤ 3 := by
    calc ∑ k ∈ Icc (-(M : ℤ)) M, g k ≤ ∑ k ∈ Icc (-(M : ℤ)) M, (1 / 2 : ℝ) ^ k.natAbs := by
          refine sum_le_sum fun k _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          exact Nat.le_self_pow two_ne_zero _
      _ ≤ 3 := by rw [sum_Icc_half_pow_natAbs]; have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
                  linarith
  have : (#(box.filter (fun w => ∑ i, w i ^ 2 ≤ (R : ℤ))) : ℝ) ≤ 2 ^ R * 3 ^ d := by
    calc (#(box.filter (fun w => ∑ i, w i ^ 2 ≤ (R : ℤ))) : ℝ)
          = ∑ w ∈ box.filter (fun w => ∑ i, w i ^ 2 ≤ (R : ℤ)), 1 := by simp
      _ ≤ ∑ w ∈ box.filter (fun w => ∑ i, w i ^ 2 ≤ (R : ℤ)), 2 ^ R * ∏ i, g (w i) :=
          sum_le_sum h1
      _ ≤ ∑ w ∈ box, 2 ^ R * ∏ i, g (w i) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 ^ R * ∏ _i : Fin d, ∑ k ∈ Icc (-(M : ℤ)) M, g k := by
          rw [← mul_sum, Finset.prod_univ_sum]
      _ ≤ 2 ^ R * ∏ _i : Fin d, (3 : ℝ) := by
          gcongr with i
      _ = 2 ^ R * 3 ^ d := by simp
  exact_mod_cast this

/-- **Points mapped out of a subset.** If `f` is injective on `N` and maps `N` into `s`, then at
most `#(s \ N)` points of `N` are sent outside `N`. Use it to count, for an involution or a
matching of `s`, the points of `N ⊆ s` whose partner lies outside `N` (so at least
`2 #N - #s` points of `N` are paired inside `N`). -/
theorem card_filter_map_not_mem_le {α : Type*} [DecidableEq α] (s N : Finset α) (f : α → α)
    (hf : Set.InjOn f N) (hfs : ∀ a ∈ N, f a ∈ s) : #{a ∈ N | f a ∉ N} ≤ #(s \ N) := by
  rw [← card_image_of_injOn (hf.mono (fun a ha => (mem_filter.1 ha).1))]
  apply card_le_card
  intro x hx
  simp only [mem_image, mem_filter] at hx
  obtain ⟨a, ⟨haN, hfa⟩, rfl⟩ := hx
  exact mem_sdiff.2 ⟨hfs a haN, hfa⟩

/-- **A minimum-weight point.** In a nonempty finite set `J` with weights `w : α → ℕ`, some
`x ∈ J` has the rest of `J` weighing at least `(#J - 1) · w x` (take `x` of minimum weight). Use
it to drop one point from a set while keeping at least the average weight. -/
theorem exists_erase_avg {α : Type*} [DecidableEq α] (J : Finset α) (w : α → ℕ)
    (hJ : J.Nonempty) : ∃ x ∈ J, (#J - 1) * w x ≤ ∑ y ∈ J.erase x, w y := by
  obtain ⟨x, hx, hmin⟩ := J.exists_min_image w hJ
  refine ⟨x, hx, ?_⟩
  have := Finset.card_nsmul_le_sum (J.erase x) w (w x)
    (fun y hy => hmin y (Finset.mem_of_mem_erase hy))
  rwa [card_erase_of_mem hx, smul_eq_mul] at this

/-- **A subset of given size with at least its share of the weight (averaging).** For weights
`w : α → ℕ` on a finite set `s` and `j ≤ #s`, some `J ⊆ s` with `#J = j` has
`∑_J w ≥ (j / #s) ∑_s w`, i.e. `j · ∑_s w ≤ #s · ∑_J w`. Use it to pick `j` heavy vertices,
elements or classes (e.g. the `j` vertices of largest degree carry at least `j/n` of the total). -/
theorem exists_subset_avg {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℕ) (j : ℕ)
    (hj : j ≤ #s) : ∃ J ⊆ s, #J = j ∧ j * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ J, w x := by
  -- downward from `J = s`, dropping a minimum-weight point each time
  suffices h : ∀ i ≤ #s, ∃ J ⊆ s, #J = #s - i ∧ (#s - i) * ∑ x ∈ s, w x ≤ #s * ∑ x ∈ J, w x by
    obtain ⟨J, hJs, hJ, h⟩ := h (#s - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at hJ h
    exact ⟨J, hJs, hJ, h⟩
  intro i
  induction i with
  | zero => exact fun _ => ⟨s, subset_refl _, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨J, hJs, hJ, hle⟩ := ih (by omega)
    obtain ⟨x, hx, hxw⟩ := exists_erase_avg J w (card_pos.mp (by omega))
    refine ⟨J.erase x, (erase_subset _ _).trans hJs, by rw [card_erase_of_mem hx]; omega, ?_⟩
    have hsum := add_sum_erase J w hx
    set j := #s - (i + 1)
    have hj1 : #s - i = j + 1 := by omega
    rw [hJ, hj1, Nat.add_sub_cancel] at hxw
    rw [hj1] at hle
    -- `(j + 1) ∑_{J - x} ≥ j ∑_J`, so `(j + 1) j W ≤ j #s ∑_J ≤ (j + 1) #s ∑_{J - x}`
    have key : j * ∑ y ∈ J, w y ≤ (j + 1) * ∑ y ∈ J.erase x, w y := by
      rw [← hsum]; nlinarith
    have : (j + 1) * (j * ∑ x ∈ s, w x) ≤ (j + 1) * (#s * ∑ y ∈ J.erase x, w y) := by
      calc (j + 1) * (j * ∑ x ∈ s, w x) = j * ((j + 1) * ∑ x ∈ s, w x) := by ring
        _ ≤ j * (#s * ∑ y ∈ J, w y) := Nat.mul_le_mul_left _ hle
        _ = #s * (j * ∑ y ∈ J, w y) := by ring
        _ ≤ #s * ((j + 1) * ∑ y ∈ J.erase x, w y) := Nat.mul_le_mul_left _ key
        _ = (j + 1) * (#s * ∑ y ∈ J.erase x, w y) := by ring
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos j)

/-! ### Binomial coefficients (from Erdős 82 `variants.F_upper_bound`, dogfood/Erdos82Upper.lean) -/

/-- **Central binomial coefficient, squared.** `C(2n, n)² (2n+1) ≤ 16^n`, i.e.
`C(2n, n) ≤ 4^n / √(2n+1)`. Use it for the point probability of a fair binomial being
`O(1/√n)` without Stirling. -/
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

/-- **Middle binomial coefficient, squared.** `C(N, ⌊N/2⌋)² (N+1) ≤ 4^N` for every `N`, so every
point probability of `Bin(N, 1/2)` is at most `1/√(N+1)` (anti-concentration of a fair
binomial without Stirling). -/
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

/-- **`E[1/(X+1)]` for a fair binomial.** `∑_N C(m,N) / (2^m (N+1)) ≤ 2/(m+1)`, i.e. for
`X ~ Bin(m, 1/2)`, `E[1/(X+1)] ≤ 2/(m+1)` (from `(m+1) C(m,N) = (N+1) C(m+1,N+1)`). Use it to
average a bound `c/√(X+1)` or `1/(X+1)` over a random number of fair coins. -/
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

/-- **`C(T, m) ≤ (e T / m)^m`**, the standard upper bound on a binomial coefficient
(from `C(T,m) ≤ T^m/m!` and `m^m/m! ≤ e^m`). Use it to count `m`-subsets of a range of
size `T` in a union bound. -/
theorem choose_le_exp_mul_pow (T m : ℕ) (hm : 0 < m) :
    (T.choose m : ℝ) ≤ (Real.exp 1 * T / m) ^ m := by
  have h1 : (T.choose m : ℝ) ≤ (T : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m T
  have h2 := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  refine h1.trans ?_
  rw [div_le_iff₀ hf, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hf] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (T : ℝ) ^ m * (m : ℝ) ^ m ≤ T ^ m * (Real.exp m * m.factorial) := by gcongr
    _ = Real.exp m * T ^ m * m.factorial := by ring

/-! ### Traces of subsets on a fixed set (from Erdős 83 `variants.extremal`,
dogfood/Erdos83Extremal.lean) -/

/-- **Two traces on `s` overlap.** `#(A ∩ s) + #(B ∩ s) ≤ #s + #(A ∩ B ∩ s)`: inclusion-exclusion
inside `s`. Use it to show that two sets each meeting `s` in more than half of `s` share elements
(e.g. `#(A ∩ s), #(B ∩ s) ≥ m + 1` with `#s = 2m` give `#(A ∩ B) ≥ 2`, an intersecting family). -/
theorem card_inter_inter_ge {α : Type*} [DecidableEq α] (s A B : Finset α) :
    #(A ∩ s) + #(B ∩ s) ≤ #s + #(A ∩ B ∩ s) := by
  have h := card_union_add_card_inter (A ∩ s) (B ∩ s)
  have h1 : #((A ∩ s) ∪ (B ∩ s)) ≤ #s :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have h2 : (A ∩ s) ∩ (B ∩ s) = A ∩ B ∩ s := by
    ext x; simp only [mem_inter]; tauto
  rw [h2] at h
  omega

/-- **Trace of the complement.** `#(Aᶜ ∩ s) = #s - #(A ∩ s)` in a finite type. Use it with the
bijection `A ↦ Aᶜ` to swap the families "many elements in `s`" and "few elements in `s`". -/
theorem card_compl_inter {α : Type*} [Fintype α] [DecidableEq α] (s A : Finset α) :
    #(Aᶜ ∩ s) = #s - #(A ∩ s) := by
  have h1 : Aᶜ ∩ s = s \ A := by
    ext x; simp only [mem_inter, mem_compl, Finset.mem_sdiff]; tauto
  have h2 := card_sdiff_add_card_inter s A
  rw [h1, inter_comm A s]
  omega

/-- **Subsets with a prescribed trace size (Vandermonde term).** The number of `(i + j)`-subsets
of a finite type meeting `s` in exactly `i` elements is `C(#s, i) · C(#sᶜ, j)` (split `A` into
`A ∩ s` and `A \ s`). Use it to count the middle layer when sorting `k`-subsets by how many
elements they have in a fixed half. -/
theorem card_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (i j : ℕ) :
    #{A ∈ powersetCard (i + j) (univ : Finset α) | #(A ∩ s) = i} =
      (#s).choose i * (#sᶜ).choose j := by
  rw [← card_powersetCard i s, ← card_powersetCard j sᶜ, ← card_product]
  refine card_nbij' (fun A => (A ∩ s, A \ s)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hA
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    have h := card_sdiff_add_card_inter A s
    refine ⟨⟨inter_subset_right, hA.2⟩, ?_, by omega⟩
    intro x hx; simp only [Finset.mem_sdiff] at hx; simpa using hx.2
  · rintro ⟨X, Y⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hXs, hX⟩, hYs, hY⟩ := hp
    have hd : Disjoint X Y := by
      rw [disjoint_left]; intro x hx hy
      have := hYs hy; simp only [mem_compl] at this; exact this (hXs hx)
    have hi : (X ∪ Y) ∩ s = X := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxs⟩
        · exact hx
        · have := hYs hx; simp only [mem_compl] at this; exact absurd hxs this
      · intro hx; exact ⟨Or.inl hx, hXs hx⟩
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
    rw [card_union_of_disjoint hd, hi]
    omega
  · intro A _
    ext x; simp only [mem_union, mem_inter, Finset.mem_sdiff]; tauto
  · rintro ⟨X, Y⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨hXs, -⟩, hYs, -⟩ := hp
    have hY : ∀ x ∈ Y, x ∉ s := fun x hx => by simpa using hYs hx
    have hX : ∀ x ∈ X, x ∈ s := fun x hx => hXs hx
    simp only [Prod.mk.injEq]
    constructor
    · ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxs⟩
        · exact hx
        · exact absurd hxs (hY x hx)
      · intro hx; exact ⟨Or.inl hx, hX x hx⟩
    · ext x; simp only [Finset.mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxs⟩
        · exact absurd (hX x hx) hxs
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hY x hx⟩

/-! ### Prescribed traces, averaging, replacement (from Erdős 83 `variants.ahlswede_khachatrian`,
dogfood/Erdos83AK.lean) -/

/-- **Subsets with a prescribed trace.** In a finite type, the `k`-sets `C` with `C ∩ P = Y`
(for `Y ⊆ P`, `#Y ≤ k`) number `C(#Pᶜ, k - #Y)`: choose the rest of `C` outside `P`. -/
theorem card_trace_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {P Y : Finset α}
    (hY : Y ⊆ P) (hYk : #Y ≤ k) :
    #((powersetCard k (univ : Finset α)).filter fun C => C ∩ P = Y) = (#Pᶜ).choose (k - #Y) := by
  rw [← card_powersetCard]
  refine card_nbij' (fun C => C \ P) (fun Z => Y ∪ Z) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_coe, Finset.mem_filter, mem_powersetCard, subset_univ, true_and] at hC ⊢
    refine ⟨fun x hx => mem_compl.2 (Finset.mem_sdiff.1 hx).2, ?_⟩
    have := card_sdiff_add_card_inter C P
    rw [hC.2] at this
    omega
  · intro Z hZ
    simp only [mem_coe, Finset.mem_filter, mem_powersetCard, subset_univ, true_and] at hZ ⊢
    have hdisj : Disjoint Y Z := disjoint_left.2 fun x hx hxZ => mem_compl.1 (hZ.1 hxZ) (hY hx)
    refine ⟨by rw [card_union_of_disjoint hdisj, hZ.2]; omega, ?_⟩
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h' (mem_compl.1 (hZ.1 h))
    · intro h; exact ⟨Or.inl h, hY h⟩
  · intro C hC
    simp only [mem_coe, Finset.mem_filter, mem_powersetCard, subset_univ, true_and] at hC
    rw [← hC.2]
    ext x; simp only [mem_union, mem_inter, Finset.mem_sdiff]; tauto
  · intro Z hZ
    simp only [mem_coe, mem_powersetCard] at hZ
    ext x
    simp only [Finset.mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (hY h) h'
      · exact h
    · intro h; exact ⟨Or.inr h, mem_compl.1 (hZ.1 h)⟩

/-- **Subsets with a prescribed trace, upper bound.** In a finite type, the `k`-sets `C` with
`C ∩ P = Y` (for `Y ⊆ P`) number at most `C(#Pᶜ, k - #Y)` (none when `#Y > k`). -/
theorem card_trace_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {P Y : Finset α}
    (hY : Y ⊆ P) :
    #((powersetCard k (univ : Finset α)).filter fun C => C ∩ P = Y) ≤ (#Pᶜ).choose (k - #Y) := by
  by_cases hYk : #Y ≤ k
  · exact (card_trace_eq hY hYk).le
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    · ext C
      simp only [Finset.mem_filter, mem_powersetCard, subset_univ, true_and, notMem_empty,
        iff_false, not_and]
      intro hC hCY
      have := card_le_card (inter_subset_left (s₁ := C) (s₂ := P))
      rw [hCY] at this
      omega

/-- **A point missed by many sets (averaging).** For a nonempty `Q` and a family `D` of
`a`-subsets of `Q`, some `x ∈ Q` lies outside at least the share `(#Q - a) / #Q` of the members:
`#D (#Q - a) ≤ #Q · #{X ∈ D | x ∉ X}` (double count the pairs `x ∈ Q \ X`). -/
theorem exists_many_avoid {α : Type*} [DecidableEq α] {Q : Finset α} (hQ : Q.Nonempty)
    {D : Finset (Finset α)} {a : ℕ} (hD : ∀ X ∈ D, X ⊆ Q ∧ #X = a) :
    ∃ x ∈ Q, #D * (#Q - a) ≤ #Q * #(D.filter (x ∉ ·)) := by
  have hsum : ∑ x ∈ Q, #(D.filter (x ∉ ·)) = #D * (#Q - a) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := D)
      (fun x X => x ∉ X)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, sum_const_nat]
    intro X hX
    rw [← sdiff_eq_filter, card_sdiff_of_subset (hD X hX).1, (hD X hX).2]
  obtain ⟨x, hx, h⟩ := exists_le_of_sum_le hQ (f := fun _ => #D * (#Q - a))
    (g := fun x => #Q * #(D.filter (x ∉ ·))) (by rw [sum_const, ← mul_sum, hsum, smul_eq_mul])
  exact ⟨x, hx, h⟩

/-- **Replacing part of a largest family.** If `𝒜` is a largest family with property `Q`
(`Q ℬ → #ℬ ≤ #𝒜`), and removing `ℛ` from `𝒜` and adding `𝒩` (disjoint from `𝒜`) keeps `Q`,
then `#𝒩 ≤ #ℛ`. The exchange step of extremal arguments (e.g. Ahlswede–Khachatrian). -/
theorem card_le_of_replace {β : Type*} [DecidableEq β] {Q : Finset β → Prop}
    {𝒜 ℛ 𝒩 : Finset β} (hmax : ∀ ℬ, Q ℬ → #ℬ ≤ #𝒜) (hdisj : Disjoint 𝒜 𝒩)
    (hQ : Q ((𝒜 \ ℛ) ∪ 𝒩)) : #𝒩 ≤ #ℛ := by
  have h1 := hmax _ hQ
  rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset hdisj)] at h1
  have h2 := card_sdiff_add_card_inter 𝒜 ℛ
  have h3 := card_le_card (inter_subset_right (s₁ := 𝒜) (s₂ := ℛ))
  omega

/-- **Counting triples `(u, v, w) ∈ (Fin L)³` with `u + v - w = q`.** For `L ≥ 12` and any integer
`q` with `-1 ≤ q ≤ L + 1`, at least `L² / 25` triples `(u, v, w) ∈ (Fin L)³` satisfy
`(u : ℤ) + v - w = q` (proved via three explicit `⌊L / 4⌋ × ⌊L / 4⌋` rectangles). Use it in
probabilistic or averaging lift arguments where independent coordinates in `{0, …, L - 1}` must hit
a target carry `q ∈ [-1, L + 1]`. -/
lemma card_triple_sub_eq_ge {L : ℕ} (hL : 12 ≤ L) {q : ℤ} (hq1 : -1 ≤ q) (hq2 : q ≤ (L : ℤ) + 1) :
    L ^ 2 ≤ 25 * ((Finset.univ : Finset (Fin L × Fin L × Fin L)).filter fun t =>
      (t.1.val : ℤ) + (t.2.1.val : ℤ) - (t.2.2.val : ℤ) = q).card := by
  let h : ℕ := L / 4
  have hh3 : 3 ≤ h := by omega
  have h4h_le : 4 * h ≤ L := by omega
  have hL_le : L ≤ 4 * h + 3 := by omega
  have hL_le5h : L ≤ 5 * h := by omega
  have hsq : L ^ 2 ≤ 25 * h ^ 2 := by nlinarith
  let T : Finset (Fin L × Fin L × Fin L) :=
    (Finset.univ : Finset (Fin L × Fin L × Fin L)).filter fun t =>
      (t.1.val : ℤ) + (t.2.1.val : ℤ) - (t.2.2.val : ℤ) = q
  have hrect : ∀ a b : ℕ,
      a + h ≤ L → b + h ≤ L →
      (∀ i j : ℕ, i < h → j < h →
        0 ≤ ((i + a : ℕ) : ℤ) + ((j + b : ℕ) : ℤ) - q ∧
        ((i + a : ℕ) : ℤ) + ((j + b : ℕ) : ℤ) - q < (L : ℤ)) →
      h ^ 2 ≤ T.card := by
    intro a b ha hb hbounds
    let f : Fin h × Fin h → Fin L × Fin L × Fin L := fun p =>
      (⟨p.1.val + a, by omega⟩,
       ⟨p.2.val + b, by omega⟩,
       ⟨(((p.1.val + a : ℕ) : ℤ) + ((p.2.val + b : ℕ) : ℤ) - q).toNat, by
          have hb' := hbounds p.1.val p.2.val p.1.isLt p.2.isLt
          omega⟩)
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have h1 : p₁.1.val + a = p₂.1.val + a := congrArg (fun t => t.1.val) heq
      have h2 : p₁.2.val + b = p₂.2.val + b := congrArg (fun t => t.2.1.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hf_sub : (Finset.univ : Finset (Fin h × Fin h)).image f ⊆ T := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hb' := hbounds p.1.val p.2.val p.1.isLt p.2.isLt
      omega
    calc h ^ 2
        = ((Finset.univ : Finset (Fin h × Fin h)).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, sq]
      _ ≤ T.card := Finset.card_le_card hf_sub
  have hh2_le : h ^ 2 ≤ T.card := by
    by_cases hq_c1 : q ≤ 2 * (h : ℤ)
    · exact hrect h h (by omega) (by omega) (fun i j hi hj => by omega)
    · by_cases hq_c2 : q ≤ 4 * (h : ℤ)
      · exact hrect (2 * h) (2 * h) (by omega) (by omega) (fun i j hi hj => by omega)
      · exact hrect (L - h - 1) (L - h) (by omega) (by omega) (fun i j hi hj => by omega)
  exact le_trans hsq (Nat.mul_le_mul_left 25 hh2_le)

/-- **Asymptotic `liminf` comparison to zero.** If `f : α → ℝ` is eventually nonnegative and
eventually bounded above by `g + h`, where `g` is cobounded under `≥` (`IsCoboundedUnder (· ≥ ·) l g`)
with `liminf g l = 0` and `h → 0`, then `liminf f l = 0`. Use it to transfer `liminf g = 0`
across a small error `h → 0` (for example, changing interval endpoints or adding `O(1)` boundary
elements before dividing by `√N`). -/
theorem liminf_eq_zero_of_nonneg_of_le_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {f g h : α → ℝ}
    (hf0 : ∀ᶠ x in l, 0 ≤ f x)
    (hfg : ∀ᶠ x in l, f x ≤ g x + h x)
    (hg_cob : Filter.IsCoboundedUnder (· ≥ ·) l g)
    (hg0 : Filter.liminf g l = 0)
    (hh0 : Filter.Tendsto h l (nhds 0)) :
    Filter.liminf f l = 0 := by
  have hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ x in l, f x < ε := by
    intro ε hε
    have hg_freq : ∃ᶠ x in l, g x < ε / 2 :=
      Filter.frequently_lt_of_liminf_lt hg_cob (by rw [hg0]; linarith)
    have hh_ev : ∀ᶠ x in l, h x < ε / 2 :=
      hh0.eventually (Iio_mem_nhds (by linarith))
    exact (hg_freq.and_eventually (hfg.and hh_ev)).mono fun x ⟨hgx, hfxg, hhx⟩ => by linarith
  have hf_cob : Filter.IsCoboundedUnder (· ≥ ·) l f := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨x, hfx, hax⟩ := ((hfreq 1 one_pos).and_eventually ha).exists
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hax
    linarith
  have hf_bdd : Filter.IsBoundedUnder (· ≥ ·) l f :=
    Filter.isBoundedUnder_of_eventually_ge hf0
  have hle : Filter.liminf f l ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun x hx => hx.le) hf_bdd
  have hge : 0 ≤ Filter.liminf f l :=
    Filter.le_liminf_of_le hf_cob hf0
  exact le_antisymm hle hge

/-- **Abel summation with geometric weights `2^(-j)`.**
`∑_{j < J} (c (j + 1) - c j) / 2^j = c J / 2^(J - 1) - c 0 + ∑_{1 ≤ j < J} c j / 2^j`
for any `c : ℕ → ℝ` and `J : ℕ`. Use it to convert upper bounds on block increments
`c (j + 1) - c j` into weighted lower bounds on `c j / 2^j`. -/
theorem abel_sum_pow_two_inv (c : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, (c (j + 1) - c j) / (2 : ℝ) ^ j =
      c J / (2 : ℝ) ^ (J - 1) - c 0 + ∑ j ∈ Finset.Ico 1 J, c j / (2 : ℝ) ^ j := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · induction J, hJ using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hk]
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      ring

/-- Every natural number `m` admits a triangular-number decomposition `m = n.choose 2 + r`
with `1 ≤ n` and `r < n`. Use to represent `m` edges as a clique `K_n` plus `r < n` extra
edges. -/
theorem exists_choose_two_add (m : ℕ) :
    ∃ n r : ℕ, 1 ≤ n ∧ r < n ∧ m = n.choose 2 + r := by
  induction m with
  | zero => exact ⟨1, 0, le_rfl, zero_lt_one, by simp⟩
  | succ m ih =>
    rcases ih with ⟨n, r, hn, hr, hm⟩
    by_cases h : r + 1 < n
    · exact ⟨n, r + 1, hn, h, by omega⟩
    · have hrn : r + 1 = n := by omega
      refine ⟨n + 1, 0, by omega, by omega, ?_⟩
      have hch : (n + 1).choose 2 = n + n.choose 2 := by
        simpa using Nat.choose_succ_succ' n 1
      omega

/-- Real upper bound on `sSup S` for a set `S : Set ℕ`: if `0 ≤ B` and every `k ∈ S`
satisfies `(k : ℝ) ≤ B`, then `((sSup S : ℕ) : ℝ) ≤ B`. Use when bounding an extremal
`ℕ`-valued `sSup` (such as `Erdos*.f m`) by a nonnegative real expression `B`. -/
theorem nat_sSup_cast_le {S : Set ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ S, (k : ℝ) ≤ B) :
    ((sSup S : ℕ) : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · have hbdd : BddAbove S := by
      refine ⟨⌈B⌉₊, fun k hk => ?_⟩
      exact Nat.cast_le.mp ((hS k hk).trans (Nat.le_ceil B))
    exact hS (sSup S) (Nat.sSup_mem hne hbdd)

end AquiferMemo
