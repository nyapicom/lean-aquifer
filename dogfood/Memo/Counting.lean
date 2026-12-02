/-
Memo entries on counting and averages (Aquifer dogfooding, 2026-12).
From the proof of Erdős 168 `variants.limit_exists` (dogfood/Erdos168Limit.lean). Apache-2.0.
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

end AquiferMemo
