/-
Statement from formal-conjectures (FormalConjectures/ErdosProblems/50.lean, Apache-2.0),
`Erdos50.erdos_50_schoenberg`, restated here so that it can be proved.
Proof: Aquifer dogfooding (skills/aquifer-prove), 2026-12
(log: dogfood/log/2026-12-02-erdos50-schoenberg.md).
-/
import FormalConjectures.ErdosProblems.«50»

/-
Proof sketch (Schoenberg 1936; the no-atom step is the Erdős–Wintner style argument).
Fix c ∈ (0, 1] and A = {n : φ(n) < c n}; for n ≥ 1, φ(n)/n = ∏_{p ∣ n} (1 - 1/p).
For a finite set Q of primes let g_Q(n) = ∏_{p ∈ Q, p ∣ n} (1 - 1/p). It is periodic modulo ∏ Q,
so B = {n : g_Q(n) < c} has a density, and B ⊆ A ∪ {0} because φ(n)/n ≤ g_Q(n).
If n ∈ A \ B then c ≤ g_Q(n), so either
  (U) c ≤ g_Q(n) < ρ c, or
  (E) the product over the prime factors of n outside Q is < 1/ρ,
      so Σ_{p ∣ n, p ∉ Q} 1/p > τ := 1 - 1/ρ.
(E) Markov: Σ_{n < N} Σ_{p ∣ n, p ≥ y} 1/p ≤ N Σ_{p ≥ y} 1/p² ≤ 2N/y, so #E ∩ [0, N) ≤ 2N/(τ y)
    when Q contains all primes below y.
(U) Split Q = P ∪ R (P = primes below z). S ↦ ∏_{p ∈ S} (1 - 1/p) is injective on sets of primes,
    so for ρ close to 1 (depending on P only) the intervals [c/π_S, ρc/π_S), S ⊆ P, are disjoint:
    given the residue mod ∏ R, at most one pattern S of divisibility by P works. By CRT the
    density of U is ≤ max_S #{a mod ∏P : pattern S}/∏P ≤ φ(∏P)/∏P = ∏_{p ∈ P}(1 - 1/p).
Choose z with ∏_{p < z}(1 - 1/p) ≤ ε (Σ 1/p diverges), then ρ, then y with 2/(τ y) ≤ ε:
A is within 3εN of a set with a density, for every ε, so A has a density.
-/

namespace Erdos50SchoenbergDogfood

open Filter Topology Finset

/-- The partial Euler product `∏_{p ∈ Q, p ∣ n} (1 - 1/p)`. -/
noncomputable def primeRatio (Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ Q with p ∣ n, (1 - 1 / (p : ℝ))

/-! ### General facts (candidates for the memo) -/

/-- Natural density in terms of the counts `#{n < N : n ∈ S}`. -/
theorem ncard_inter_Iio (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    (S ∩ Set.Iio N).ncard = #{n ∈ range N | n ∈ S} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

theorem hasDensity_iff_tendsto {S : Set ℕ} {α : ℝ} :
    S.HasDensity α ↔ Tendsto (fun N : ℕ => ((S ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 α) := by
  simp [Set.HasDensity, Set.partialDensity]

/-- **Density of a periodic set.** A set of naturals that is periodic with period `M > 0` has
natural density equal to the proportion of `0, …, M - 1` that it contains. -/
theorem hasDensity_of_periodic {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hS : ∀ n, n ∈ S ↔ n + M ∈ S) :
    S.HasDensity ((S ∩ Set.Iio M).ncard / M) := by
  classical
  rw [hasDensity_iff_tendsto]
  simp only [ncard_inter_Iio]
  set c := #{n ∈ range M | n ∈ S} with hc
  have hadd : ∀ N, #{n ∈ range (M + N) | n ∈ S} = c + #{n ∈ range N | n ∈ S} := by
    intro N
    simp only [hc, card_filter]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [add_comm M x, ← hS x]
  have hqr : ∀ q r, #{n ∈ range (q * M + r) | n ∈ S} = q * c + #{n ∈ range r | n ∈ S} := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * M + r = M + (q * M + r) by ring, hadd, ih]; ring
  have hcM : c ≤ M := by simpa using card_filter_le (range M) (· ∈ S)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ N : ℕ, 0 < N →
      |(#{n ∈ range N | n ∈ S} : ℝ) / N - c / M| ≤ M / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < M ∧ N = q * M + r :=
      ⟨N / M, N % M, Nat.mod_lt _ hM, (Nat.div_add_mod' N M).symm⟩
    rw [hqr]
    set x := #{n ∈ range r | n ∈ S}
    have hxr : x ≤ r := by simpa using card_filter_le (range r) (· ∈ S)
    have h1 : (x : ℝ) ≤ r := by exact_mod_cast hxr
    have h2 : (r : ℝ) < M := by exact_mod_cast hr
    have h3 : (c : ℝ) ≤ M := by exact_mod_cast hcM
    have h4 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have heq : ((q * c + x : ℕ) : ℝ) / ((q * M + r : ℕ) : ℝ) - c / M =
        ((x : ℝ) * M - r * c) / (((q * M + r : ℕ) : ℝ) * M) := by
      rw [div_sub_div _ _ hN'.ne' hM'.ne']
      congr 1
      push_cast
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos hN' hM'), div_le_div_iff₀ (mul_pos hN' hM') hN']
    have : |(x : ℝ) * M - r * c| ≤ M * M := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact key N hN

/-- **Density by approximation.** If for every `ε > 0` a set `A` of naturals differs, in the count
up to `N`, by at most `ε N` (for large `N`) from a set that has a natural density, then `A` has a
natural density. Use it to get a density from approximations by periodic (sieved) sets. -/
theorem hasDensity_of_forall_approx {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (B : Set ℕ) (β : ℝ), B.HasDensity β ∧ ∀ᶠ N : ℕ in atTop,
      |((A ∩ Set.Iio N).ncard : ℝ) - (B ∩ Set.Iio N).ncard| ≤ ε * N) :
    ∃ α, A.HasDensity α := by
  simp only [hasDensity_iff_tendsto] at h ⊢
  set a : ℕ → ℝ := fun N => ((A ∩ Set.Iio N).ncard : ℝ) / N with ha
  suffices hc : CauchySeq a from ⟨_, (cauchySeq_tendsto_of_complete hc).choose_spec⟩
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨B, β, hB, hAB⟩ := h (ε / 4) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hB (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hAB
  set N0 := max (max N1 N2) 1
  have close : ∀ n ≥ N0, |a n - β| < ε / 2 := by
    intro n hn
    have hn1 := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hn2 := hN2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hpos : (0 : ℝ) < n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at hn1
    have hab : |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| ≤ ε / 4 := by
      simp only [ha]
      rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hn2
    calc |a n - β| ≤ |a n - ((B ∩ Set.Iio n).ncard : ℝ) / n| +
          |((B ∩ Set.Iio n).ncard : ℝ) / n - β| := abs_sub_le _ _ _
      _ < ε / 2 := by linarith
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := close n hn
  have h2 := close N0 le_rfl
  calc |a n - a N0| ≤ |a n - β| + |β - a N0| := abs_sub_le _ _ _
    _ = |a n - β| + |a N0 - β| := by rw [abs_sub_comm β]
    _ < ε := by linarith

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

/-- `∏_{p ∈ S} (p - 1) = ∏_{p ∈ S} (1 - 1/p) · ∏_{p ∈ S} p` for a finite set of primes. -/
theorem cast_prod_sub_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) = (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ S, (p : ℝ) := by
  rw [← prod_mul_distrib]
  push_cast
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  rw [Nat.cast_sub (hS p hp).one_le, sub_mul, one_div, inv_mul_cancel₀ hp0]
  simp

/-- The products `∏_{p ∈ S} (1 - 1/p)` over different finite sets `S` of primes are different. -/
theorem prod_one_sub_inv_injOn :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, (1 - 1 / (p : ℝ))) {S | ∀ p ∈ S, p.Prime} := by
  classical
  have key : ∀ S T : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ T, p.Prime) →
      (∏ p ∈ S, (p - 1)) * ∏ p ∈ T, p = (∏ p ∈ T, (p - 1)) * ∏ p ∈ S, p →
      ∀ q ∈ S, (∀ p ∈ S, p ≤ q) → (∀ p ∈ T, p ≤ q) → q ∈ T := by
    intro S T hS hT h q hqS hSq hTq
    by_contra hq
    have hqp := hS q hqS
    have hdvd : q ∣ (∏ p ∈ S, (p - 1)) * ∏ p ∈ T, p :=
      h ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem _ hqS) _
    rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h1 | h1
    · obtain ⟨p, hp, hpd⟩ := hqp.prime.exists_mem_finset_dvd h1
      have h4 : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (hS p hp).one_lt) hpd
      have h5 := hSq p hp
      have h6 := hqp.two_le
      omega
    · obtain ⟨p, hp, hpd⟩ := hqp.prime.exists_mem_finset_dvd h1
      have h2 := Nat.le_of_dvd (hT p hp).pos hpd
      have h3 := hTq p hp
      exact hq (le_antisymm h3 h2 ▸ hp)
  suffices H : ∀ n : ℕ, ∀ S T : Finset ℕ, (S ∪ T).card ≤ n → (∀ p ∈ S, p.Prime) →
      (∀ p ∈ T, p.Prime) → ∏ p ∈ S, (1 - 1 / (p : ℝ)) = ∏ p ∈ T, (1 - 1 / (p : ℝ)) → S = T from
    fun S hS T hT heq => H _ S T le_rfl hS hT heq
  intro n
  induction n with
  | zero =>
    intro S T hc _ _ _
    have := union_eq_empty.1 (card_eq_zero.1 (Nat.le_zero.1 hc))
    rw [this.1, this.2]
  | succ n ih =>
    intro S T hc hS hT heq
    rcases (S ∪ T).eq_empty_or_nonempty with he | hne
    · rw [union_eq_empty] at he
      rw [he.1, he.2]
    set q := (S ∪ T).max' hne
    have hle : ∀ p ∈ S ∪ T, p ≤ q := fun p hp => le_max' _ p hp
    have hN : (∏ p ∈ S, (p - 1)) * ∏ p ∈ T, p = (∏ p ∈ T, (p - 1)) * ∏ p ∈ S, p := by
      have : (((∏ p ∈ S, (p - 1)) * ∏ p ∈ T, p : ℕ) : ℝ) =
          (((∏ p ∈ T, (p - 1)) * ∏ p ∈ S, p : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, cast_prod_sub_one hS, cast_prod_sub_one hT, heq]
        push_cast
        ring
      exact_mod_cast this
    have hqST : q ∈ S ∪ T := max'_mem _ _
    have hq : q ∈ S ∧ q ∈ T := by
      rcases mem_union.1 hqST with h | h
      · exact ⟨h, key S T hS hT hN q h (fun p hp => hle p (mem_union_left _ hp))
          (fun p hp => hle p (mem_union_right _ hp))⟩
      · exact ⟨key T S hT hS hN.symm q h (fun p hp => hle p (mem_union_right _ hp))
          (fun p hp => hle p (mem_union_left _ hp)), h⟩
    have hq0 : (1 - 1 / (q : ℝ)) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq.1).two_le
      have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    have heq' : ∏ p ∈ S.erase q, (1 - 1 / (p : ℝ)) = ∏ p ∈ T.erase q, (1 - 1 / (p : ℝ)) := by
      rw [← mul_prod_erase S _ hq.1, ← mul_prod_erase T _ hq.2] at heq
      exact mul_left_cancel₀ hq0 heq
    have hc' : (S.erase q ∪ T.erase q).card ≤ n := by
      rw [← erase_union_distrib, card_erase_of_mem hqST]
      omega
    have := ih _ _ hc' (fun p hp => hS p (mem_of_mem_erase hp))
      (fun p hp => hT p (mem_of_mem_erase hp)) heq'
    rw [← insert_erase hq.1, ← insert_erase hq.2, this]

/-- In a finite set of positive reals, consecutive values differ by a ratio at least some `ρ > 1`. -/
theorem exists_ratio_gap (F : Finset ℝ) (hF : ∀ x ∈ F, 0 < x) :
    ∃ ρ > (1 : ℝ), ∀ x ∈ F, ∀ x' ∈ F, x < x' → ρ * x ≤ x' := by
  classical
  let G := ((F ×ˢ F).filter (fun q => q.1 < q.2)).image (fun q => q.2 / q.1)
  have hmem : ∀ x ∈ F, ∀ x' ∈ F, x < x' → x' / x ∈ G := fun x hx x' hx' hlt =>
    mem_image.2 ⟨(x, x'), by simp [hx, hx', hlt], rfl⟩
  by_cases hG : G.Nonempty
  · refine ⟨G.min' hG, ?_, ?_⟩
    · obtain ⟨q, hq, hq'⟩ := mem_image.1 (G.min'_mem hG)
      rw [mem_filter, mem_product] at hq
      rw [← hq']
      show 1 < q.2 / q.1
      rw [one_lt_div (hF _ hq.1.1)]
      exact hq.2
    · intro x hx x' hx' hlt
      have h1 := G.min'_le _ (hmem x hx x' hx' hlt)
      rwa [le_div_iff₀ (hF x hx)] at h1
  · exact ⟨2, one_lt_two, fun x hx x' hx' hlt => absurd ⟨_, hmem x hx x' hx' hlt⟩ hG⟩

/-- Residues `a` modulo the product of a finite set `P` of primes whose prime divisors in `P` form
a given set `S`: at most `∏_{p ∈ P} (p - 1)` of them (the count for `S = ∅`). -/
theorem card_range_filter_dvd_iff_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (S : Finset ℕ) :
    #{a ∈ range (∏ p ∈ P, p) | ∀ p ∈ P, p ∣ a ↔ p ∈ S} ≤ ∏ p ∈ P, (p - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ r ∈ P, r.Prime := fun r hr => hP r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ P, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (hP' r hr)).2 (fun h => hpP (h ▸ hr))
    rw [prod_insert hpP, prod_insert hpP]
    have hfilt : (range (p * ∏ r ∈ P, r)).filter (fun a => ∀ r ∈ insert p P, r ∣ a ↔ r ∈ S) =
        (range (p * ∏ r ∈ P, r)).filter (fun a => (fun x y => (p ∣ x ↔ p ∈ S) ∧
          ∀ r ∈ P, r ∣ y ↔ r ∈ S) (a % p) (a % ∏ r ∈ P, r)) := by
      refine filter_congr fun a _ => ?_
      simp only [forall_mem_insert, Nat.dvd_mod_iff (dvd_refl p)]
      refine and_congr_right fun _ => forall₂_congr fun r hr => ?_
      rw [Nat.dvd_mod_iff (dvd_prod_of_mem (fun r : ℕ => r) hr)]
    rw [hfilt, card_range_mul_filter_mod hcop
      (fun x y => (p ∣ x ↔ p ∈ S) ∧ ∀ r ∈ P, r ∣ y ↔ r ∈ S)]
    have hp1 : #{a ∈ range p | p ∣ a ↔ p ∈ S} ≤ p - 1 := by
      by_cases hS : p ∈ S
      · calc #{a ∈ range p | p ∣ a ↔ p ∈ S} ≤ #({0} : Finset ℕ) := by
              refine card_le_card fun a ha => ?_
              simp only [hS, iff_true, mem_filter, mem_range] at ha
              simp [Nat.eq_zero_of_dvd_of_lt ha.2 ha.1]
          _ ≤ p - 1 := by rw [card_singleton]; have := hp.two_le; omega
      · calc #{a ∈ range p | p ∣ a ↔ p ∈ S} ≤ #((range p).erase 0) := by
              refine card_le_card fun a ha => ?_
              simp only [hS, iff_false, mem_filter, mem_range] at ha
              exact mem_erase.2 ⟨fun h => ha.2 (h ▸ dvd_zero p), mem_range.2 ha.1⟩
          _ = p - 1 := by rw [card_erase_of_mem (mem_range.2 hp.pos), card_range]
    calc ∑ b ∈ range (∏ r ∈ P, r), #{a ∈ range p | (p ∣ a ↔ p ∈ S) ∧ ∀ r ∈ P, r ∣ b ↔ r ∈ S}
        ≤ ∑ b ∈ range (∏ r ∈ P, r), if (∀ r ∈ P, r ∣ b ↔ r ∈ S) then p - 1 else 0 := by
          refine sum_le_sum fun b _ => ?_
          split_ifs with hb
          · exact le_trans (card_le_card fun a ha => by
              simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩) hp1
          · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
            exact fun a _ h => hb h.2
      _ = (p - 1) * #{b ∈ range (∏ r ∈ P, r) | ∀ r ∈ P, r ∣ b ↔ r ∈ S} := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      _ ≤ (p - 1) * ∏ r ∈ P, (r - 1) := Nat.mul_le_mul_left _ (ih hP')

/-- `∏_{p < z prime} (1 - 1/p)` can be made as small as we like (`Σ 1/p` diverges). -/
theorem exists_prod_primes_le {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∏ p ∈ range z with p.Prime, (1 - 1 / (p : ℝ)) ≤ ε := by
  have hns := not_summable_one_div_on_primes
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)).1 hns
  obtain ⟨z, hz⟩ := (ht.eventually_ge_atTop (-Real.log ε)).exists
  refine ⟨z, ?_⟩
  have hsum : ∑ i ∈ range z, {p : ℕ | p.Prime}.indicator (fun n => 1 / (n : ℝ)) i =
      ∑ p ∈ range z with p.Prime, 1 / (p : ℝ) := by
    rw [sum_filter]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [hsum] at hz
  calc ∏ p ∈ range z with p.Prime, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ range z with p.Prime, Real.exp (-(1 / (p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
        · have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.one_le
          rw [sub_nonneg, div_le_one (by linarith)]
          exact this
        · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-∑ p ∈ range z with p.Prime, 1 / (p : ℝ)) := by
        rw [← Real.exp_sum, sum_neg_distrib]
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

/-- `1 - ∏ (1 - a_i) ≤ Σ a_i` for `a_i ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h0' : ∀ j ∈ s, 0 ≤ 1 - a j := fun j hj => by linarith [h1 j (mem_insert_of_mem hj)]
    have hP0 : 0 ≤ ∏ j ∈ s, (1 - a j) := prod_nonneg h0'
    have hP1 : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one₀ h0' fun j hj => by linarith [h0 j (mem_insert_of_mem hj)]
    have := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    have hai := h0 i (mem_insert_self i s)
    nlinarith

/-- Markov's bound for the reciprocals of large prime factors:
`Σ_{n < N} Σ_{p ∣ n, p ≥ y} 1/p ≤ 2N/y`. -/
theorem sum_sum_primeFactors_inv_le (N y : ℕ) (hy : 2 ≤ y) :
    ∑ n ∈ range N, ∑ p ∈ n.primeFactors with y ≤ p, (1 / (p : ℝ)) ≤ 2 * N / y := by
  sorry

/-- `φ(n)/n = ∏_{p ∣ n} (1 - 1/p)`. -/
theorem totient_eq_mul_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors n)
  push_cast at h
  have hp : ∀ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsub : ∀ p ∈ n.primeFactors, (((p - 1 : ℕ)) : ℝ) = (1 - 1 / (p : ℝ)) * p :=
    fun p hpn => by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hpn).one_le, sub_mul, one_div,
      inv_mul_cancel₀ (hp p hpn)]
    simp
  rw [prod_congr rfl hsub, prod_mul_distrib] at h
  have hne : ∏ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := prod_ne_zero_iff.2 hp
  have := mul_right_cancel₀ hne (h.trans (mul_assoc _ _ _).symm)
  exact this

/-! ### The approximating sets -/

/-- The sieved set `{n : g_Q(n) < c}` has a density. -/
theorem hasDensity_primeRatio_lt (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (c : ℝ) :
    ∃ β, {n | primeRatio Q n < c}.HasDensity β := by
  sorry

/-- The set `U` where `g_{P ∪ R}` lands in `[c, ρ c)` has upper count at most
`∏_{p ∈ P}(1 - 1/p) + ε`, when `ρ` separates the products over subsets of `P`. -/
theorem eventually_card_window_le {P R : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hR : ∀ p ∈ R, p.Prime) (hPR : Disjoint P R) {c ρ : ℝ} (hc : 0 < c)
    (hρ : ∀ S ∈ P.powerset, ∀ S' ∈ P.powerset,
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ∏ p ∈ S', (1 - 1 / (p : ℝ)) →
      ρ * ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S', (1 - 1 / (p : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (({n | c ≤ primeRatio (P ∪ R) n ∧ primeRatio (P ∪ R) n < ρ * c} ∩
      Set.Iio N).ncard : ℝ) ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ)) + ε) * N := by
  sorry

/-- **Schoenberg.** For every `c`, the set `{n : φ(n) < c n}` has a natural density. -/
theorem hasDensity_totient_lt (c : ℝ) : ∃ α, {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity α := by
  sorry

theorem erdos_50_schoenberg : ∃ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f :=
  ⟨fun c => (hasDensity_totient_lt c).choose, fun c _ => (hasDensity_totient_lt c).choose_spec⟩

end Erdos50SchoenbergDogfood
