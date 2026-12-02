/-
Memo entries on the totient ratio φ(n)/n and sieving by finitely many primes (Aquifer dogfooding,
2026-12). From the proof of Erdős 50 `erdos_50_schoenberg` (dogfood/Erdos50Schoenberg.lean):
Schoenberg's theorem that `{n : φ(n) < c n}` has a natural density for every `c`. Apache-2.0.
-/
import AquiferMemo.Density
import AquiferMemo.Counting

open Filter Topology Finset

namespace AquiferMemo

section General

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

/-- `Σ_{y ≤ m < N} 1/m² ≤ 2/y`. -/
theorem sum_Ico_inv_sq_le (y N : ℕ) (hy : 1 ≤ y) :
    ∑ m ∈ Ico y N, 1 / (m : ℝ) ^ 2 ≤ 2 / (y : ℝ) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) (y - 1) N
  have hI : Ioo (y - 1) N = Ico y N := by
    ext m
    simp only [mem_Ioo, mem_Ico]
    omega
  have hc : ((y - 1 : ℕ) : ℝ) + 1 = y := by
    rw [Nat.cast_sub hy, Nat.cast_one]
    ring
  rw [hI, hc] at h
  simpa [one_div] using h

end General

/-- `∏_{p ∈ S} (p - 1) = ∏_{p ∈ S} (1 - 1/p) · ∏_{p ∈ S} p` for a finite set of primes. -/
theorem cast_prod_sub_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) = (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ S, (p : ℝ) := by
  rw [← prod_mul_distrib]
  push_cast
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  rw [Nat.cast_sub (hS p hp).one_le, sub_mul, one_div, inv_mul_cancel₀ hp0]
  simp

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

/-- The products `∏_{p ∈ S} (1 - 1/p)` over different finite sets `S` of primes are different
(compare the largest prime of `S ∪ T`). Use it to see that `φ(n)/n` determines the set of small
prime factors, or that the values `∏_{p ∈ S} (1 - 1/p)`, `S ⊆ P`, are separated. -/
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

/-- `∏_{p < z prime} (1 - 1/p)` can be made as small as we like (`Σ 1/p` diverges): the density of
integers free of small primes tends to `0` (weak Mertens). -/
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

/-- Markov's bound for the reciprocals of large prime factors:
`Σ_{n < N} Σ_{p ∣ n, p ≥ y} 1/p ≤ 2N/y`. -/
theorem sum_sum_primeFactors_inv_le (N y : ℕ) (hy : 2 ≤ y) :
    ∑ n ∈ range N, ∑ p ∈ n.primeFactors with y ≤ p, (1 / (p : ℝ)) ≤ 2 * N / y := by
  classical
  set g : ℕ → ℝ := fun p => if y ≤ p then 1 / (p : ℝ) else 0 with hg
  have h1 : ∀ n ∈ range N, ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) =
      ∑ p ∈ range N, if p ∈ n.primeFactors then g p else 0 := by
    intro n hn
    have hsub : n.primeFactors ⊆ range N := fun p hp =>
      mem_range.2 (lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) (mem_range.1 hn))
    rw [sum_ite_mem, inter_eq_right.2 hsub, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ p ∈ range N, ∑ n ∈ range N, (if p ∈ n.primeFactors then g p else 0) ≤
      (N / (p : ℝ)) * g p := by
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hg0 : 0 ≤ g p := by simp only [hg]; split_ifs <;> positivity
    apply mul_le_mul_of_nonneg_right _ hg0
    have hcard : #{n ∈ range N | p ∈ n.primeFactors} ≤ N / p := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      refine card_le_card fun n hn => ?_
      simp only [mem_filter, mem_range, Nat.mem_primeFactors, mem_Ioc] at hn ⊢
      exact ⟨⟨Nat.pos_of_ne_zero hn.2.2.2, hn.1.le⟩, hn.2.2.1⟩
    calc (#{n ∈ range N | p ∈ n.primeFactors} : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ N / p := Nat.cast_div_le
  have h3 : ∀ p ∈ range N, (N / (p : ℝ)) * g p = if y ≤ p then N * (1 / (p : ℝ) ^ 2) else 0 := by
    intro p _
    simp only [hg]
    split_ifs
    · ring
    · simp
  have h4 : (range N).filter (fun p => y ≤ p) = Ico y N := by
    ext p
    simp [and_comm]
  calc ∑ p ∈ range N, ∑ n ∈ range N, (if p ∈ n.primeFactors then g p else 0)
      ≤ ∑ p ∈ range N, (N / (p : ℝ)) * g p := sum_le_sum h2
    _ = N * ∑ p ∈ Ico y N, 1 / (p : ℝ) ^ 2 := by
      rw [sum_congr rfl h3, ← sum_filter, h4, mul_sum]
    _ ≤ N * (2 / y) := mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le y N (by omega)) (by positivity)
    _ = 2 * N / y := by ring

/-- The partial Euler product `g_Q(n) = ∏_{p ∈ Q, p ∣ n} (1 - 1/p)`: `φ(n)/n` sieved by a finite set
`Q` of primes. It is periodic modulo `∏ Q` and `φ(n)/n ≤ g_Q(n)`. -/
noncomputable def primeRatio (Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ Q with p ∣ n, (1 - 1 / (p : ℝ))

/-- `g_Q` is periodic modulo any common multiple of `Q`. -/
theorem primeRatio_add {Q : Finset ℕ} {M : ℕ} (hM : ∀ p ∈ Q, p ∣ M) (k : ℕ) :
    primeRatio Q (k + M) = primeRatio Q k := by
  unfold primeRatio
  congr 1
  exact filter_congr fun p hp => Nat.dvd_add_left (hM p hp)

/-- `g_Q(k)` depends only on `k` modulo a common multiple of `Q`. -/
theorem primeRatio_mod {Q : Finset ℕ} {M : ℕ} (hM : ∀ p ∈ Q, p ∣ M) (k : ℕ) :
    primeRatio Q (k % M) = primeRatio Q k := by
  unfold primeRatio
  congr 1
  exact filter_congr fun p hp => Nat.dvd_mod_iff (hM p hp)

theorem primeRatio_pos {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (k : ℕ) : 0 < primeRatio Q k := by
  unfold primeRatio
  refine prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p (mem_filter.1 hp).1).two_le
  have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith

/-- The sieved set `{n : g_Q(n) < c}` has a density. -/
theorem hasDensity_primeRatio_lt (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (c : ℝ) :
    ∃ β, {n | primeRatio Q n < c}.HasDensity β := by
  have hM : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (hQ p hp).pos
  refine ⟨_, hasDensity_of_periodic hM fun n => ?_⟩
  show primeRatio Q n < c ↔ primeRatio Q (n + ∏ p ∈ Q, p) < c
  rw [primeRatio_add (fun p hp => dvd_prod_of_mem (fun p : ℕ => p) hp)]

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
  classical
  set m := ∏ p ∈ P, p with hm_def
  set n := ∏ p ∈ R, p with hn_def
  have hm : 0 < m := prod_pos fun p hp => (hP p hp).pos
  have hn : 0 < n := prod_pos fun p hp => (hR p hp).pos
  have hcop : m.Coprime n := Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (hP p hp) (hR q hq)).2 fun h => disjoint_left.1 hPR hp (h ▸ hq)
  have hPQ : ∀ p ∈ P ∪ R, p ∣ m * n := fun p hp => by
    rcases mem_union.1 hp with h | h
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p : ℕ => p) h) _
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => p) h) _
  have hsplit : ∀ k, primeRatio (P ∪ R) k = primeRatio P (k % m) * primeRatio R (k % n) := by
    intro k
    rw [primeRatio_mod (fun p hp => dvd_prod_of_mem (fun p : ℕ => p) hp),
      primeRatio_mod (fun p hp => dvd_prod_of_mem (fun p : ℕ => p) hp)]
    unfold primeRatio
    rw [filter_union, prod_union (disjoint_filter_filter hPR)]
  set U := {k | c ≤ primeRatio (P ∪ R) k ∧ primeRatio (P ∪ R) k < ρ * c} with hU_def
  have hper : ∀ k, k ∈ U ↔ k + m * n ∈ U := fun k => by
    simp only [hU_def, Set.mem_setOf_eq, primeRatio_add hPQ]
  have hU := hasDensity_of_periodic (mul_pos hm hn) hper
  set W := ∏ p ∈ P, (1 - 1 / (p : ℝ))
  -- one residue class mod `n`: at most `∏ (p - 1)` residues mod `m`
  have hfib : ∀ b, #{a ∈ range m | c ≤ primeRatio P a * primeRatio R b ∧
      primeRatio P a * primeRatio R b < ρ * c} ≤ ∏ p ∈ P, (p - 1) := by
    intro b
    have hv := primeRatio_pos hR b
    by_cases hex : ∃ a0, c ≤ primeRatio P a0 * primeRatio R b ∧
        primeRatio P a0 * primeRatio R b < ρ * c
    · obtain ⟨a0, ha0⟩ := hex
      refine le_trans (card_le_card ?_) (card_range_filter_dvd_iff_le hP (P.filter (· ∣ a0)))
      intro a ha
      rw [mem_filter] at ha ⊢
      refine ⟨ha.1, fun p hp => ?_⟩
      have heq : P.filter (· ∣ a) = P.filter (· ∣ a0) := by
        have hρ' : ∀ x y : ℕ, c ≤ primeRatio P x * primeRatio R b →
            primeRatio P y * primeRatio R b < ρ * c → ¬ primeRatio P x < primeRatio P y := by
          intro x y hx hy hlt
          have h3 : ρ * primeRatio P x ≤ primeRatio P y := hρ _ (mem_powerset.2 (filter_subset _ _)) _
            (mem_powerset.2 (filter_subset _ _)) hlt
          have hρ0 : 0 < ρ := by
            by_contra h0
            push_neg at h0
            nlinarith [primeRatio_pos hP x, primeRatio_pos hP y]
          have h4 := mul_le_mul_of_nonneg_left hx hρ0.le
          have h5 := mul_le_mul_of_nonneg_right h3 hv.le
          nlinarith
        have h1 := hρ' a a0 ha.2.1 ha0.2
        have h2 := hρ' a0 a ha0.1 ha.2.2
        exact prod_one_sub_inv_injOn (fun q hq => hP q (mem_filter.1 hq).1)
          (fun q hq => hP q (mem_filter.1 hq).1) (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
      rw [← heq, mem_filter]
      exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
    · push_neg at hex
      have h0 : (range m).filter (fun a => c ≤ primeRatio P a * primeRatio R b ∧
          primeRatio P a * primeRatio R b < ρ * c) = ∅ :=
        filter_eq_empty_iff.2 fun a _ h => not_lt.2 (hex a h.1) h.2
      rw [h0, card_empty]
      exact Nat.zero_le _
  have hcount : #{k ∈ range (m * n) | k ∈ U} ≤ n * ∏ p ∈ P, (p - 1) := by
    have : (range (m * n)).filter (· ∈ U) = (range (m * n)).filter (fun k =>
        (fun x y => c ≤ primeRatio P x * primeRatio R y ∧
          primeRatio P x * primeRatio R y < ρ * c) (k % m) (k % n)) := by
      refine filter_congr fun k _ => ?_
      simp only [hU_def, Set.mem_setOf_eq, hsplit]
    rw [this, card_range_mul_filter_mod hcop (fun x y => c ≤ primeRatio P x * primeRatio R y ∧
      primeRatio P x * primeRatio R y < ρ * c)]
    calc ∑ b ∈ range n, _ ≤ ∑ b ∈ range n, ∏ p ∈ P, (p - 1) := sum_le_sum fun b _ => hfib b
      _ = n * ∏ p ∈ P, (p - 1) := by rw [sum_const, card_range, smul_eq_mul]
  have hu : ((U ∩ Set.Iio (m * n)).ncard : ℝ) / ((m * n : ℕ) : ℝ) ≤ W := by
    rw [ncard_inter_Iio, div_le_iff₀ (by exact_mod_cast mul_pos hm hn)]
    have h1 : (#{k ∈ range (m * n) | k ∈ U} : ℝ) ≤ n * ((∏ p ∈ P, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    rw [cast_prod_sub_one hP] at h1
    have hmR : (m : ℝ) = ∏ p ∈ P, (p : ℝ) := by simp [hm_def]
    rw [← hmR] at h1
    push_cast
    nlinarith
  rw [hasDensity_iff_tendsto] at hU
  filter_upwards [hU.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    eventually_gt_atTop 0] with N hN hN0
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [div_lt_iff₀ hN0'] at hN
  nlinarith

/-- `φ(n) = n · g_Q(n) · ∏_{p ∣ n, p ∉ Q} (1 - 1/p)` for `n ≠ 0` and a finite set `Q` of primes. -/
theorem totient_split {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) = n * (primeRatio Q n * ∏ p ∈ n.primeFactors with p ∉ Q, (1 - 1 / (p : ℝ))) := by
  classical
  have h : n.primeFactors.filter (· ∈ Q) = Q.filter (· ∣ n) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨-, hd, -⟩, hq⟩
      exact ⟨hq, hd⟩
    · rintro ⟨hq, hd⟩
      exact ⟨⟨hQ p hq, hd, hn⟩, hq⟩
  rw [totient_eq_mul_prod, ← prod_filter_mul_prod_filter_not n.primeFactors (· ∈ Q), h]
  rfl

/-- **Schoenberg's theorem inside a periodic set**: for a periodic set `C` of naturals (period
`M > 0`) and every real `c`, `{n ∈ C : φ(n) < c n}` has a natural density. Use it to split the
distribution of `φ(n)/n` by residue classes or by which small primes divide `n`. -/
theorem hasDensity_totient_lt_inter {C : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hC : ∀ n, n ∈ C ↔ n + M ∈ C) (c : ℝ) :
    ∃ α, {n : ℕ | n ∈ C ∧ (n.totient : ℝ) < c * n}.HasDensity α := by
  classical
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨0, ?_⟩
    have hA : {n : ℕ | n ∈ C ∧ (n.totient : ℝ) < c * n} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      nlinarith [Nat.cast_nonneg (α := ℝ) n.totient, Nat.cast_nonneg (α := ℝ) n]
    rw [hA]
    exact Set.HasDensity.empty
  apply hasDensity_of_forall_approx
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨z, hz⟩ := exists_prod_primes_le hε'
  set P := (range z).filter Nat.Prime with hP_def
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hpos : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    intro S hS
    refine prod_pos fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  obtain ⟨ρ, hρ1, hρ⟩ := exists_ratio_gap (P.powerset.image fun S : Finset ℕ => ∏ p ∈ S, (1 - 1 / (p : ℝ)))
    (by
      intro x hx
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hx
      exact hpos S fun p hp => hP p (mem_powerset.1 hS hp))
  have hρ' : ∀ S ∈ P.powerset, ∀ S' ∈ P.powerset,
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ∏ p ∈ S', (1 - 1 / (p : ℝ)) →
      ρ * ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S', (1 - 1 / (p : ℝ)) :=
    fun S hS S' hS' h => hρ _ (mem_image_of_mem _ hS) _ (mem_image_of_mem _ hS') h
  set τ := 1 - 1 / ρ with hτ
  have hτ0 : 0 < τ := by
    have : 1 / ρ < 1 := (div_lt_one (by linarith)).2 hρ1
    linarith
  obtain ⟨y0, hy0⟩ := exists_nat_ge (2 / (τ * (ε / 3)))
  set y := max (max z 2) y0 with hy_def
  have hy2 : 2 ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hzy : z ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hyR : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hy_big : 2 / (τ * y) ≤ ε / 3 := by
    have h1 : (y0 : ℝ) ≤ y := by exact_mod_cast le_max_right _ _
    have h2 := (div_le_iff₀ (by positivity : 0 < τ * (ε / 3))).1 (hy0.trans h1)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set Q := (range y).filter Nat.Prime with hQ_def
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hPQ : P ⊆ Q := fun p hp => by
    simp only [hP_def, hQ_def, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hzy, hp.2⟩
  have hR : ∀ p ∈ Q \ P, p.Prime := fun p hp => hQ p (mem_sdiff.1 hp).1
  have hwin := eventually_card_window_le hP hR disjoint_sdiff hc hρ' hε'
  rw [union_sdiff_of_subset hPQ] at hwin
  have hQM : 0 < (∏ p ∈ Q, p) * M := mul_pos (prod_pos fun p hp => (hQ p hp).pos) hM
  have hB := hasDensity_of_periodic hQM (S := {n | n ∈ C ∧ primeRatio Q n < c}) (fun n => by
    have hCk : ∀ k : ℕ, n ∈ C ↔ n + M * k ∈ C := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [ih, hC, mul_add, mul_one, add_assoc]
    simp only [Set.mem_setOf_eq]
    rw [mul_comm, ← hCk, primeRatio_add (fun p hp => dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p : ℕ => p) hp) M)])
  refine ⟨_, _, hB, ?_⟩
  filter_upwards [hwin, eventually_ge_atTop ⌈3 / ε⌉₊] with N hN hN1
  have hNε : 1 ≤ ε / 3 * N := by
    have h1 : (⌈3 / ε⌉₊ : ℝ) ≤ N := by exact_mod_cast hN1
    have h3 : 3 / ε ≤ N := le_trans (Nat.le_ceil _) h1
    rw [div_le_iff₀ hε] at h3
    linarith
  set A := {n : ℕ | n ∈ C ∧ (n.totient : ℝ) < c * n} with hA_def
  set B := {n | n ∈ C ∧ primeRatio Q n < c} with hB_def
  set U := {k | c ≤ primeRatio Q k ∧ primeRatio Q k < ρ * c} with hU_def
  set E := {n : ℕ | τ < ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ)} with hE_def
  rw [ncard_inter_Iio] at hN
  rw [ncard_inter_Iio, ncard_inter_Iio]
  set t : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors with p ∉ Q, (1 - 1 / (p : ℝ)) with ht_def
  have ht01 : ∀ n, 0 < t n ∧ t n ≤ 1 := by
    intro n
    have hpr : ∀ p ∈ n.primeFactors.filter (· ∉ Q), p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
    refine ⟨hpos _ hpr, Finset.prod_le_one₀ (fun p hp => (hpos {p} (by simpa using hpr p hp)).le.trans
      (by simp)) (fun p _ => ?_)⟩
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  have htail : ∀ n, 1 - t n ≤ ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) := by
    intro n
    refine le_trans (one_sub_prod_one_sub_le _ _ (fun p _ => by positivity) (fun p hp => ?_)) ?_
    · have : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).one_le
      rw [div_le_one (by linarith)]
      exact this
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_contra h
        push_neg at h
        exact hp.2 (mem_filter.2 ⟨mem_range.2 h, Nat.prime_of_mem_primeFactors hp.1⟩)
      · intros
        positivity
  have hBA : ∀ n, n ≠ 0 → n ∈ B → n ∈ A := by
    intro n hn hb
    simp only [hA_def, hB_def, Set.mem_setOf_eq] at hb ⊢
    refine ⟨hb.1, ?_⟩
    replace hb := hb.2
    rw [totient_split hQ hn]
    have hg := primeRatio_pos hQ n
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : primeRatio Q n * t n ≤ primeRatio Q n := mul_le_of_le_one_right hg.le (ht01 n).2
    calc (n : ℝ) * (primeRatio Q n * t n) ≤ n * primeRatio Q n :=
          mul_le_mul_of_nonneg_left h1 hnR.le
      _ < c * n := by rw [mul_comm]; exact mul_lt_mul_of_pos_right hb hnR
  have hAsub : ∀ n ∈ A, n ∈ B ∨ n ∈ U ∨ n ∈ E := by
    intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [hA_def] at hn
    by_cases hb : primeRatio Q n < c
    · exact Or.inl ⟨hn.1, hb⟩
    by_cases hu : primeRatio Q n < ρ * c
    · exact Or.inr (Or.inl ⟨not_lt.1 hb, hu⟩)
    right; right
    push_neg at hu
    have hA' : (n.totient : ℝ) < c * n := hn.2
    rw [totient_split hQ hn0] at hA'
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have h1 : primeRatio Q n * t n < c := by
      rw [mul_comm c] at hA'
      exact lt_of_mul_lt_mul_left hA' hnR.le
    have hg := primeRatio_pos hQ n
    have h2 : ρ * t n < 1 := by
      have h3 : ρ * (primeRatio Q n * t n) < ρ * c := mul_lt_mul_of_pos_left h1 (by linarith)
      have h4 : ρ * t n * primeRatio Q n < 1 * primeRatio Q n := by nlinarith
      exact lt_of_mul_lt_mul_right h4 hg.le
    have h5 : t n < 1 / ρ := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    show τ < ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ)
    linarith [htail n]
  have hab : (#{n ∈ range N | n ∈ A} : ℝ) ≤
      #{n ∈ range N | n ∈ B} + #{n ∈ range N | n ∈ U} + #{n ∈ range N | n ∈ E} := by
    have hsub : (range N).filter (· ∈ A) ⊆ ((range N).filter (· ∈ B) ∪
        (range N).filter (· ∈ U)) ∪ (range N).filter (· ∈ E) := by
      intro n hn
      rw [mem_filter] at hn
      rcases hAsub n hn.2 with h | h | h <;> simp [hn.1, h]
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  have hba : (#{n ∈ range N | n ∈ B} : ℝ) ≤ #{n ∈ range N | n ∈ A} + 1 := by
    have hsub : (range N).filter (· ∈ B) ⊆ insert 0 ((range N).filter (· ∈ A)) := by
      intro n hn
      rw [mem_filter] at hn
      by_cases h0 : n = 0
      · simp [h0]
      · exact mem_insert_of_mem (mem_filter.2 ⟨hn.1, hBA n h0 hn.2⟩)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    exact_mod_cast this
  have he : (#{n ∈ range N | n ∈ E} : ℝ) ≤ ε / 3 * N := by
    have hsum := sum_sum_primeFactors_inv_le N y hy2
    have h1 : (#{n ∈ range N | n ∈ E} : ℝ) * τ ≤
        ∑ n ∈ range N, ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) := by
      calc (#{n ∈ range N | n ∈ E} : ℝ) * τ = ∑ n ∈ (range N).filter (· ∈ E), τ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ (range N).filter (· ∈ E), ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) :=
            sum_le_sum fun n hn => le_of_lt (mem_filter.1 hn).2
        _ ≤ ∑ n ∈ range N, ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    have h2 : (#{n ∈ range N | n ∈ E} : ℝ) ≤ 2 * N / y / τ := by
      rw [le_div_iff₀ hτ0]
      linarith
    calc (#{n ∈ range N | n ∈ E} : ℝ) ≤ 2 * N / y / τ := h2
      _ = 2 / (τ * y) * N := by field_simp
      _ ≤ ε / 3 * N := mul_le_mul_of_nonneg_right hy_big (Nat.cast_nonneg _)
  have hu : (#{n ∈ range N | n ∈ U} : ℝ) ≤ 2 * (ε / 3) * N := by
    have hW : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ε / 3 := hz
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [abs_le]
  constructor <;> linarith

/-- **Schoenberg's theorem** (1936): the values of `φ(n)/n` have an asymptotic distribution; for
every real `c` the set `{n : φ(n) < c n}` has a natural density. Use it for the distribution
function of `φ(n)/n` (Erdős 50) or as a model for densities of sets defined by `∏_{p ∣ n} (1 - 1/p)`. -/
theorem hasDensity_totient_lt (c : ℝ) : ∃ α, {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity α := by
  simpa using hasDensity_totient_lt_inter (C := Set.univ) one_pos (fun _ => by simp) c

end AquiferMemo
