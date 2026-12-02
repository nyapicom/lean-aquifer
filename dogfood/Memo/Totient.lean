/-
Memo entries on the totient ratio φ(n)/n and sieving by finitely many primes (Aquifer dogfooding,
2026-12). From the proof of Erdős 50 `erdos_50_schoenberg` (dogfood/Erdos50Schoenberg.lean):
Schoenberg's theorem that `{n : φ(n) < c n}` has a natural density for every `c`; and from the proof of
Erdős 50 `erdos_50_singular` (dogfood/Erdos50Singular.lean): the self-similar decomposition of the
distribution of `φ(n)/n` by divisibility patterns, its continuity and pure singularity (Erdős 1939),
and elementary estimates over primes (Mertens' first theorem, upper bound). Apache-2.0.
-/
import AquiferMemo.Density
import AquiferMemo.Counting
import AquiferMemo.Singular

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

section Distribution

open MeasureTheory

/-! ### The self-similar decomposition -/

/-- `h_T = ∏_{p ∈ T} (1 - 1/p)`. -/
noncomputable def eulerProd (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ))

/-- `w_T = ∏_{p ∈ T} (p - 1)`. -/
noncomputable def totientProd (T : Finset ℕ) : ℝ := ∏ p ∈ T, ((p : ℝ) - 1)

/-- `n` with pattern `T` of divisibility by the primes of `P`, and `φ(n) < c n`. -/
def patternSet (P T : Finset ℕ) (c : ℝ) : Set ℕ :=
  {n | P.filter (· ∣ n) = T ∧ (n.totient : ℝ) < c * n}

theorem exists_hasDensity_patternSet {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) (c : ℝ) :
    ∃ α, (patternSet P T c).HasDensity α := by
  refine hasDensity_totient_lt_inter (C := {n | P.filter (· ∣ n) = T}) (M := ∏ p ∈ P, p)
    (prod_pos fun p hp => (hP p hp).pos) (fun n => ?_) c
  simp only [Set.mem_setOf_eq]
  rw [filter_congr fun q hq => (Nat.dvd_add_left (dvd_prod_of_mem (fun p : ℕ => p) hq)).symm]

/-- Divisibility of `p m` by a prime `q`, for a prime `p`. -/
theorem prime_dvd_mul_iff {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q ∣ p * m ↔ q = p ∨ q ∣ m := by
  rw [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq hp]

theorem not_mem_patternSet_zero (P T : Finset ℕ) (c : ℝ) : 0 ∉ patternSet P T c := by
  simp [patternSet]

open Classical in
/-- The density of `patternSet P T c`. -/
noncomputable def patternDensity (P T : Finset ℕ) (c : ℝ) : ℝ :=
  if h : ∃ α, (patternSet P T c).HasDensity α then h.choose else 0

theorem hasDensity_patternDensity {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) (c : ℝ) :
    (patternSet P T c).HasDensity (patternDensity P T c) := by
  have h := exists_hasDensity_patternSet hP T c
  rw [patternDensity, dif_pos h]
  exact h.choose_spec

/-- Multiplying by `p ∈ T` maps `Z_T(c) ∪ Z_{T∖p}(c/(1-1/p))` onto `Z_T(c)` (`Z = patternSet P`). -/
theorem patternSet_eq_image {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) {p : ℕ} (hp : p ∈ T)
    (c : ℝ) : patternSet P T c = (p * ·) '' (patternSet P T c ∪ patternSet P (T.erase p) (c / (1 - 1 / p))) := by
  have hpP := hTP hp
  have hpr := hP p hpP
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hk : (0 : ℝ) < 1 - 1 / p := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hp1
  have hpat : ∀ m, P.filter (· ∣ p * m) = insert p (P.filter (· ∣ m)) := by
    intro m
    ext q
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hq, hd⟩
      rcases (prime_dvd_mul_iff hpr (hP q hq)).1 hd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, hd⟩)
      · exact ⟨hpP, dvd_mul_right _ _⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hd _⟩
  -- the inequality for `p m` with `p ∤ m`
  have hineq : ∀ m : ℕ, ((p : ℝ) - 1) * m.totient < c * (p * m) ↔
      (m.totient : ℝ) < c / (1 - 1 / p) * m := by
    intro m
    have : c / (1 - 1 / p) = c * p / (p - 1) := by field_simp
    rw [this, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  ext n
  simp only [Set.mem_image, Set.mem_union, patternSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hpatn, hlt⟩
    have hpn : p ∣ n := (mem_filter.1 (hpatn ▸ hp : p ∈ P.filter (· ∣ n))).2
    obtain ⟨m, rfl⟩ := hpn
    refine ⟨m, ?_, rfl⟩
    by_cases hpm : p ∣ m
    · left
      have hpat' : P.filter (· ∣ m) = T := by
        rw [← hpatn, hpat, insert_eq_of_mem (mem_filter.2 ⟨hpP, hpm⟩)]
      refine ⟨hpat', ?_⟩
      rw [Nat.totient_mul_of_dvd hpm] at hlt
      push_cast at hlt
      have hp0 : (0 : ℝ) < p := by linarith
      nlinarith
    · right
      have hpat' : P.filter (· ∣ m) = T.erase p := by
        rw [← hpatn, hpat]
        exact (erase_insert (s := P.filter (· ∣ m)) (a := p) (fun h => hpm (mem_filter.1 h).2)).symm
      refine ⟨hpat', ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd hpr hpm] at hlt
      rw [← hineq]
      push_cast [hpr.one_le] at hlt
      exact hlt
  · rintro ⟨m, hm | hm, rfl⟩
    · obtain ⟨hpatm, hlt⟩ := hm
      have hpm : p ∣ m := (mem_filter.1 (hpatm ▸ hp : p ∈ P.filter (· ∣ m))).2
      refine ⟨by rw [hpat, insert_eq_of_mem (mem_filter.2 ⟨hpP, hpm⟩), hpatm], ?_⟩
      rw [Nat.totient_mul_of_dvd hpm]
      push_cast
      have hp0 : (0 : ℝ) < p := by linarith
      nlinarith
    · obtain ⟨hpatm, hlt⟩ := hm
      have hpm : ¬ p ∣ m := fun h =>
        (Finset.notMem_erase p T) (hpatm ▸ mem_filter.2 ⟨hpP, h⟩)
      refine ⟨by rw [hpat, hpatm, insert_erase hp], ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd hpr hpm]
      push_cast [hpr.one_le]
      exact (hineq m).2 hlt

theorem patternDensity_mul_sub_one {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) {p : ℕ} (hp : p ∈ T)
    (c : ℝ) : patternDensity P T c * ((p : ℝ) - 1) = patternDensity P (T.erase p) (c / (1 - 1 / p)) := by
  have hpr := hP p (hTP hp)
  have hdisj : Disjoint (patternSet P T c) (patternSet P (T.erase p) (c / (1 - 1 / p))) := by
    rw [Set.disjoint_left]
    rintro n ⟨h1, -⟩ ⟨h2, -⟩
    exact Finset.notMem_erase p T (h2 ▸ h1 ▸ hp)
  have h := hasDensity_image_mul (hasDensity_union (hasDensity_patternDensity hP T c)
    (hasDensity_patternDensity hP (T.erase p) (c / (1 - 1 / p))) hdisj) hpr.pos
  rw [← patternSet_eq_image hP hTP hp] at h
  have := hasDensity_unique (hasDensity_patternDensity hP T c) h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  rw [eq_div_iff hp0] at this
  linarith

/-- **Self-similarity of the totient ratio.** The density `D_T(c)` of the `n` with `φ(n) < c n` whose
primes in `P` are exactly `T` is `G(c / h_T) / w_T`, where `G = D_∅` (no prime of `P` divides `n`),
`h_T = ∏_{p ∈ T} (1 - 1/p)` and `w_T = ∏_{p ∈ T} (p - 1)`. -/
theorem patternDensity_eq {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hTP : T ⊆ P) (c : ℝ) :
    patternDensity P T c = patternDensity P ∅ (c / eulerProd T) / totientProd T := by
  classical
  induction T using Finset.induction_on generalizing c with
  | empty => simp [eulerProd, totientProd]
  | insert p T hpT ih =>
    have hpP : p ∈ P := hTP (mem_insert_self _ _)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hpP).one_lt
    have h := patternDensity_mul_sub_one hP hTP (mem_insert_self p T) c
    rw [erase_insert hpT, ih (fun q hq => hTP (mem_insert_of_mem hq))] at h
    have hk : (1 - 1 / (p : ℝ)) ≠ 0 := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 hp1
      linarith
    rw [div_div] at h
    rw [eulerProd, totientProd, prod_insert hpT, prod_insert hpT, ← eulerProd, ← totientProd]
    have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [mul_comm ((p : ℝ) - 1) (totientProd T), ← div_div, ← h]
    field_simp

/-- The distribution function of `φ(n)/n` on all of `ℝ`. -/
noncomputable def totientDist (c : ℝ) : ℝ := (AquiferMemo.hasDensity_totient_lt c).choose

theorem hasDensity_totientDist (c : ℝ) : {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity (totientDist c) :=
  (AquiferMemo.hasDensity_totient_lt c).choose_spec

theorem totientDist_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (c : ℝ) :
    totientDist c = ∑ T ∈ P.powerset, patternDensity P ∅ (c / eulerProd T) / totientProd T := by
  have hU : {n : ℕ | (n.totient : ℝ) < c * n} = ⋃ T ∈ P.powerset, patternSet P T c := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_powerset, patternSet, exists_prop]
    exact ⟨fun h => ⟨_, filter_subset _ _, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  have h := hasDensity_biUnion P.powerset (fun T _ => hasDensity_patternDensity hP T c) (by
    intro T _ T' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro n ⟨h1, -⟩ ⟨h2, -⟩
    exact hne (h1.symm.trans h2))
  rw [← hU] at h
  rw [hasDensity_unique (hasDensity_totientDist c) h]
  exact sum_congr rfl fun T eulerProd => patternDensity_eq hP (mem_powerset.1 eulerProd) c

theorem totientDist_mono : Monotone totientDist := by
  intro c c' hcc'
  refine Set.HasDensity.mono (fun n hn => ?_) (hasDensity_totientDist c) (hasDensity_totientDist c')
  simp only [Set.mem_setOf_eq] at hn ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem patternDensity_empty_mono {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Monotone (patternDensity P ∅) := by
  intro c c' hcc'
  refine Set.HasDensity.mono (fun n hn => ?_) (hasDensity_patternDensity hP ∅ c) (hasDensity_patternDensity hP ∅ c')
  simp only [patternSet, Set.mem_setOf_eq] at hn ⊢
  exact ⟨hn.1, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- **Markov for densities.** If every `n ∈ S` has `Σ_{p ∣ n, p ≥ y} 1/p > t`, the density of `S`
is at most `2/(y t)`. -/
theorem density_le_of_sum_inv {S : Set ℕ} {α : ℝ} (hS : S.HasDensity α) {y : ℕ} (hy : 2 ≤ y)
    {t : ℝ} (ht : 0 < t)
    (hsub : ∀ n ∈ S, t < ∑ p ∈ n.primeFactors with y ≤ p, (1 / (p : ℝ))) :
    α ≤ 2 / (y * t) := by
  classical
  rw [AquiferMemo.hasDensity_iff_tendsto] at hS
  refine le_of_tendsto hS ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hy' : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  rw [AquiferMemo.ncard_inter_Iio, div_le_iff₀ hM']
  have hsum := AquiferMemo.sum_sum_primeFactors_inv_le M y hy
  have h1 : (#{n ∈ range M | n ∈ S} : ℝ) * t ≤
      ∑ n ∈ range M, ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) := by
    calc (#{n ∈ range M | n ∈ S} : ℝ) * t = ∑ n ∈ (range M).filter (· ∈ S), t := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (range M).filter (· ∈ S), ∑ p ∈ n.primeFactors with y ≤ p, 1 / (p : ℝ) :=
          sum_le_sum fun n hn => le_of_lt (hsub n (mem_filter.1 hn).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  have h2 : (#{n ∈ range M | n ∈ S} : ℝ) * t * y ≤ 2 * M := by
    have := le_trans h1 hsum
    rwa [le_div_iff₀ hy'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- `Φ(c) ≤ 2 / log(1/c)` for `0 < c < 1` (Markov on `Σ_{p ∣ n} 1/p`): no atom at `0`. -/
theorem totientDist_le_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : totientDist c ≤ 2 / Real.log (1 / c) := by
  have hL : 0 < Real.log (1 / c) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hc0, hc1⟩)
  have h := density_le_of_sum_inv (hasDensity_totientDist c) le_rfl (half_pos hL) ?_
  · convert h using 1
    push_cast
    ring
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [AquiferMemo.totient_eq_mul_prod, mul_comm c] at hn
  have hprod : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) < c := lt_of_mul_lt_mul_left hn hnR.le
  have hfac : ∀ p ∈ n.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℝ) < 1 - 1 / p := fun p hp => by
    have := hfac p hp
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hlog : Real.log (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ n.primeFactors, Real.log (1 - 1 / (p : ℝ)) :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  have hterm : ∀ p ∈ n.primeFactors, -(2 * (1 / (p : ℝ))) ≤ Real.log (1 - 1 / (p : ℝ)) := by
    intro p hp
    have h2 := hfac p hp
    have h1 := Real.one_sub_inv_le_log_of_pos (hpos p hp)
    have hq0 : 0 < 1 / (p : ℝ) := by positivity
    have hq : 1 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + 2 * (1 / p) := by
      rw [inv_le_iff_one_le_mul₀ (hpos p hp)]
      nlinarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_neg_distrib, ← mul_sum, ← hlog] at hsum
  have hlt := Real.log_lt_log (prod_pos hpos) hprod
  have : Real.log (1 / c) = - Real.log c := by rw [one_div, Real.log_inv]
  have hfil : n.primeFactors.filter (2 ≤ ·) = n.primeFactors :=
    filter_true_of_mem fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  rw [hfil]
  push_cast
  linarith

/-- Tail of `G = D_∅` when `P` holds the primes below `N`: `G(1 - η) ≤ 2/(N η)`. -/
theorem patternDensity_empty_tail {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    patternDensity ((Finset.range N).filter Nat.Prime) ∅ (1 - η) ≤ 2 / (N * η) := by
  have hP : ∀ p ∈ (Finset.range N).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  refine density_le_of_sum_inv (hasDensity_patternDensity hP ∅ (1 - η)) hN hη fun n hn => ?_
  obtain ⟨hpat, hlt⟩ := hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hbig : ∀ p ∈ n.primeFactors, N ≤ p := by
    intro p hp
    by_contra h
    push_neg at h
    have : p ∈ ((Finset.range N).filter Nat.Prime).filter (· ∣ n) :=
      mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 h, Nat.prime_of_mem_primeFactors hp⟩,
        Nat.dvd_of_mem_primeFactors hp⟩
    rw [hpat] at this
    simp at this
  rw [filter_true_of_mem hbig]
  rw [AquiferMemo.totient_eq_mul_prod, mul_comm (1 - η)] at hlt
  have hprod := lt_of_mul_lt_mul_left hlt hnR.le
  have h := AquiferMemo.one_sub_prod_one_sub_le n.primeFactors (fun p => 1 / (p : ℝ))
    (fun p _ => by positivity) (fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      rw [div_le_one (by linarith)]; exact this)
  linarith

/-! ### Values outside `(0, 1]` and the total weights -/

theorem patternSet_of_nonpos (P T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) : patternSet P T c = ∅ := by
  ext n
  simp only [patternSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _
  nlinarith [Nat.cast_nonneg (α := ℝ) n.totient, Nat.cast_nonneg (α := ℝ) n]

theorem patternSet_of_one_lt (P T : Finset ℕ) {c c' : ℝ} (hc : 1 < c) (hc' : 1 < c') :
    patternSet P T c = patternSet P T c' := by
  have key : ∀ d : ℝ, 1 < d → ∀ n : ℕ, (n.totient : ℝ) < d * n ↔ n ≠ 0 := by
    intro d hd n
    constructor
    · rintro h rfl
      simp at h
    · intro hn
      have h1 : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
  ext n
  simp only [patternSet, Set.mem_setOf_eq, key c hc, key c' hc']

theorem patternDensity_of_nonpos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) :
    patternDensity P T c = 0 := by
  have h := hasDensity_patternDensity hP T c
  rw [patternSet_of_nonpos P T hc] at h
  exact hasDensity_unique h (Set.HasDensity.empty _)

theorem patternDensity_of_one_lt {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) {c : ℝ} (hc : 1 < c) :
    patternDensity P T c = patternDensity P T 2 := by
  have h := hasDensity_patternDensity hP T c
  rw [patternSet_of_one_lt P T hc (by norm_num : (1 : ℝ) < 2)] at h
  exact hasDensity_unique h (hasDensity_patternDensity hP T 2)

theorem totientDist_of_nonpos {c : ℝ} (hc : c ≤ 0) : totientDist c = 0 := by
  have h := hasDensity_totientDist c
  have : {n : ℕ | (n.totient : ℝ) < c * n} = ∅ := by
    simpa [patternSet] using patternSet_of_nonpos ∅ ∅ hc
  rw [this] at h
  exact hasDensity_unique h (Set.HasDensity.empty _)

theorem totientDist_two : totientDist 2 = 1 := by
  have hset : {n : ℕ | (n.totient : ℝ) < 2 * n} = {n | n ≠ 0} := by
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro h rfl
      simp at h
    · intro hn
      have h1 : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
  have h := hasDensity_union (hasDensity_totientDist 2) (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0))
    (by rw [hset]; simp)
  rw [hset, show {n : ℕ | n ≠ 0} ∪ {0} = Set.univ by ext n; by_cases n = 0 <;> simp_all, add_zero] at h
  exact hasDensity_unique h Set.HasDensity.univ_nat_hasDensity_one

theorem eulerProd_pos {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : 0 < eulerProd T := by
  refine prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
  have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith

theorem eulerProd_le_one {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : eulerProd T ≤ 1 := by
  refine prod_le_one₀ (fun p hp => ?_) (fun p _ => ?_)
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

theorem one_le_totientProd {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime) : 1 ≤ totientProd T := by
  refine one_le_prod₀ fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
  linarith

/-- `Σ_{T ⊆ P} 1/w_T = ∏_{p ∈ P} p/(p-1) = 1/h_P`. -/
theorem sum_inv_totientProd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, 1 / totientProd T = 1 / eulerProd P := by
  have h1 : ∀ T ∈ P.powerset, 1 / totientProd T = ∏ p ∈ T, 1 / ((p : ℝ) - 1) := by
    intro T _
    rw [totientProd, one_div, ← prod_inv_distrib]
    simp only [one_div]
  rw [sum_congr rfl h1, ← prod_one_add, eulerProd, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `G(2) = d{n : no prime of P divides n} = h_P`. -/
theorem patternDensity_empty_two {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : patternDensity P ∅ 2 = eulerProd P := by
  have h := totientDist_eq_sum hP 2
  rw [totientDist_two] at h
  have h2 : ∀ T ∈ P.powerset, patternDensity P ∅ (2 / eulerProd T) / totientProd T = patternDensity P ∅ 2 * (1 / totientProd T) := by
    intro T hT'
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
    rw [patternDensity_of_one_lt hP ∅ (by
      rw [lt_div_iff₀ (eulerProd_pos hTp)]; linarith [eulerProd_le_one hTp])]
    ring
  rw [sum_congr rfl h2, ← mul_sum, sum_inv_totientProd hP] at h
  have := eulerProd_pos hP
  field_simp at h
  linarith

/-! ### Right limits -/

theorem rightLim_totientDist_of_neg {x : ℝ} (hx : x < 0) : Function.rightLim totientDist x = 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with c hc using (totientDist_of_nonpos hc.2.le).symm

theorem rightLim_patternDensity_of_neg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {x : ℝ} (hx : x < 0) :
    Function.rightLim (patternDensity P ∅) x = 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with c hc using (patternDensity_of_nonpos hP ∅ hc.2.le).symm

theorem rightLim_patternDensity_of_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    Function.rightLim (patternDensity P ∅) x = eulerProd P := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c (hc : x < c)
  rw [patternDensity_of_one_lt hP ∅ (by linarith), patternDensity_empty_two hP]

theorem rightLim_patternDensity_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    0 ≤ Function.rightLim (patternDensity P ∅) x :=
  le_trans (by rw [patternDensity_of_nonpos hP ∅ (min_le_right x 0)])
    ((patternDensity_empty_mono hP).le_rightLim (min_le_left x 0))

theorem rightLim_patternDensity_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    Function.rightLim (patternDensity P ∅) x ≤ eulerProd P := by
  have := (patternDensity_empty_mono hP).rightLim_le_leftLim (lt_add_one (max x 1))
  refine le_trans ((patternDensity_empty_mono hP).rightLim (le_max_left x 1) |>.trans this) ?_
  exact ((patternDensity_empty_mono hP).leftLim_le le_rfl).trans (by
    rw [patternDensity_of_one_lt hP ∅ (by linarith [le_max_right x 1]), patternDensity_empty_two hP])

theorem tendsto_div_nhdsGT {x h : ℝ} (hh : 0 < h) :
    Tendsto (fun c : ℝ => c / h) (𝓝[>] x) (𝓝[>] (x / h)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.div_const h).tendsto x |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : x < c)
  exact div_lt_div_of_pos_right hc hh

theorem rightLim_totientDist_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    Function.rightLim totientDist x =
      ∑ T ∈ P.powerset, Function.rightLim (patternDensity P ∅) (x / eulerProd T) / totientProd T := by
  have hfun : totientDist = fun c => ∑ T ∈ P.powerset, patternDensity P ∅ (c / eulerProd T) / totientProd T :=
    funext (totientDist_eq_sum hP)
  rw [hfun]
  refine rightLim_eq_of_tendsto (tendsto_finsetSum _ fun T hT' => ?_)
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
  exact (((patternDensity_empty_mono hP).tendsto_rightLim _).comp (tendsto_div_nhdsGT (eulerProd_pos hTp))).div_const _

/-! ### Measures -/

/-- The Stieltjes measure of `Φ` (right limits). -/
noncomputable def totientDistMeasure : Measure ℝ := totientDist_mono.stieltjesFunction.measure

/-- The Stieltjes measure of `G = D_∅`: the distribution of `φ(k)/k` over the `k` free of the primes
of `P`, scaled by their density `h_P`. -/
noncomputable def coprimeMeasure {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Measure ℝ :=
  (patternDensity_empty_mono hP).stieltjesFunction.measure

instance : IsFiniteMeasure totientDistMeasure := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := 1) _ fun x => ?_
  rw [Monotone.stieltjesFunction_eq]
  have h0 : 0 ≤ Function.rightLim totientDist x :=
    le_trans (by rw [totientDist_of_nonpos (min_le_right x 0)]) (totientDist_mono.le_rightLim (min_le_left x 0))
  have h1 : Function.rightLim totientDist x ≤ 1 := by
    have := totientDist_mono.rightLim_le_leftLim (lt_add_one (max x 2))
    refine le_trans (totientDist_mono.rightLim (le_max_left x 2) |>.trans this) ?_
    refine (totientDist_mono.leftLim_le le_rfl).trans ?_
    have h2 := totientDist_eq_sum (P := ∅) (by simp) (max x 2 + 1)
    simp only [powerset_empty, sum_singleton, eulerProd, totientProd, prod_empty, div_one] at h2
    rw [h2, patternDensity_of_one_lt (by simp) ∅ (by linarith [le_max_right x 2]), patternDensity_empty_two (by simp)]
    simp [eulerProd]
  rw [abs_le]
  constructor <;> linarith

instance {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : IsFiniteMeasure (coprimeMeasure hP) := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := 1) _ fun x => ?_
  rw [Monotone.stieltjesFunction_eq, abs_le]
  have := rightLim_patternDensity_nonneg hP x
  have := rightLim_patternDensity_le hP x
  have := eulerProd_le_one hP
  constructor <;> linarith

theorem tendsto_stieltjes_totientDist_atBot : Tendsto totientDist_mono.stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [Monotone.stieltjesFunction_eq, rightLim_totientDist_of_neg hx]

theorem tendsto_stieltjes_patternDensity_atBot {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (patternDensity_empty_mono hP).stieltjesFunction atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  rw [Monotone.stieltjesFunction_eq, rightLim_patternDensity_of_neg hP hx]

theorem coprimeMeasure_Iic {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    coprimeMeasure hP (Set.Iic x) = ENNReal.ofReal (Function.rightLim (patternDensity P ∅) x) := by
  rw [coprimeMeasure, StieltjesFunction.measure_Iic _ (tendsto_stieltjes_patternDensity_atBot hP), sub_zero,
    Monotone.stieltjesFunction_eq]

theorem coprimeMeasure_Ioc {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (a b : ℝ) :
    coprimeMeasure hP (Set.Ioc a b) =
      ENNReal.ofReal (Function.rightLim (patternDensity P ∅) b - Function.rightLim (patternDensity P ∅) a) := by
  rw [coprimeMeasure, StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq,
    Monotone.stieltjesFunction_eq]

theorem coprimeMeasure_univ {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : coprimeMeasure hP Set.univ = ENNReal.ofReal (eulerProd P) := by
  have htop : Tendsto (patternDensity_empty_mono hP).stieltjesFunction atTop (𝓝 (eulerProd P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Monotone.stieltjesFunction_eq, rightLim_patternDensity_of_one_le hP hx]
  rw [coprimeMeasure, StieltjesFunction.measure_univ _ (tendsto_stieltjes_patternDensity_atBot hP) htop, sub_zero]

theorem coprimeMeasure_Ioi_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : coprimeMeasure hP (Set.Ioi 1) = 0 := by
  have : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc (1 : ℝ) (1 + n) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨n, hx, -⟩
      exact hx
  rw [this]
  refine measure_iUnion_null fun n => ?_
  rw [coprimeMeasure_Ioc, rightLim_patternDensity_of_one_le hP le_rfl, rightLim_patternDensity_of_one_le hP (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith), sub_self, ENNReal.ofReal_zero]

theorem totientDistMeasure_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    totientDistMeasure = ∑ T ∈ P.powerset, ENNReal.ofReal (1 / totientProd T) • (coprimeMeasure hP).map (fun x => eulerProd T * x) := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [totientDistMeasure, StieltjesFunction.measure_Iic _ tendsto_stieltjes_totientDist_atBot, sub_zero,
    Monotone.stieltjesFunction_eq, rightLim_totientDist_eq_sum hP, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.ofReal_sum_of_nonneg (fun T hT' => div_nonneg (rightLim_patternDensity_nonneg hP _)
      (zero_le_one.trans (one_le_totientProd fun p hp => hP p (mem_powerset.1 hT' hp))))]
  refine sum_congr rfl fun T hT' => ?_
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_powerset.1 hT' hp)
  have hh := eulerProd_pos hTp
  rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) measurableSet_Iic,
    show (fun x => eulerProd T * x) ⁻¹' Set.Iic x = Set.Iic (x / eulerProd T) by
      ext c; simp [le_div_iff₀ hh, mul_comm], coprimeMeasure_Iic, smul_eq_mul, ← ENNReal.ofReal_mul (by
        have := one_le_totientProd hTp; positivity), div_eq_mul_one_div _ (totientProd T), mul_comm]

theorem totientDist_nonneg (c : ℝ) : 0 ≤ totientDist c := (hasDensity_totientDist c).nonneg

/-- **No atoms**: the jump of `Φ` at `c > 0` is at most `h_P`, for every finite set `P` of primes
(the copies of `λ` meet `c` at the distinct points `c / h_T`). -/
theorem jump_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {c : ℝ} (hc : 0 < c) :
    Function.rightLim totientDist c - Function.leftLim totientDist c ≤ eulerProd P := by
  classical
  have hTp : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT' p hp => hP p (mem_powerset.1 hT' hp)
  obtain ⟨ρ, hρ1, hρ⟩ := AquiferMemo.exists_ratio_gap (P.powerset.image eulerProd) (by
    intro x hx
    obtain ⟨T, hT', rfl⟩ := mem_image.1 hx
    exact eulerProd_pos (hTp T hT'))
  set a := c / ρ with ha
  have hac : a < c := div_lt_self hc hρ1
  have h1 : Function.rightLim totientDist c - Function.leftLim totientDist c ≤ (totientDistMeasure (Set.Ioc a c)).toReal := by
    rw [totientDistMeasure, StieltjesFunction.measure_Ioc, Monotone.stieltjesFunction_eq,
      Monotone.stieltjesFunction_eq, ENNReal.toReal_ofReal (sub_nonneg.2 (totientDist_mono.rightLim hac.le))]
    linarith [totientDist_mono.rightLim_le_leftLim hac]
  refine h1.trans ?_
  have hpre : ∀ T ∈ P.powerset, (fun x => eulerProd T * x) ⁻¹' Set.Ioc a c =
      Set.Ioc (a / eulerProd T) (c / eulerProd T) := by
    intro T hT'
    have hh := eulerProd_pos (hTp T hT')
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, div_lt_iff₀ hh, le_div_iff₀ hh, mul_comm x]
  have hdisj : (P.powerset : Set (Finset ℕ)).PairwiseDisjoint
      fun T => Set.Ioc (a / eulerProd T) (c / eulerProd T) := by
    have key : ∀ T ∈ P.powerset, ∀ T' ∈ P.powerset, eulerProd T < eulerProd T' →
        Disjoint (Set.Ioc (a / eulerProd T) (c / eulerProd T)) (Set.Ioc (a / eulerProd T') (c / eulerProd T')) := by
      intro T hT' T' hT'' hlt
      have hh := eulerProd_pos (hTp T hT')
      have hh' := eulerProd_pos (hTp T' hT'')
      have hgap := hρ _ (mem_image_of_mem _ hT') _ (mem_image_of_mem _ hT'') hlt
      rw [Set.disjoint_left]
      rintro x ⟨hx1, -⟩ ⟨-, hx2⟩
      have : c / eulerProd T' ≤ a / eulerProd T := by
        rw [ha, div_div, div_le_div_iff₀ hh' (by positivity)]
        nlinarith
      linarith
    intro T hT' T' hT'' hne
    rcases lt_trichotomy (eulerProd T) (eulerProd T') with h | h | h
    · exact key T hT' T' hT'' h
    · exact absurd (AquiferMemo.prod_one_sub_inv_injOn (hTp T hT') (hTp T' hT'') h) hne
    · exact (key T' hT'' T hT' h).symm
  have h2 : totientDistMeasure (Set.Ioc a c) ≤ coprimeMeasure hP Set.univ := by
    rw [totientDistMeasure_eq_sum hP, FunLike.coe_sum, Finset.sum_apply]
    calc ∑ T ∈ P.powerset,
          (ENNReal.ofReal (1 / totientProd T) • (coprimeMeasure hP).map (fun x => eulerProd T * x)) (Set.Ioc a c)
        ≤ ∑ T ∈ P.powerset, coprimeMeasure hP (Set.Ioc (a / eulerProd T) (c / eulerProd T)) := by
          refine sum_le_sum fun T hT' => ?_
          rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) measurableSet_Ioc,
            hpre T hT', smul_eq_mul]
          refine mul_le_of_le_one_left zero_le ?_
          rw [ENNReal.ofReal_le_one, div_le_one (by linarith [one_le_totientProd (hTp T hT')])]
          exact one_le_totientProd (hTp T hT')
      _ = coprimeMeasure hP (⋃ T ∈ P.powerset, Set.Ioc (a / eulerProd T) (c / eulerProd T)) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)).symm
      _ ≤ coprimeMeasure hP Set.univ := measure_mono (Set.subset_univ _)
  rw [coprimeMeasure_univ] at h2
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (eulerProd_pos hP).le] at this

theorem leftLim_totientDist_of_nonpos {x : ℝ} (hx : x ≤ 0) : Function.leftLim totientDist x = 0 := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c (hc : c < x)
  exact (totientDist_of_nonpos (by linarith)).symm

theorem rightLim_totientDist_zero : Function.rightLim totientDist 0 = 0 := by
  refine rightLim_eq_of_tendsto ?_
  have hlog : Tendsto (fun c : ℝ => 2 / Real.log (1 / c)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => Real.log (1 / c)) (𝓝[>] 0) atTop := by
      simp only [one_div, Real.log_inv]
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact tendsto_const_nhds.div_atTop this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Eventually.of_forall totientDist_nonneg
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with c hc using totientDist_le_log hc.1 hc.2

theorem totientDist_continuous : Continuous totientDist := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [totientDist_mono.continuousAt_iff_leftLim_eq_rightLim]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [leftLim_totientDist_of_nonpos hx.le, rightLim_totientDist_of_neg hx]
  · rw [leftLim_totientDist_of_nonpos le_rfl, rightLim_totientDist_zero]
  · refine le_antisymm (totientDist_mono.leftLim_le_rightLim le_rfl) (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨z, hz⟩ := AquiferMemo.exists_prod_primes_le hε
    have := jump_le (P := (range z).filter Nat.Prime) (fun p hp => (mem_filter.1 hp).2) hx
    rw [eulerProd] at this
    linarith

/-! ### Estimates over primes -/

/-- **Mertens' first theorem, upper bound** (elementary): `Σ_{p ≤ n} log p / p ≤ log n + 2`, from
`Σ_{p ≤ n} log p ⌊n/p⌋ ≤ log n!` and `∏_{p ≤ n} p ≤ 4^n`. -/
theorem sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p ≤ Real.log n + 2 := by
  classical
  set Q := (range (n + 1)).filter Nat.Prime with hQ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : ∀ m < n, (m + 1).primeFactors = Q.filter (· ∣ m + 1) := by
    intro m hm
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, hQ, mem_range]
    constructor
    · rintro ⟨hp, hd, -⟩
      exact ⟨⟨by have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega, hp⟩, hd⟩
    · rintro ⟨⟨-, hp⟩, hd⟩
      exact ⟨hp, hd, Nat.succ_ne_zero m⟩
  have hlogm : ∀ m < n, ∑ p ∈ Q.filter (· ∣ m + 1), Real.log p ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    rw [← hfac m hm, ← Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Real.log_le_log (prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
    have := Nat.le_of_dvd (Nat.succ_pos m) (Nat.prod_primeFactors_dvd (m + 1))
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have h1 : ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) ≤ Real.log ((n.factorial : ℕ) : ℝ) := by
    have hcount : ∀ p ∈ Q, ((n / p : ℕ) : ℝ) = ∑ m ∈ range n, if p ∣ m + 1 then (1 : ℝ) else 0 := by
      intro p _
      rw [← Nat.card_multiples n p, sum_boole]
    calc ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ)
        = ∑ m ∈ range n, ∑ p ∈ Q.filter (· ∣ m + 1), Real.log p := by
          have e1 : ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) =
              ∑ p ∈ Q, ∑ m ∈ range n, if p ∣ m + 1 then Real.log p else 0 :=
            sum_congr rfl fun p hp => by
              rw [hcount p hp, mul_sum]
              exact sum_congr rfl fun m _ => by split_ifs <;> simp
          rw [e1, sum_comm]
          exact sum_congr rfl fun m _ => (sum_filter _ _).symm
      _ ≤ ∑ m ∈ range n, Real.log ((m + 1 : ℕ) : ℝ) :=
          sum_le_sum fun m hm => hlogm m (mem_range.1 hm)
      _ = Real.log ((n.factorial : ℕ) : ℝ) := by
          rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
            Real.log_prod (fun m _ => by positivity)]
  have h2 : ∑ p ∈ Q, Real.log p ≤ n * Real.log 4 := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.1 hp).2.ne_zero), ← Real.log_pow]
    refine Real.log_le_log (prod_pos fun p hp => by exact_mod_cast (mem_filter.1 hp).2.pos) ?_
    have := primorial_le_four_pow n
    rw [primorial] at this
    rw [← Nat.cast_prod, ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact Nat.cast_le.2 this
  have h3 : Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have h4 : ∀ p ∈ Q, (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.pos
    rw [div_le_iff₀ hp0]
    have h := Nat.lt_div_mul_add (a := n) (mem_filter.1 hp).2.pos
    have : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
    nlinarith
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have h5 : (n : ℝ) * ∑ p ∈ Q, Real.log p / p ≤
      ∑ p ∈ Q, Real.log p * (((n / p : ℕ) : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    calc (n : ℝ) * (Real.log p / p) = Real.log p * (n / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4 p hp) hlp
  have h6 : ∑ p ∈ Q, Real.log p * (((n / p : ℕ) : ℝ) + 1) =
      ∑ p ∈ Q, Real.log p * ((n / p : ℕ) : ℝ) + ∑ p ∈ Q, Real.log p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have : (n : ℝ) * ∑ p ∈ Q, Real.log p / p ≤ n * (Real.log n + 2) := by nlinarith
  exact le_of_mul_le_mul_left this hnR

/-- `Σ_{T ⊆ Q} (1/w_T) Σ_{p ∈ T} g(p) = (1/h_Q) Σ_{p ∈ Q} g(p)/p`: under the weights `1/w_T`
(the density of `n` whose primes in `Q` are `T`), each `p` lies in `T` with probability `1/p`. -/
theorem sum_inv_totientProd_mul_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (g : ℕ → ℝ) :
    ∑ T ∈ Q.powerset, 1 / totientProd T * ∑ p ∈ T, g p = 1 / eulerProd Q * ∑ p ∈ Q, g p / p := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q hq ih =>
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q (mem_insert_self _ _)).two_le
    have hins : ∀ T ∈ Q.powerset, 1 / totientProd (insert q T) * ∑ p ∈ insert q T, g p =
        1 / (q - 1) * (g q * (1 / totientProd T) + 1 / totientProd T * ∑ p ∈ T, g p) := by
      intro T hT'
      have hqT : q ∉ T := fun h => hq (mem_powerset.1 hT' h)
      rw [totientProd, prod_insert hqT, ← totientProd, sum_insert hqT]
      have := one_le_totientProd (fun p hp => hQ' p (mem_powerset.1 hT' hp))
      have : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hTi : eulerProd (insert q Q) = (1 - 1 / (q : ℝ)) * eulerProd Q := by rw [eulerProd, eulerProd, prod_insert hq]
    rw [sum_powerset_insert hq, sum_congr rfl hins, ← mul_sum, sum_add_distrib, ← mul_sum,
      sum_inv_totientProd hQ', ih hQ', hTi, sum_insert hq]
    have := eulerProd_pos hQ'
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    have : (1 - 1 / (q : ℝ)) ≠ 0 := by
      have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    field_simp
    ring

/-- **Markov over divisibility patterns**: the weight of the `T ⊆ Q` with `Σ_{p ∈ T} g(p) > A` is at
most `(1/h_Q) Σ_{p ∈ Q} g(p)/p / A`. -/
theorem sum_inv_totientProd_bad_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    {A : ℝ} (hA : 0 < A) :
    ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / totientProd T ≤ 1 / eulerProd Q * (∑ p ∈ Q, g p / p) / A := by
  have hw : ∀ T ∈ Q.powerset, 0 ≤ 1 / totientProd T := fun T hT' =>
    div_nonneg zero_le_one (zero_le_one.trans (one_le_totientProd fun p hp => hQ p (mem_powerset.1 hT' hp)))
  calc ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / totientProd T
      ≤ ∑ T ∈ Q.powerset with A < ∑ p ∈ T, g p, 1 / totientProd T * ((∑ p ∈ T, g p) / A) :=
        sum_le_sum fun T hT' => le_mul_of_one_le_right (hw T (mem_filter.1 hT').1)
          ((one_le_div hA).2 (mem_filter.1 hT').2.le)
    _ ≤ ∑ T ∈ Q.powerset, 1 / totientProd T * ((∑ p ∈ T, g p) / A) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT' _ =>
          mul_nonneg (hw T hT') (div_nonneg (sum_nonneg fun p _ => hg p) hA.le)
    _ = 1 / eulerProd Q * (∑ p ∈ Q, g p / p) / A := by
        simp_rw [← mul_div_assoc]
        rw [← sum_div, sum_inv_totientProd_mul_sum hQ]

/-- `1/h_{P_y} = ∏_{p < y} p/(p-1) ≤ y - 1`. -/
theorem inv_eulerProd_primesBelow_le (y : ℕ) (hy : 2 ≤ y) :
    1 / eulerProd ((range y).filter Nat.Prime) ≤ y - 1 := by
  induction y, hy using Nat.le_induction with
  | base => norm_num [eulerProd, show (range 2).filter Nat.Prime = ∅ by decide]
  | succ y hy ih =>
    have hP : ∀ p ∈ (range y).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
    have hpos := eulerProd_pos hP
    have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
    rw [range_add_one, filter_insert]
    split_ifs with hp
    · have hy' : y ∉ (range y).filter Nat.Prime := by simp
      rw [eulerProd, prod_insert hy', ← eulerProd]
      have hk : 0 < 1 - 1 / (y : ℝ) := by
        have : 1 / (y : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        linarith
      have h1 : 1 / ((1 - 1 / (y : ℝ)) * eulerProd ((range y).filter Nat.Prime)) =
          y / (y - 1) * (1 / eulerProd ((range y).filter Nat.Prime)) := by
        have : (y : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [h1]
      calc (y : ℝ) / (y - 1) * (1 / eulerProd ((range y).filter Nat.Prime)) ≤ y / (y - 1) * (y - 1) :=
            mul_le_mul_of_nonneg_left ih (div_nonneg (by linarith) (by linarith))
        _ = ((y + 1 : ℕ) : ℝ) - 1 := by
            have : (y : ℝ) - 1 ≠ 0 := by linarith
            field_simp
            push_cast
            ring
    · push_cast
      linarith

/-- `Σ_{T ⊆ P_y} 1/∏_{p ∈ T} p = ∏_{p < y} (1 + 1/p) ≤ y - 1`. -/
theorem sum_inv_prod_le (y : ℕ) (hy : 2 ≤ y) :
    ∑ T ∈ ((range y).filter Nat.Prime).powerset, 1 / ∏ p ∈ T, (p : ℝ) ≤ y - 1 := by
  have hP : ∀ p ∈ (range y).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h1 : ∀ T ∈ ((range y).filter Nat.Prime).powerset,
      1 / ∏ p ∈ T, (p : ℝ) = ∏ p ∈ T, 1 / (p : ℝ) := by
    intro T _
    rw [one_div, ← prod_inv_distrib]
    simp only [one_div]
  rw [sum_congr rfl h1, ← prod_one_add]
  refine le_trans ?_ (inv_eulerProd_primesBelow_le y hy)
  rw [eulerProd, one_div, ← prod_inv_distrib]
  refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hk : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [le_inv_comm₀ (by positivity) hk, inv_eq_one_div, le_div_iff₀ (by positivity)]
  have : 0 < 1 / (p : ℝ) := by positivity
  nlinarith

/-- `1 - 1/p ≥ exp(-2/p)` for `p ≥ 2`. -/
theorem exp_le_one_sub_inv {p : ℝ} (hp : 2 ≤ p) : Real.exp (-(2 * (1 / p))) ≤ 1 - 1 / p := by
  have hk : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [← Real.exp_log hk, Real.exp_le_exp]
  have h1 := Real.one_sub_inv_le_log_of_pos hk
  have hq0 : 0 < 1 / p := by positivity
  have hq : 1 / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have : (1 - 1 / p)⁻¹ ≤ 1 + 2 * (1 / p) := by
    rw [inv_le_iff_one_le_mul₀ hk]
    nlinarith
  linarith

/-- `∏_{y ≤ p < y^8} (1 - 1/p) ≥ e^{-18}` once `log y ≥ 2`: `Σ_{y ≤ p < y^8} 1/p ≤ 9`. -/
theorem eulerProd_large_primes_ge {y : ℕ} (hy : 2 ≤ Real.log y) :
    Real.exp (-18) ≤ eulerProd (((range (y ^ 8)).filter Nat.Prime).filter (y ≤ ·)) := by
  set R := ((range (y ^ 8)).filter Nat.Prime).filter (y ≤ ·) with hR
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => (mem_filter.1 (mem_filter.1 hp).1).2
  have hy1 : (1 : ℝ) < y := by
    by_contra h
    push_neg at h
    have : Real.log y ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h
    linarith
  have hy0 : 1 ≤ y := by exact_mod_cast hy1.le
  have hlogy : 0 < Real.log y := by linarith
  -- Σ_R 1/p ≤ (1/log y) Σ_{p < y^8} log p / p ≤ 9
  have hsum : ∑ p ∈ R, 1 / (p : ℝ) ≤ 9 := by
    have h1 : ∀ p ∈ R, 1 / (p : ℝ) ≤ (Real.log p / p) / Real.log y := by
      intro p hp
      have hyp : y ≤ p := (mem_filter.1 hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hRp p hp).pos
      have : Real.log y ≤ Real.log p := Real.log_le_log (by positivity) (by exact_mod_cast hyp)
      rw [le_div_iff₀ hlogy, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp0]
      linarith
    have hN : 1 ≤ y ^ 8 - 1 + 1 := by omega
    have h2 : ∑ p ∈ R, Real.log p / p ≤ ∑ p ∈ (range (y ^ 8 - 1 + 1)).filter Nat.Prime,
        Real.log p / p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      intro p hp
      have := (mem_filter.1 hp).1
      rw [mem_filter, mem_range] at this ⊢
      exact ⟨by omega, this.2⟩
    have h3 := sum_log_div_le (y ^ 8 - 1) (by
      have : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ hy0
      have : 2 ≤ y := by
        by_contra h
        push_neg at h
        interval_cases y
        · simp at hy1
      have : 2 ^ 8 ≤ y ^ 8 := Nat.pow_le_pow_left this 8
      omega)
    have h4 : Real.log ((y ^ 8 - 1 : ℕ) : ℝ) ≤ 8 * Real.log y := by
      have e : 8 * Real.log y = Real.log ((y : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      rw [e]
      refine Real.log_le_log (by
        have : 2 ≤ y ^ 8 := by
          have : 2 ≤ y := by
            by_contra h
            push_neg at h
            interval_cases y
            · simp at hy1
          calc 2 ≤ y := this
            _ ≤ y ^ 8 := Nat.le_self_pow (by norm_num) y
        exact_mod_cast (by omega : 0 < y ^ 8 - 1)) ?_
      have : y ^ 8 - 1 ≤ y ^ 8 := Nat.sub_le _ _
      exact_mod_cast this
    calc ∑ p ∈ R, 1 / (p : ℝ) ≤ ∑ p ∈ R, (Real.log p / p) / Real.log y := sum_le_sum h1
      _ = (∑ p ∈ R, Real.log p / p) / Real.log y := (sum_div _ _ _).symm
      _ ≤ (8 * Real.log y + 2) / Real.log y := by
          refine div_le_div_of_nonneg_right ?_ hlogy.le
          linarith
      _ ≤ 9 := by
          rw [div_le_iff₀ hlogy]
          linarith
  calc Real.exp (-18) ≤ Real.exp (∑ p ∈ R, -(2 * (1 / (p : ℝ)))) := by
        rw [Real.exp_le_exp, sum_neg_distrib, ← mul_sum]
        linarith
    _ = ∏ p ∈ R, Real.exp (-(2 * (1 / (p : ℝ)))) := Real.exp_sum _ _
    _ ≤ eulerProd R := prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp =>
        exp_le_one_sub_inv (by exact_mod_cast (hRp p hp).two_le)

/-- Tail of the right limit: `G(1 - η+) ≤ 4/(N η)`. -/
theorem rightLim_patternDensity_tail {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    Function.rightLim (patternDensity ((range N).filter Nat.Prime) ∅) (1 - η) ≤ 4 / (N * η) := by
  have hP : ∀ p ∈ (range N).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h1 := (patternDensity_empty_mono hP).rightLim_le (by linarith : 1 - η < 1 - η / 2)
  have h2 := patternDensity_empty_tail hN (half_pos hη)
  have : 2 / ((N : ℝ) * (η / 2)) = 4 / (N * η) := by
    have : (N : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact ne_of_gt (by linarith)
    field_simp
    ring
  linarith

theorem totientDistMeasure_mutuallySingular : totientDistMeasure.MutuallySingular volume := by
  classical
  refine mutuallySingular_of_scaled_copies (ι := Finset ℕ) totientDistMeasure (κ := Real.exp (-18) / 2)
    (by positivity) fun ε hε => ?_
  obtain ⟨y, hy8, hyε⟩ : ∃ y : ℕ, 8 ≤ y ∧ 4 / (y : ℝ) ≤ ε := by
    refine ⟨max 8 ⌈4 / ε⌉₊, le_max_left _ _, ?_⟩
    have h1 : 4 / ε ≤ ((max 8 ⌈4 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hpos : (0 : ℝ) < ((max 8 ⌈4 / ε⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_max_left 8 _))
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  have hyR : (8 : ℝ) ≤ y := by exact_mod_cast hy8
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : 2 ≤ Real.log y := by
    have : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) hyR
    have h8 : 2 < Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  set P := (range (y ^ 8)).filter Nat.Prime with hP_def
  set Py := (range y).filter Nat.Prime with hPy_def
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hPy : ∀ p ∈ Py, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hPyP : Py ⊆ P := by
    intro p hp
    simp only [hPy_def, hP_def, mem_filter, mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.le_self_pow (by norm_num) y), hp.2⟩
  have hsubP : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT' p hp => hP p (mem_powerset.1 hT' hp)
  set G := Py.powerset.filter (fun T : Finset ℕ => ¬ (4 * Real.log y < ∑ p ∈ T, Real.log (p : ℝ)))
    with hG
  have hGsub : G ⊆ P.powerset := fun T hT' =>
    mem_powerset.2 ((mem_powerset.1 (mem_filter.1 hT').1).trans hPyP)
  have hGPy : ∀ T ∈ G, T ⊆ Py := fun T hT' => mem_powerset.1 (mem_filter.1 hT').1
  have hprod : ∀ T ∈ G, ∏ p ∈ T, (p : ℝ) ≤ (y : ℝ) ^ 4 := by
    intro T hT'
    have h := not_lt.1 (mem_filter.1 hT').2
    have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by
      exact_mod_cast (hPy p (hGPy T hT' hp)).pos
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_prod (fun p hp => by
      exact_mod_cast (hPy p (hGPy T hT' hp)).ne_zero), Real.log_pow]
    push_cast
    linarith
  have hinvPy : 1 / eulerProd Py ≤ y := by
    have := inv_eulerProd_primesBelow_le y (by omega)
    linarith
  have hwPy : ∀ T ∈ Py.powerset, 0 ≤ 1 / totientProd T := fun T hT' =>
    div_nonneg zero_le_one (zero_le_one.trans (one_le_totientProd fun p hp => hPy p (mem_powerset.1 hT' hp)))
  have hsumG : ∑ T ∈ G, 1 / totientProd T ≤ 1 / eulerProd Py := by
    rw [← sum_inv_totientProd hPy]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT' _ => hwPy T hT'
  refine ⟨P.powerset, G, fun T => 1 / totientProd T, eulerProd, fun T => 1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ)),
    coprimeMeasure hP, inferInstance, hGsub, fun T hT' => ⟨div_nonneg zero_le_one
      (zero_le_one.trans (one_le_totientProd (hsubP T hT'))), eulerProd_pos (hsubP T hT'), by
        have : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hsubP T hT' p hp).pos
        positivity⟩, coprimeMeasure_Ioi_one hP, totientDistMeasure_eq_sum hP, ?_, ?_, ?_⟩
  · -- weight: the good patterns carry a fixed share
    rw [sum_inv_totientProd hP]
    have hbad := sum_inv_totientProd_bad_le hPy (fun p : ℕ => Real.log (p : ℝ)) (fun p => Real.log_natCast_nonneg p)
      (by positivity : 0 < 4 * Real.log y)
    have hmert : ∑ p ∈ Py, Real.log p / p ≤ Real.log y + 2 := by
      have hPy' : Py = (range (y - 1 + 1)).filter Nat.Prime := by
        rw [hPy_def, Nat.sub_add_cancel (by omega)]
      rw [hPy']
      refine (sum_log_div_le (y - 1) (by omega)).trans ?_
      have : Real.log ((y - 1 : ℕ) : ℝ) ≤ Real.log y :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < y - 1)) (by exact_mod_cast Nat.sub_le y 1)
      linarith
    have hsplit := sum_filter_add_sum_filter_not Py.powerset
      (fun T : Finset ℕ => 4 * Real.log y < ∑ p ∈ T, Real.log (p : ℝ)) (fun T => 1 / totientProd T)
    rw [sum_inv_totientProd hPy] at hsplit
    have hhalf : 1 / eulerProd Py * (∑ p ∈ Py, Real.log p / p) / (4 * Real.log y) ≤ 1 / eulerProd Py / 2 := by
      have hpos : 0 < 1 / eulerProd Py := one_div_pos.2 (eulerProd_pos hPy)
      rw [div_le_iff₀ (by positivity),
        show 1 / eulerProd Py / 2 * (4 * Real.log y) = 1 / eulerProd Py * (2 * Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have hGge : 1 / eulerProd Py / 2 ≤ ∑ T ∈ G, 1 / totientProd T := by
      rw [hG]
      linarith
    -- h_P = h_{P_y} h_R with h_R ≥ e^{-18}
    have hsplitP : eulerProd P = eulerProd ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·)) * eulerProd Py := by
      rw [eulerProd, eulerProd, eulerProd, ← prod_filter_mul_prod_filter_not P (y ≤ ·)]
      congr 2
      ext p
      simp only [hP_def, hPy_def, mem_filter, mem_range, not_le]
      constructor
      · rintro ⟨⟨-, hp⟩, hpy⟩
        exact ⟨hpy, hp⟩
      · rintro ⟨hpy, hp⟩
        exact ⟨⟨lt_of_lt_of_le hpy (Nat.le_self_pow (by norm_num) y), hp⟩, hpy⟩
    have hR := eulerProd_large_primes_ge hlogy
    have hTP := eulerProd_pos hP
    have hTPy := eulerProd_pos hPy
    have hRpos := lt_of_lt_of_le (Real.exp_pos (-18)) hR
    have : Real.exp (-18) / 2 * (1 / eulerProd P) ≤ 1 / eulerProd Py / 2 := by
      rw [hsplitP]
      calc Real.exp (-18) / 2 * (1 / (eulerProd ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·)) * eulerProd Py))
          = (Real.exp (-18) / eulerProd ((range (y ^ 8)).filter Nat.Prime |>.filter (y ≤ ·))) *
            (1 / eulerProd Py / 2) := by field_simp
        _ ≤ 1 * (1 / eulerProd Py / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hRpos).2 hR) (by positivity)
        _ = 1 / eulerProd Py / 2 := one_mul _
    linarith
  · -- the windows are short
    calc ∑ T ∈ G, eulerProd T * (1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ)))
        ≤ ∑ T ∈ Py.powerset, 1 / (y : ℝ) ^ 2 * (1 / ∏ p ∈ T, (p : ℝ)) := by
          refine (sum_le_sum fun T hT' => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => by positivity)
          have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPy p (hGPy T hT' hp)
          have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hTp p hp).pos
          rw [one_div_mul_one_div]
          exact mul_le_of_le_one_left (by positivity) (eulerProd_le_one hTp)
      _ = 1 / (y : ℝ) ^ 2 * ∑ T ∈ Py.powerset, 1 / ∏ p ∈ T, (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 1 / (y : ℝ) ^ 2 * y := mul_le_mul_of_nonneg_left
          ((sum_inv_prod_le y (by omega)).trans (by linarith)) (by positivity)
      _ ≤ ε := by
          rw [one_div_mul_eq_div, pow_two, div_mul_eq_div_div, div_self hy0.ne']
          calc 1 / (y : ℝ) ≤ 4 / y := div_le_div_of_nonneg_right (by norm_num) hy0.le
            _ ≤ ε := hyε
  · -- the good copies have little mass below their windows
    have hN : 2 ≤ y ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) y)
    calc ∑ T ∈ G, 1 / totientProd T * ((coprimeMeasure hP) (Set.Iic (1 - 1 / ((y : ℝ) ^ 2 * ∏ p ∈ T, (p : ℝ))))).toReal
        ≤ ∑ T ∈ G, 1 / totientProd T * (4 / (y : ℝ) ^ 2) := by
          refine sum_le_sum fun T hT' => mul_le_mul_of_nonneg_left ?_ (hwPy T (mem_filter.1 hT').1)
          have hTp : ∀ p ∈ T, p.Prime := fun p hp => hPy p (hGPy T hT' hp)
          have hpos : 0 < ∏ p ∈ T, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hTp p hp).pos
          rw [coprimeMeasure_Iic, ENNReal.toReal_ofReal (rightLim_patternDensity_nonneg hP _)]
          refine (rightLim_patternDensity_tail hN (by positivity)).trans ?_
          have hpr := hprod T hT'
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          field_simp
          nlinarith [pow_pos hy0 4, pow_pos hy0 2]
      _ = (∑ T ∈ G, 1 / totientProd T) * (4 / (y : ℝ) ^ 2) := (sum_mul _ _ _).symm
      _ ≤ y * (4 / (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (hsumG.trans hinvPy) (by positivity)
      _ = 4 / y := by field_simp
      _ ≤ ε := hyε

/-- **Erdős (1939): the distribution function of `φ(n)/n` is purely singular.** If `f(c)` is the
natural density of `{n : φ(n) < c n}` for `c ∈ [0, 1]`, then `f` is continuous on `[0, 1]` and its
derivative within `[0, 1]` vanishes almost everywhere (Erdős 50 `erdos_50_singular`). -/
theorem totientDist_purelySingular (f : ℝ → ℝ)
    (hf : ∀ c ∈ Set.Icc (0 : ℝ) 1, {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity (f c)) :
    ContinuousOn f (Set.Icc 0 1) ∧
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 := by
  have hEq : Set.EqOn f totientDist (Set.Icc 0 1) :=
    fun c hc => hasDensity_unique (hf c hc) (hasDensity_totientDist c)
  refine ⟨totientDist_continuous.continuousOn.congr hEq, ?_⟩
  have hz := (Measure.rnDeriv_eq_zero _ _).2 totientDistMeasure_mutuallySingular
  have h1 : ∀ᵐ x ∂volume, HasDerivAt totientDist 0 x := by
    filter_upwards [totientDist_mono.ae_hasDerivAt, hz] with x hx hx0
    rw [totientDistMeasure] at hx0
    simpa [hx0] using hx
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h1] with x hx hxI
  exact (hx.hasDerivWithinAt.congr_of_mem hEq hxI).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hxI)

end Distribution

end AquiferMemo
