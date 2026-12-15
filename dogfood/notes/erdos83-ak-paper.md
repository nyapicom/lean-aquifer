# Ahlswede–Khachatrian (complete intersection theorem): planning notes

Target: `Erdos83.erdos_83.variants.ahlswede_khachatrian` (formal-conjectures, `FormalConjectures.ErdosProblems.«83»`).
`F_r := {A ⊆ Fin m : |A| = k ∧ t + r ≤ |A ∩ [0, t+2r)|}` (0-indexed; the paper's `[1, t+2r]`).
Goal: `∃ r, |F| ≤ |F_r|`.

## 1. Sources

- **Main source (read in full, pp. 125–135):** R. Ahlswede, L. H. Khachatrian, *The Complete Intersection
  Theorem for Systems of Finite Sets*, Europ. J. Combin. 18 (1997) 125–136.
  PDF (scan with text layer, 12 pp.): https://www.math.uni-bielefeld.de/ahlswede/homepage/public/122.pdf
  (local copy `scratchpad/ak/paper/b122.pdf`, renders in `scratchpad/ak/paper/r122/pageN.png`, PDF page N = journal page 124+N).
  The ScienceDirect PDF URL returned HTML (no access by curl).
- Page 136 (uniqueness, end of the Proposition) was not read: uniqueness is not needed.
- Not used, but found: AK, *A pushing–pulling method: new proofs of intersection theorems*, Combinatorica 19 (1999) 1–15
  (Bielefeld page; a later reformulation of the same lemma). `public/114.pdf` = the nontrivial-intersection paper (JCTA 76),
  `public/132.pdf` = diametric theorem (Adv. Appl. Math. 20) — not relevant.
- **Lean prior art (design reference only):** `plby/lean-proofs` `src/latest/ErdosProblems/Erdos83/` proves the 4m case
  (`t = 2, n = 4q, k = 2q`) by the AK pushing–pulling argument (files Compression 12 KB, Prefix 75 KB, DualLayers 22 KB,
  Counting, Incidence, PrefixSets, Extremal; ~140 KB total). **Repository has no license** → read for structure only,
  do not copy code (AGENTS.md §2.8). Its structure is the one recommended below: *prefix invariance* instead of
  generating sets, a minimal-weight extremal left-compressed family, a "dual family" (complement + reversal).
  No proof of the general AK statement was found (Aquifer `source: erdos:83`: no public proof for this row).

## 2. The proof in the paper, step by step

Notation: `n = m`, `[i,j]` 1-indexed, `I(n,k,t)` = t-intersecting families of k-sets, `M(n,k,t) = max |A|`.
`F_i = {F ∈ C([n],k) : |F ∩ [1, t+2i]| ≥ t+i}` (1.9), p. 126.

**Theorem (p. 126).** For `1 ≤ t ≤ k ≤ n`:
(i) if `(k−t+1)(2 + (t−1)/(r+1)) < n < (k−t+1)(2 + (t−1)/r)` (`(t−1)/0 = ∞`), then `M = |F_r|`;
(ii) if `n = (k−t+1)(2 + (t−1)/(r+1))`, then `M = |F_r| = |F_{r+1}|`.
Remark (1) (p. 126): only `n > 2k − t` matters; for `n ≤ 2k − t` all of `C([n],k)` is t-intersecting.

### Section 2 (pp. 127–129): shifting and generating sets

- Def 2.1–2.3 (p. 127): `A1 ≺ A2` iff the sorted elements satisfy `i_l ≤ j_l` (left-pushing); `L(A)` = all sets left-pushed
  from members; left compressed iff `A = L(A)`. (2.1): `M` is attained by a left-compressed family
  ("well known, by the shifting technique of EKR"). The shift `S_ij` (i<j) is recalled on p. 135.
- Def 2.4–2.5: `U(B)` = upset; `g ⊆ ⋃_{i≤k} C([n],i)` is a *generating set* of `B ⊆ C([n],k)` iff `U(g) ∩ C([n],k) = B`.
- **Lemma 1 (p. 127–128).** `n > 2k − t`, `A ∈ I(n,k,t)`, `g ∈ G(A)` ⇒ `|E1 ∩ E2| ≥ t` for all `E1, E2 ∈ g`.
  (Extend E1, E2 to k-sets meeting only in E1 ∩ E2: possible since `n ≥ 2k − |E1∩E2|`.)
- Def 2.6 (p. 128): `s⁺(B) = max B`, `s⁺(g) = max over g`.
- Def 2.7: `L_*(g)` = inclusion-minimal elements of `L(g)`; `G_*(A) = {g : L_*(g) = g}`.
- **Lemma 2 (p. 128).** A left compressed, `g ∈ G(A)`: (i) `L_*(g) ∈ G(A)`; (ii) `s⁺(L_*(g)) ≤ s⁺(g)`;
  (iii) `A ∈ L_*(g)`, `B ≺ A` ⇒ `B ∈ L_*(g)` or some `B' ∈ L_*(g)` with `B' ⊆ B`.
- **Lemma 3 (p. 128).** A left compressed, `g ∈ G_*(A)`: `A = ⨆_{E ∈ g} D(E)`,
  `D(E) = {E ∪ B1 : B1 ⊆ [s⁺(E)+1, n], |B1| = k − |E|}` (disjoint union).
- **Lemma 4 (p. 128).** Same, `E ∈ g` with `s⁺(E) = s⁺(g)`: the k-sets generated *only* by E are exactly `D(E)`,
  `|A_E| = C(n − s⁺(E), k − |E|)`.
- **Lemma 5 (pp. 128–129).** `A ∈ LI(n,k,t)`, `g ∈ G_*(A)`, `E1, E2 ∈ g`, `i ∉ E1 ∪ E2`, `j ∈ E1 ∩ E2`, `i < j`
  ⇒ `|E1 ∩ E2| ≥ t + 1`. (Shift j→i in E1, use (iii) + Lemma 1.)
- Def 2.8: `s_min(G(A)) = min_g s⁺(g)`.

### Section 3 (pp. 129–133): the two auxiliary results

**Lemma 6 (pushing–pulling; p. 129, proof pp. 129–132).** `n > 2k − t`, `A ∈ LI(n,k,t)`, `|A| = M(n,k,t)`, and
`n > (k−t+1)(t+2r+1)/(r+1)` (3.1) ⇒ `s_min(G(A)) ≤ t + 2r` (3.2).

Proof outline (L := s⁺(g) = t+2r+δ, δ>0, g ∈ G_* with `s⁺(g) = s_min`; contradiction with optimality):
1. If `n = 2k−t+1`, (3.1) forces `r ≥ k−t+1`, (3.2) trivial. So assume `n ≥ 2k−t+2`.
2. `g0 = {B ∈ g : max B = L}`, `g1 = g \ g0`. (3.4): `|(B1 \ {L}) ∩ B2| ≥ t` for `B1 ∈ g0, B2 ∈ g1`.
3. **(P)** from Lemma 5 (shift `L → x` for `x < L` outside both): `E1, E2 ∈ g0`, `|E1∩E2| = t` ⇒ `|E1|+|E2| = 2t+2r+δ = t+L`.
4. `R_i = g0 ∩ C([n], i)`, `R'_i = {E \ {L}}`, `|R_i| = |R'_i|`. (3.5): `E1' ∈ R'_i, E2' ∈ R'_j`, `i + j ≠ t+L` ⇒ `|E1'∩E2'| ≥ t`.
   (Edge layers: `R_t ≠ ∅` ⇒ `g = {[1,t]}`; `R_L ≠ ∅` ⇒ `g = {[1,L]}`, r=δ=0. p. 129 bottom.)
5. (p. 130) `|E1|+|E2| = t+L` with `|E1∩E2| = t` forces `|E_j| > k − (n − L)`. Hence if all `R_i` with
   `i > k − (n−L)` are empty, `H = g1 ∪ ⋃ R'_i` is t-intersecting, generates a k-family ⊇ A (so = A by optimality),
   and `s⁺(H) < L`: contradiction with minimality of `s⁺(g)`.
6. **Case (a)** (pp. 130–131), `i ≠ (t+L)/2`, `R_i ≠ ∅`, `j := t+L−i`:
   `f1 = g1 ∪ (g0 \ (R_i ∪ R_j)) ∪ R'_i`, `f2 = … ∪ R'_j`; both t-intersecting; `B_ℓ = U(f_ℓ) ∩ C([n],k)`.
   With `N := n − L`:
   (3.7) `|A \ B1| = |R_j| C(N, k−j)`; (3.8) `|B1 \ A| ≥ |R_i| C(N, k−i+1)`;
   (3.9) `|A \ B2| = |R_i| C(N, k−i)`; (3.10) `|B2 \ A| ≥ |R_j| C(N, k−j+1)`.
   If neither `B_ℓ` is larger than A: (3.11) both `|R_i| C(N,k−i+1) ≤ |R_j| C(N,k−j)` and
   `|R_j| C(N,k−j+1) ≤ |R_i| C(N,k−i)`; then `R_j ≠ ∅`, multiply, use `C(N,a+1)(a+1) = C(N,a)(N−a)`:
   `(n+t−k−i)(n−t−2r−δ−k+i) ≤ (k−i+1)(k−2t−2r−δ+i+1)`, false since `n ≥ 2k−t+2`.
   Note: case (a) uses neither (3.1) nor δ>0.
7. **Case (b)** (pp. 131–132), `i = (t+L)/2 = t+s` with `s := r+δ/2` (δ even):
   pigeonhole: some `x ∈ [1, L−1]` and `T ⊆ R'_{t+s}` avoiding x with `|T| ≥ s/(L−1) · |R_{t+s}|` (3.12)
   (each `B ∈ R'` has `|B| = t+s−1`, misses exactly `s` of the `L−1` points);
   T is t-intersecting by Lemma 5 (shift L→x); `f' = (g \ R_{t+s}) ∪ T`.
   (3.15) `|D2| = |R_{t+s}| C(N, k−t−s)`; (3.16) `|D3| ≥ |T| C(N+1, k−t−s+1)`.
   Need (3.17) `s/(L−1) · C(N+1, k−t−s+1) > C(N, k−t−s)` ⟺ (3.18) `s(n−L+1) > (k−t−s+1)(L−1)`
   ⟺ `s n > (k−t+1)(t+2s−1)`, which follows from (3.1) because `(t+2r+1)/(r+1) ≥ (t+2s−1)/s` for `s ≥ r+1`.
   Contradiction ⇒ δ = 0.

**Lemma 7 (p. 133).** `A ∈ I(n,k,t)`, `g ∈ G(A)`, `Ā` = complements (∈ `I(n, n−k, n−2k+t)`), `f ∈ G(Ā)`:
`|A ∪ B| ≥ n − k + t` for all `A ∈ g`, `B ∈ f` (3.19). Proof: else take `F ⊇ A ∪ B`, `|F| = n−k+t−1`,
`A* ⊆ F` k-set ⊇ A, `B* ⊆ F` (n−k)-set ⊇ B; then `A*` and `[n] \ B*` meet in ≤ t−1 points.

### Section 5 (pp. 133–135): proof of the Theorem

Case (i) (5.1): A optimal, left-compressed; Lemma 6 ⇒ `g ⊆ 2^[1,t+2r]`. `Ā` is right compressed, optimal in
`I(n, k', t')` with `k' = n−k`, `t' = n−2k+t`; (5.1) is equivalent to the dual inequality with `r' = k−t−r`
(p. 134, (5.2)–(5.3)); dual Lemma 6 ⇒ `f ⊆ 2^[t+2r+1, n]`. If all `B1 ∈ g` have `|B1| ≥ t+r` then `A = F_r`;
if all `B2 ∈ f` have `|B2| ≥ t'+r'` then `A ≡ F_r`; otherwise Lemma 7 is violated (`|B1 ∪ B2| ≤ n−k+t−2`).
Case (ii) (5.4) (pp. 134–135): same with Lemma 6 at `r+1` for A and at `r'` for Ā; conclusions `F_{r+1}` or `F_r`.
"This finishes the proof if we allow only left compressed systems" (p. 135); the rest (Proposition, p. 135–136)
is uniqueness — **not needed**: we only need |F| ≤ M = |A| and A ⊆ F_r.

## 3. What the `∃ r` form lets us skip or simplify

1. **No exact value, no uniqueness.** Prove `A ⊆ F_ρ` for one ρ for the optimal left-compressed A; then
   `|F| ≤ M = |A| ≤ |F_ρ|`. Skip the Proposition (pp. 135–136) and all "≡ up to permutation".
2. **Both branches of the final case split land in `F_r` directly (no permutation):**
   - all traces have `|B ∩ [1,t+2r]| ≥ t+r` ⇒ `A ⊆ F_r`;
   - all complement-side generators `B2 ⊆ [t+2ρ+1, n]` have `|B2| ≥ n−k−ρ` ⇒ for `A ∈ A`,
     `|A ∩ [t+2ρ+1,n]| ≤ (n−t−2ρ) − (n−k−ρ) = k−t−ρ`, so `|A ∩ [1,t+2ρ]| ≥ t+ρ`, i.e. `A ⊆ F_ρ`.
3. **No need to compute AK's interval for r.** Let `c = k−t+1` and pick `r` = least r with `c(t+2r+1) < n(r+1)`
   (exists since `n ≥ 2c+t−1 > 2c`; `Nat.find`). Let `ρ = r` if `n r < c(t+2r−1)` (case (i)), else `ρ = r−1`
   (case (ii): then `n = f(r−1)` and `n(r−1) < c(t+2r−3)`). In both cases: Lemma 6 for A at r, dual Lemma 6 for Ā
   at `r' = k−t−ρ` (the dual condition `n > c(t'+2r'+1)/(r'+1)` is exactly `nρ < c(t+2ρ−1)`), and
   `ρ ≤ r ≤ ρ+1`, `ρ ≤ k−t` (from `nρ < c(t+2ρ−1)` and `n ≥ 2c+t−1`). Then the final step gives
   `A ⊆ F_r ∨ A ⊆ F_ρ`. This is one uniform argument instead of cases (i)/(ii) and (5.2)/(5.3).
4. **Small m.** If `m ≤ 2k − t`: take `r = k − t`; `t + 2r = 2k − t ≥ m`, so the filter is all of A and
   `F_r` = all k-sets; `F ⊆ F_r`. (Also `k = m` falls here.)
5. **Replace generating sets by prefix invariance** (as plby does): for left-compressed A,
   `s_min(G(A)) ≤ L` ⟺ `PrefixInv A L`: membership of a k-set depends only on its trace on `[0, L)`.
   Lemma 6 becomes a *one-step descent*: `PrefixInv A L ∧ L > t+2r ∧ A optimal, left-compressed ⇒ PrefixInv A (L−1)`;
   start at `L = m` (trivial) and induct down. This removes `G_*`, `L_*`, `s_min` and Lemma 2 entirely; the
   layers `R_i` become "defect traces" `X ⊆ [0,L−1)` with `X ∪ {L−1}` a minimal trace (plby: `defectLayer`).
6. **Optimal + left-compressed in one shot:** among optimal families pick one minimizing the weight
   `Σ_{A} Σ_{a∈A} a`; any non-trivial left shift keeps it valid and optimal but lowers the weight. No iteration.
7. **Edge for Lemma 6 at t+2r ≥ m:** then `PrefixInv A (t+2r)` is the trivial start; no proof needed.
   With the r of item 3, `t + 2r ≤ 2k − t + 2 ≤ m + 1`.

Not skippable: Lemma 6 is used twice (for A and for the reflected complement family), so state it once for
general `(n, k, t, r)` with hypotheses "left-compressed, uniform, t-intersecting, optimal". The dual
application has `t' = n−2k+t` and needs `n ≥ 2k'−t'+2`, i.e. `t ≥ 2` (given).

## 4. Mathlib / memo tools (found with `mcp__aquifer__search`)

- UV compression, `Mathlib.Combinatorics.SetFamily.Compression.UV`:
  - `UV.compress u v a` (= `if Disjoint u a ∧ v ≤ a then (a ⊔ u) \ v else a`), `UV.compression u v s : Finset α`.
  - `UV.card_compression (u v) (s) : (UV.compression u v s).card = s.card`
  - `UV.card_compress : u.card = v.card → ∀ a, (UV.compress u v a).card = a.card`
  - `Set.Sized.uvCompression : u.card = v.card → Set.Sized r ↑𝒜 → Set.Sized r ↑(UV.compression u v 𝒜)`
  - `UV.mem_compression : a ∈ UV.compression u v s ↔ a ∈ s ∧ UV.compress u v a ∈ s ∨ a ∉ s ∧ ∃ b ∈ s, UV.compress u v b = a`
  - `UV.compress_mem_compression`, `UV.IsCompressed u v s` (:= `compression u v s = s`), `UV.compress_injOn`.
  - Use `u = {i}`, `v = {j}`, `i < j` for the left shift j→i. **No Mathlib lemma that compression preserves
    t-intersection** (search "left shifting compression preserves t-intersecting" found nothing) → own lemma.
- `Finset.erdos_ko_rado` (KruskalKatona; t = 1 only) — not usable; `Set.Intersecting` is for t = 1.
- Pigeonhole: `Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to : (∀ a ∈ s, f a ∈ t) → t.Nonempty → t.card * n ≤ s.card → ∃ y ∈ t, n ≤ {x ∈ s | f x = y}.card`
  (for case (b) use a double count `Σ_x #{B : x ∉ B} = |R'|·s` instead; memo `AquiferMemo.exists_subset_avg`/averaging may help).
- Binomials: `Nat.choose_succ_right_eq (n k) : n.choose (k+1) * (k+1) = n.choose k * (n - k)`,
  `Nat.choose_mul_succ_eq (n k) : n.choose k * (n+1) = (n+1).choose k * (n+1-k)`, `Nat.choose_succ_succ'`.
- Sets: `Finset.exists_superset_card_eq : s.card ≤ n → n ≤ Fintype.card α → ∃ t, s ⊆ t ∧ t.card = n`;
  `Finset.card_le_card_of_injOn (f) : Set.MapsTo f s t → Set.InjOn f s → s.card ≤ t.card`;
  `Finset.exists_max_image (s f) : s.Nonempty → ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x` (and `exists_min_image`).
- Reversal: `Fin.revPerm : Equiv.Perm (Fin n)`, `Fin.revPerm_apply`, `Fin.map_revPerm_Iic : map revPerm (Iic i) = Ici i.rev`.
- Memo (`AquiferMemo.Counting`, from the Erdős 83 extremal work):
  `card_compl_inter : #(Aᶜ ∩ s) = #s − #(A ∩ s)`, `card_inter_inter_ge : #(A∩s) + #(B∩s) ≤ #s + #(A∩B∩s)`,
  `card_powersetCard_inter_eq` (#(i+j)-subsets meeting s in exactly i = `C(#s,i)·C(#sᶜ,j)`) — the last one is the
  counting core of Lemmas 3/4 and (3.7)–(3.10), (3.15)–(3.16).

## 5. Proposed decomposition (Lean-ish, informal), in proof order

Conventions: `Uniform k 𝒜 := ∀ A ∈ 𝒜, #A = k`; `TInter t 𝒜 := ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, t ≤ #(A ∩ B)`;
`Optimal k t 𝒜 := Uniform k 𝒜 ∧ TInter t 𝒜 ∧ ∀ ℬ, Uniform k ℬ → TInter t ℬ → #ℬ ≤ #𝒜`;
`LeftComp 𝒜 := ∀ i < j, ∀ A ∈ 𝒜, j ∈ A → i ∉ A → insert i (A.erase j) ∈ 𝒜`;
`pre L := {x : Fin n | x < L}`; `PrefixInv 𝒜 L := ∀ B C k-sets, B ∩ pre L = C ∩ pre L → (B ∈ 𝒜 ↔ C ∈ 𝒜)`.

| # | Lemma (informal) | Diff. | Reusable? |
|---|---|---|---|
| 1 | `tinter_shift`: `TInter t 𝒜 → TInter t (UV.compression {i} {j} 𝒜)` (with card/uniform from Mathlib) | M | yes (general shifting) |
| 2 | `exists_optimal_leftComp`: `∃ 𝒜, Optimal k t 𝒜 ∧ LeftComp 𝒜` (min weight among optimal families) | M | yes |
| 3 | `dual`: complement+reverse `𝒜 ↦ 𝒜^∨ := {rev(Aᶜ)}`: `Optimal k t 𝒜 → Optimal (n−k) (n−2k+t) 𝒜^∨`, `LeftComp 𝒜 → LeftComp 𝒜^∨`, `#(rev(Aᶜ) ∩ pre L) = L − #(A ∩ suf L)` | M | yes |
| 4 | `leftComp_push`: LeftComp ⇒ moving any elements of A from `≥ L` to unused points `< L` stays in 𝒜; with PrefixInv: traces form an up-closed family (`X ⊆ Y ⊆ pre L`, `#Y ≤ k`, X a trace ⇒ Y a trace) | M | yes |
| 5 | `trace_tinter` (Lemma 1): `n > 2k−t`, TInter, LeftComp, PrefixInv L ⇒ any two traces on `pre L` of members meet in ≥ t | M | yes |
| 6 | `card_with_trace` (Lemma 3/4 counting): #k-sets with trace exactly X on `pre L` = `C(n−L, k−#X)`; and for a set S of traces the fibres are disjoint, so # = Σ | E–M | yes (from memo `card_powersetCard_inter_eq`) |
| 7 | `shift_plus_one` (Lemma 5 in trace form): minimal traces X,Y with `L−1 ∈ X∩Y`, some `x < L−1` with `x ∉ X ∪ Y` ⇒ `#(X∩Y) ≥ t+1` | M | no |
| 8 | `choose_ratio_ineqs`: (a) `(N−a)(N−b) ≤ (a+1)(b+1)` impossible when `N > a+b+1`, from the two (3.11) inequalities; (b) `s n > c(t+2s−1)` ⇒ (3.17) `s·C(N+1,a+1) > (L−1)·C(N,a)`; (c) `c(t+2r+1) < n(r+1), s ≥ r+1 ⇒ s n > c(t+2s−1)` | M (ℕ subtraction; prove in ℚ or with explicit `N = a+b+1+e`) | partly |
| 9 | `low_layers_empty` (step 5 of Lemma 6, the H-argument): if all defect layers of size `> k−(n−L)` are empty then `PrefixInv 𝒜 (L−1)` (optimality + minimality replaced by "the new family contains 𝒜 hence equals it") | M–H | no |
| 10 | `noncentral_layer_empty` (case (a)): build B1, B2, count (3.7)–(3.10), contradict optimality via #8(a) | H | no |
| 11 | `central_layer_empty` (case (b)): pigeonhole T, build f', count (3.15)–(3.16), contradict via #8(b),(c) | H | no |
| 12 | `prefix_descent` (Lemma 6): `Optimal k t 𝒜, LeftComp 𝒜, n ≥ 2k−t+2, c(t+2r+1) < n(r+1), PrefixInv 𝒜 L, L > t+2r ⇒ PrefixInv 𝒜 (L−1)`; then by induction `PrefixInv 𝒜 (t+2r)` (with the `n = 2k−t+1` trivial case) | M (assembly of 9–11) | no |
| 13 | `cross_union` (Lemma 7, trace form): `PrefixInv 𝒜 a`, complement family suffix-invariant on `suf b = [b, n)`; for members B, C: `X = B ∩ pre a`, `Y = Cᶜ ∩ suf b` satisfy `#(X ∪ Y) ≥ n−k+t` (windows may overlap; proof: extend inside a set of size n−k+t−1 using #4 for both sides) | M | yes |
| 14 | `choose_r`: `t ≥ 2, n ≥ 2k−t+1 ⇒ ∃ r ρ, ρ ≤ r ≤ ρ+1 ∧ ρ ≤ k−t ∧ c(t+2r+1) < n(r+1) ∧ nρ < c(t+2ρ−1)` (Nat.find + case split) | E–M | no |
| 15 | `subset_F_of_prefix`: from #12 for 𝒜 (window `[0,t+2r)`), #12 for 𝒜^∨ (window `[0, n−t−2ρ)` = reversed `[t+2ρ, n)`) and #13 ⇒ `𝒜 ⊆ F_r ∨ 𝒜 ⊆ F_ρ` | M | no |
| 16 | `main`: small-m case (`r = k−t`), else `|F| ≤ |𝒜| ≤ |F_ρ|` with `card_le_card` | E | — |

Suggested order: 1, 2, 3, 4, 5, 6, 8, 14 (all independent, general), then 7, 9, 10, 11, 12, 13, 15, 16.
Hard core: 10 and 11 (plby's t=2 versions: `twoIntersecting_noncentral_replacement`,
`twoIntersecting_central_replacement`, ~250–300 lines each in their Prefix.lean; expect more for general t).
Size guess: comparable to plby's ~140 KB for t = 2 (most of it is not specific to t), say 150–200 KB of Lean.

## 6. Doubts / edge cases to watch

- Edge layers in Lemma 6: `R_t ≠ ∅` (a minimal trace of size t with max L) and `R_L ≠ ∅` (`[1,L]` itself) are
  dismissed in one sentence on p. 129; in prefix form check that cases (a)/(b) or #9 cover them (i = t pairs with j = L).
- Case (a) needs `R_j ≠ ∅` and `k−j < N`; the latter follows from `i ≤ k < n−k+t`. Case (b) needs
  `k−t−s < N` (else the binomial in (3.15) is 0 and (3.13) fails): this is exactly why layers with `i ≤ k−N`
  are handled by the H-argument (#9) first — order the proof: (a),(b) only for `i > k−N`, then #9.
- (3.4)/(3.5)/(P) are used for the *new* generating families: t-intersection of the new family must be proved for
  all pairs including g1-vs-new (uses (3.4)) — easy to forget in Lean.
- The paper's Lemma 6 starts with `g ∈ G_*` and `s⁺(g) = s_min`; in the descent version the minimality is replaced
  by "the new family generated by smaller traces contains 𝒜, so by optimality equals 𝒜 and is PrefixInv at L−1".
  Check this replacement in #9 (also used at the end of (a)/(b)? no — those contradict optimality directly).
- `t + 2r > m` or `t + r > k`: F_r is then all k-sets (if `t+r ≤ k`) or empty; with the r of §3 item 3 we have
  `t+2r ≤ m+1` and `t+r ≤ k+1`; when `t+2r ∈ {m, m+1}` Lemma 6 is trivial. If `t+r = k+1` (r = k−t+1): then
  `ρ = r−1 = k−t` must be the branch used — verify that the `F_r` branch cannot be selected wrongly
  (all traces of size ≥ t+r > k is impossible unless 𝒜 = ∅, in which case either conclusion holds).
- Dual application needs `n ≥ 2k'−t'+2 ⟺ t ≥ 2` and `t' ≥ 1`; fine since `t ≥ 2`, `n > 2k−t`.
- Lemma 6 hypothesis uses strict `n > c(t+2r+1)/(r+1)`; keep it multiplied out: `c(t+2r+1) < n(r+1)`.
