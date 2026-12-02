# 2026-12-02 Erdős 30 `variants.lindstrom`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。`verify(Erdos30LindstromDogfood.lindstrom)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos30.erdos_30.variants.lindstrom`（すべての N で h(N) ≤ √N + N^{1/4} + 1）と同じ（`example : type_of% … := lindstrom` で確かめた）。
方法: 前回のメモの Erdős–Turán の窓の不等式を {1, …, N} に移し（1 引く）、m = ⌈N^{3/4}⌉ で実数の不等式を締めた。作業ファイル `dogfood/Erdos30Lindstrom.lean`（本体 8 行）、メモ `dogfood/Memo/Sidon.lean` に 4 件を追加。
所要: 1 セッション。`check` 2 回（骨組み、全部を書いた後）+ `verify` 2 回（メモへ移す前と後）。全部を書いた後の最初の `check` で誤りなし。開発計画の見込み（数セッション）より短かった。

## 0 選び方（仮説）
仮説: 同じ分野（Sidon 集合）を続けると、前の主張のメモ（`Memo/Sidon.lean`）が次の主張で検索に出て使われるか。選び方は開発計画（2026-12-02）のとおり、served の Sidon を含むファイルで `research solved`・本体 `sorry`・`formal_proof` なしの主張を番号順に並べた先頭。

## 1 Plan
- tools: `search(query="upper bound on the size of a Sidon set in {1,...,N}: at most sqrt N + N^(1/4) + 1, Lindström, …", proved_only=True)` → 1 位 `AquiferMemo.sidon_card_le_sqrt_add`（√N + 5N^{1/4}）、2 位 `AquiferMemo.sidon_window_bound`（窓の不等式）。**メモが上位に出た**
- tools: `search(query="the sum of m distinct positive integers is at least m(m+1)/2", proved_only=True)` → 1 位 `Imo1974P4.card_mul_succ_le_two_mul_sum`（Compfiles）。Lindström の差の和の議論の候補として探した。窓の方針に決めたので使わなかった
- tools: `search(source="erdos:30", limit=12)` → **44 件が返った（`limit` が無視された）**。`erdos:241` など、`erdos:30` を引くだけの他の問題の主張が先頭に来た
- 方針の決め方: Lindström の差の和（a_{j+r} − a_j, r ≤ u）と、メモの窓の不等式の両方を Python で数値に確かめた（N ≤ 3000 と 10^4〜10^8）。どちらも √N + N^{1/4} + 1 以下。窓の不等式は A ⊆ {0, …, N}（メモの形）のままだと小さい N で定数が足りない（x = N^{1/4} で余りが x⁵ − x³ − x² − x − 1、x < 1.6 で負）。{1, …, N} を 1 引いて {0, …, N − 1} に移すと余りが x⁵ + d(2x² + x) − d²（d = m − x³ ∈ [0, 1)）になり、すべての N ≥ 1 で成り立つ。メモを使う方を選んだ

## 2 Work
- 骨組み（3 つの補題 + 本体）の `check` は 1 回で通った
  - `related_by_meaning`: 窓の不等式の補題の `sorry` に `AquiferMemo.sidon_window_bound`、実数の段の `sorry` に `AquiferMemo.le_sqrt_add_of_window_bound`（前回の同じ役割の補題）が出た。分野も役割も合っていた
  - `suggestions`（friction）: 実数の不等式 `↑k ≤ √↑N + ↑N ^ 4⁻¹ + 1` に**また** `apply Green59.isSmooth_zero`（`remaining_conditions: k ∈ Nat.primeFactors 0`）。`IsSidon ↑(Finset.image (fun a => a - c) A)` に `apply Erdos44.example_sidon_set`・`apply Erdos707.….example_sidon_set`・`apply Erdos156.greedySidonSet_isSidon`（`IsSidon` を展開した `∀` の本体と単一化し、残りの条件が `i₁ ∈ {1, 2, 4, 8, 13}` など。使えない）
- 3 つの補題を一度に書き、`check` 1 回で passed
  - `isSidon_image_sub`: Sidon 集合を c 引いても Sidon（`omega` で和の等式を戻す）
  - `sidon_window_bound_Icc`: `AquiferMemo.sidon_window_bound` を `A.image (· - 1)` と N − 1 に使う。**メモの再利用**
  - `le_sqrt_add_rpow_add_one`: 前回の `le_sqrt_add_of_window_bound` の前半（x、x⁴ = N、√N = x²、m = ⌈x³⌉）を写し、後半を「k > B なら m(k + B) ≤ N + m、しかし 2x³B > x⁴ + x³ + 1」の対偶に替えた
- 平行移動の補題を探した: `search(query="a translate of a Sidon set is a Sidon set; …")` → 該当なし（`Usa1990P3.injective_n_add` と圏論の補題）。formal-conjectures にもない

## 3 メモ（`dogfood/Memo/Sidon.lean`、4 件を追加して 10 件）
- `sidon_card_le_sqrt_add_rpow_add_one`: **Lindström の上界** Sidon な A ⊆ {1, …, N} は |A| ≤ √N + N^{1/4} + 1（すべての N）
- `sidon_window_bound_Icc`: {1, …, N} 版の窓の不等式 k²m ≤ (N + m)(k + m)
- `isSidon_image_sub`: Sidon 集合の平行移動
- `le_sqrt_add_rpow_add_one`: 実数の段
- 同期後、計画のときに近い問い合わせで `sidon_card_le_sqrt_add_rpow_add_one` が 1 位

## 4 改修（同じ日、30 分以内の不便）: `search(source=…)` が `limit` を無視する
- `server/aquifer_mcp/main.py` の `limit_source`: `limit`（既定 10、上限 200）で切り、問題自身のファイル（`sources` の先頭がその ID）の主張を先に並べ、`total` に全体の数を返す。`proved_only` も効くようにした
- テスト `test_source_search_keeps_the_problems_own_file_first_up_to_limit`。Python のテスト 32 件 OK
- 既定の 10 件で切ると以前より返る数が減る。足りなければ `total` を見て `limit` を上げる

## まとめ
- 再利用: **メモの使用 1**（`sidon_window_bound`、前の問題のメモを次の問題で使った初めての例。ドッグフーディング全体で 2 / 7）。メモは計画の検索で 1・2 位、`check` の `related_by_meaning` でも該当の `sorry` に出た。仮説（同じ分野を続ければメモが出て使われる）はこの 1 件では当たった。実数の段の補題は検索で出たが、定数が違うので証明を写して直した（再利用というより雛形）
- Aquifer に足りなかったもの: `check` の `suggestions` の無関係な `apply` 候補（2 回目。展開した定義の結論との単一化で、残りの条件が満たせないもの）。`search(source=…)` の `limit`（直した）
- 数値の下調べ（Python）が方針を決めた。メモの形（{0, …, N}）のままでは小さい N で足りないことを、Lean に入る前に見つけられた

## 5 改修（同じ日、2 回出た候補）: `check` の `suggestions` の使えない `apply` 候補
- 原因: 候補の型から引数と結論を取り出すとき（`forallMetaTelescopeReducing`）と、ゴールから仮定を取り出すときに、既定の透過度で定義を展開していた。`Green59.IsSmooth y 0` は `∀ p ∈ primeFactors 0, ↑p ≤ y` に開かれて、結論 `↑p ≤ y` が実数の不等式のゴールと合い、`k ∈ primeFactors 0` が残った。ゴールの `IsSidon S` も、格納された `IsSidon {1, 2, 4, 8, 13}` も、和の等式からの `∨` に開かれて合っていた
- 修正（`lean/Aquifer/Serve/Search.lean`）: 両方とも reducible な定義だけを展開する（`conclusionTelescope`、ゴール側は `withReducible`）。単一化そのものは従来どおり既定の透過度
- テスト `AquiferTest/ServeSearch.lean`: 定義 `AllLe y s := ∀ p ∈ s, p * 2 ≤ y` の `allLe_nil` が、`k * 2 ≤ y` のゴールに出ず、`AllLe 3 []` のゴールには `exact` で出る。修正前のコードでは `[[k ∈ []]]` の候補が出て失敗する（はじめ `p + 1 ≤ y` で書いたら、`+ 1` が識別木で任意の項扱いになり、修正前でも通ってしまった）
- 結果: 骨組み（`sorry` 3 つ）の `check` で、`Green59.isSmooth_zero` と `IsSidon` の例 3 件が消えた。`IsSidon ↑(Finset.image …)` のゴールには、展開しなくなったのでメモの `isSidon_image_sub` が `exact`（`proof_checked`）で出た。Lean のテスト・Python のテスト 32 件・検索の回帰テスト 12/12 は通った
