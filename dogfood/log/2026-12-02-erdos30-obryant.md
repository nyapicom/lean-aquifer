# 2026-12-02 Erdős 30 `variants.obryant`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。`verify(Erdos30OBryantDogfood.obryant)` → passed、trust L1（propext, Classical.choice, Quot.sound）。
主張は formal-conjectures の `Erdos30.erdos_30.variants.obryant`（十分大きい N で h(N) ≤ √N + 0.99703 N^{1/4}）と同じ（`example : type_of% … := obryant` で確かめた）。
方法: `balogh_furedi_roy` と同じ論法（窓の数の分散と Lindström の数え上げのゆとり）で、実数の段の定数だけを締めた。O'Bryant の論文は読んでいない。作業ファイル `dogfood/Erdos30OBryant.lean`（本体 30 行、BFR の作業ファイルと同じ形）。メモは BFR の節の実数の段 5 件の定数を締め、`sidon_card_le_obryant` を足し、`sidon_card_le_bfr` をその系にした。
所要: ふりかえりの後の同じセッションで約 20 ターン。`check` 0 回（メモはメモのファイルの `check` が使えないので `memo_sync.py` のビルドで確かめた、2 回）+ `verify` 2 回（この問題と、メモを変えた後の BFR）。

## 0 選び方（仮説）
仮説は前回と同じ（同じ分野を続けると前の主張のメモが出て使われるか）。番号順で Erdős 30 の `balogh_furedi_roy` の次。前回の記録のまとめで、同じ論法・同じ定数で主導項が成り立つと見積もってあった。

## 1 Plan
- 数値の確認（スキルに足した手順。Python）: k = x² + θx、θ = 0.99703、λ = 0.85、β = 1/25 で、窓の側 U ≤ (2 − 2θ)/β x² = 0.1485 x²、長い対の側 (2λ − 2√U)²/2 · (1 − 2β − λ) = 0.0302 x⁵、Lindström の側 λ(1 − 2λθ + λ²) = 0.0234 x⁵。余裕は θ ≈ 0.9965 で尽きる。丸めた定数の鎖（U ≤ 0.15 x²、a + b + c + d ≤ 0.775 x、q₁² + q₂² ≥ 0.42 x²、ゆとり ≥ 0.069 x³、Lindström の側 ≤ 0.024 x⁵）で 0.42 · 0.069 = 0.029 > 0.024
- tools: `search(query="upper bound on Sidon set in {1..N}: sqrt N + 0.99703 N^(1/4) for large N, O'Bryant, Balogh Füredi Roy window variance and Lindström slack", proved_only=True, limit=6)` → メモの `sidon_window_bound`・`sidon_window_bound_Icc`・`sidonWindow.eq_1`・`sidon_card_le_sqrt_add` など。**目的の `sidon_card_le_bfr`・`bfr_real` が 6 位以内に出ない**（friction 1）。**自動生成の `sidonWindow.eq_1` が節の docstring 付きで出た**（friction 2）
- 方針: 新しい補題は作らず、メモの実数の段（`bfr_real_window`・`bfr_real_long_pairs_core`・`bfr_real_long_pairs`・`bfr_real_lindstrom`・`bfr_real`）の定数を 0.99703 に合わせて締める。BFR の 0.998 は系にする（一般の方をメモに置く）

## 2 Work
- 定数の置き換えを一度に入れ、`memo_sync.py` のビルドで確かめた。誤りは系の 1 か所だけ（`add_le_add_left` の引数の形。`gcongr` + `norm_num` に替えた）。締めた実数の段は `nlinarith` の補助を変えずに 1 回で通った
- 作業ファイルは BFR の作業ファイルの名前と定数を替えただけ。`verify` 1 回で passed。メモを変えた後の BFR の作業ファイルも `verify` で passed
- 後で: 同期後、"upper bound on Sidon set: sqrt N + 0.99703 N^(1/4) for large N, O'Bryant" で `sidon_card_le_obryant` が 3 位

## 3 メモ（`dogfood/Memo/Sidon.lean` の節 BFR）
- `sidon_card_le_obryant`（新）: **O'Bryant の上界** Sidon な A ⊆ {0, …, N}、N ≥ 10⁴⁰ は |A| ≤ √N + 0.99703 N^{1/4}
- `sidon_card_le_bfr`: `sidon_card_le_obryant` の系に変えた（文は同じ）
- `bfr_real` ほか実数の段 5 件: 定数を締めた（文が変わった。使っているのはメモの中だけ）
- 節の見出しと docstring を O'Bryant まで含む形に直した

## friction
1. **アクセント付きの名前で言葉の検索が外れる**: "Füredi" だけの問い合わせで 0 件、"Furedi" なら `bfr_real`・`sidon_card_le_bfr` が出る。問い合わせの語の切り出しが `[A-Za-z]+` で、"Füredi" が "f" と "redi" に割れていた。索引の側（FTS5 の `remove_diacritics 2`）は "furedi" で持っている。Erdős・Lindström・Hölder・Möbius も同じ
2. メモのコーパスに、定義から Lean が作る等式の補題（`sidonWindow.eq_1`、`orderPairs.eq_1`）が入っていて、節の docstring を説明にして検索に出た
3. メモのファイル自体を `check` できない（2 回目。前回は試して全部「宣言済み」、今回は初めから避けて `memo_sync.py` のビルド（1 回 20 秒、誤りは生のテキスト）で確かめた）

## まとめ
- 再利用: **メモの使用**（BFR の節の論法をそのまま使い、実数の段だけ締めた。`sidon_window_blocks`・`sidon_lindstrom_slack`・`sidon_card_le_sqrt_add`・`isSidon_image_sub` などは文も変えずに使った）。問題をまたいだメモの使用は 4 / 9。仮説は当たったが、この問題は前の問題の定数の変種で、試す力は弱い
- 数値の確認で余裕（θ ≈ 0.9965 まで）が先に分かったので、Lean では誤りが 1 か所だけだった
- Sidon の分野の残り（Erdős 30）: `carter_hunter_obryant`（0.98183 + O(1)、2025 年の記録。BFR の余裕は 0.9965 で尽きるので新しい考えが要る）、`singer`（有限体の Singer 差集合と、素数の間隔の評価）、`isEquivalent_sqrt`（`singer` と上界から）。締め直しの変種ではないので分野は替えない（[ふりかえり 2](../../docs/retro/2026-12-02-2.md) の Try 2）。どちらも数セッションの見込み

## 4 改修（同じ日）
1. friction 1（30 分以内）: `server/aquifer_mcp/nl.py` の `fold`。問い合わせを NFKD で分解して結合文字を落とし、索引と同じ形にする（`fts_query`・`phrase_query`）。テストに "Füredi, Erdős and Lindström" → `"furedi" OR "erdos" OR "lindstrom"`。検索の回帰テストに "upper bound on Sidon sets by Balogh, Füredi and Roy"（2 位）を足して 13/13
2. friction 2（30 分以内）: `dogfood/memo_names.lean` が `eq_N`・`eq_def`・`eq_unfold` の名前を除く。メモの主張は 50 → 48 件
3. friction 3（2 回目）: `check` で、import の外のモジュールの定数の再宣言の誤りが 3 件以上あれば、そのファイルは served のモジュール自身（同期済みのメモなど）とみなし、ファイル自身の import で別プロセスでコンパイルし直す（`verify.py` の `compile_messages`、`lean --json`）。`environment: "own_imports"` と理由を返す。候補・宣言の監査はない。1〜2 件の衝突は従来どおり `outside_imports` を付けて返す。テスト `test_check_compiles_a_served_module_with_its_own_imports`、Python のテスト 34 件 OK。誤りを入れたメモのコピーで `compile_messages` を served のプロジェクトに直接かけ、12.7 秒で 1002 行の誤りが構造化されて返った。MCP 経由の確認は再接続の後
