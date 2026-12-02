# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-03（Claude。ユーザーの問いを受けて中核を「作業台・先行調査・図書館」に置き直した（ADR 0024）。段階 3・4 は凍結。次はふりかえりと、中核に沿った改修の周。その前に Erdős 50 `erdos_50_singular` を verify L1）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。

2026-12-03 から、中核を **A 作業台・B 先行調査・C 図書館** に置き直した（[ADR 0024](decisions/0024-workbench-prior-art-library.md)。18 問の記録で goal 検索・`resolve`・`expand` はほぼ使われず、時間は Lean・Mathlib との摩擦と先行の証明探しに使った）。正規化・ID は維持だけ、段階 3・4 は凍結。

2026-12-01 から、まず**本人の再利用（Lean のメモ化基盤）**を主用途にする（[ADR 0016](decisions/0016-memoization-base-policy.md)）。難しい定理を Aquifer を使って実際に証明し、詰まった箇所から改修を入れる（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。この期間の結果は効果の測定として扱わない。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮、評価 3 で採用した実行は 41〜147 秒）。ただし AI が自分から検索を呼ぶかが律速。独立に選んだ課題では効果が見えていない | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/stage2/`、`bench/workstate/`、`bench/history/` |
| ドッグフーディング（18 問） | すべて verify L1。競技の幾何 3 問（USAMO 1988 P4・IMO 2025 P2・Bulgaria 1998 P2）と formal-conjectures の Erdős 12 問（16・30 `erdos_turan`・168・30 `lindstrom`・`balogh_furedi_roy`・`obryant`・`singer`・`isEquivalent_sqrt`・36 `upper.MRS_1956`・41 `pairwise`・36 `haugland_1996` ほか 2 主張・43 `parts.ii`・44 `empty_start`）と Erdős 50 `schoenberg`（Schoenberg の定理。篩・中国剰余・素数の積の単射性で原子がないことを示す）・`singular`（割り切り方による自己相似な分解と、縮めた写しの和の特異性の判定法。Mertens の第 3 定理の代わりに第 1 定理の上からの評価を自分で証明）。問題をまたいだメモの使用は 10 / 17（50 `singular` は `schoenberg` の一般の補題を 10 件ほど。44 は Erdős 30 `singer` の h(N) ≥ (1 − ε)√N の系で、言葉の検索の 1 位。43 は Erdős 30 の h(N) ~ √N と Bose–Chowla を言葉の検索で。41 `pairwise` は Erdős 30 の Lindström の上界を言葉の検索で、窓の 2 乗和を `grep` で見つけて使った）（分野を Sidon 集合に固定した後の 4 問。`isEquivalent_sqrt` は上界と下界のメモを検索で見つけて組み合わせた。`obryant` は BFR のメモの定数を締めただけ。`singer` は下界で上界のメモと無関係）。検索で見つけて使ったのは Compfiles の補題 2 件と Mathlib の補題 3 件（`singer` の弱い素数定理は言葉の検索でモジュールを見つけた）。`carter_hunter_obryant` は論文が約 4 万件の LP に頼るので見送った。`balogh_furedi_roy` は研究論文の結果で、論文の場合分けの穴を数値で見つけて直した形で 1 セッションで証明した。直した不便は検索の言い方の弱さ、`check` の出力の長さ、名前の推測、外部の証明のリンク、import の外との衝突など | `dogfood/log/`、見直し `dogfood/reviews/` |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象: docstring・名前・型の記号の列。式で書いた問い合わせも当たる。ADR 0023）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`、`dogfood/Bulgaria1998P2.lean`、`dogfood/Erdos16Variant.lean`、`dogfood/Erdos30ErdosTuran.lean`、`dogfood/Erdos168Limit.lean`、`dogfood/Erdos30Lindstrom.lean`、`dogfood/Erdos30BFR.lean`、`dogfood/Erdos30OBryant.lean`、`dogfood/Erdos30Singer.lean`、`dogfood/Erdos30IsEquivalentSqrt.lean`、`dogfood/Erdos36MRS.lean`、`dogfood/Erdos41Pairwise.lean`、`dogfood/Erdos36Haugland.lean`、`dogfood/Erdos43PartsII.lean`、`dogfood/Erdos44EmptyStart.lean`、`dogfood/Erdos50Schoenberg.lean`、`dogfood/Erdos50Singular.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（3 件）、`dogfood/Memo/Sidon.lean`（Erdős–Turán の不等式、Lindström の上界、窓の数の分散、Lindström の数え上げのゆとり、Balogh–Füredi–Roy・O'Bryant の上界、Bose–Chowla の構成、h(N) の上界・下界と h(N) ~ √N、無限の Sidon 集合の liminf A(N)/√N = 0、差の交わらない 2 つの Sidon 集合の構成、最大の Sidon 部分集合の存在など 65 件）、`dogfood/Memo/Counting.lean`（ブロックごとの最大、互いに素な数の個数、Tannery による平均の極限、離散の中間値、中国剰余での数え上げ 6 件）、`dogfood/Memo/Density.lean`（自然密度: 周期的な集合、近似からの密度、p 倍・和・一意性など 8 件）、`dogfood/Memo/Totient.lean`（Schoenberg の定理（周期的な集合の中の形）、∏(1 − 1/p) の単射性、篩った剰余の数え上げ、割り切り方による分布の自己相似な分解、分布関数の連続性と純特異性（Erdős 1939）、Mertens の第 1 定理の上からの評価など 79 件）、`dogfood/Memo/Singular.lean`（縮めた写しの和が Lebesgue 測度と特異になる判定法など 5 件）、`dogfood/Memo/Overlap.lean`（最小の重なりの問題: 広げると M(nk) ≤ k M(n)、M(n+1) ≤ M(n) + 2、1 つの値からの limsup の上界、分数の分割の丸め、有理数の段関数からの limsup の上界（Swinnerton-Dyer）など）、`dogfood/Memo/Bernoulli.lean`（独立な 0/1 座標の期待値を有限の和で: 独立性、期待値以下の点の存在、4 次モーメント）。収録は計 243 件（`search(source="memo")` の数の和、2026-12-03）。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。
- 検索の回帰テスト: `server/.venv/bin/python dogfood/search_regress.py`（記録から集めた 18 件、18/18）。

## 次の作業

進め方とルールは [dogfood/README.md](../dogfood/README.md)（改修 → 使用 → 改修、2 回以上出た候補は次の問題の前に直す）。3 問ごとに [ふりかえり](retro/README.md)（最新: [2026-12-02 の 4 回目](retro/2026-12-02-4.md)）。

1. 次: ふりかえり（前回から 3 問: 44・50 `schoenberg`・50 `singular`。層 1 の新しい問い「設計の前提」を初めて使う。`metrics.py` の道具の出現数）。続けて改修の周を、中核に沿って次の順で:
   - B 先行調査の最小版: formal-conjectures の主張から、外部の Lean の証明（`formal_proof` のリンクと、Q-PRIOR-1 で決めた公開リポジトリ）と、作業ファイル・メモで証明済みかを返す。下の候補 [2]（`source=` が dogfood の証明を unproven のまま返す）もここで直す
   - A 作業台: モジュールの宣言の名前の一覧（下の候補「API を名前だけで一覧」）
   - その後の使用の周は Erdős 51 から（50 の残り `erdos_50` は未解決）。記録に B の結果（先行の証明が着手前に見つかったか）を書く
2. 改修の候補（[回数] は記録に出た回数。済んだもの・1 回だけで再発しなかったものは消し、git の履歴と記録に任せる）:
   - [—] メモの自動収録・重複の束ね・来歴、使われないメモの整理（ADR 0016・0018 の方針から。記録には未出）
   - [1] `check` の上限 60 秒で、重いカーネルの計算（証明書の `decide +kernel`）を作業ファイルに置けない（[記録](../dogfood/log/2026-12-02-erdos36-haugland.md) friction 1）
   - [1] メモに移すとき、メモのファイルの `open` で名前が曖昧になる（同 friction 2）
   - [2] `search(source="erdos:36")` が、dogfood で証明した主張（`MRS_1956`・`haugland_*`）を `unproven` のまま返し、作業ファイルの証明に行き着けない（作業ファイルは索引になく、メモには出典がない。2026-12-02 再接続後の確認で気づいた。[50 singular](../dogfood/log/2026-12-03-erdos50-singular.md) friction 1 で `erdos:50` の `schoenberg` も）
   - [1] `check` の `sorry_decls` に、`sorry` の補題を使うだけの宣言も並び、直接 `sorry` を含む宣言と区別できない（同 friction 2）
   - [1] Mathlib の 1 つのモジュールの API を名前だけで一覧できず、ソースを `grep` した（約 12 回。同 friction 5）。`search(name=)` も `finset_sum` → `finsetSum` の改名に届かない（同 friction 3 の残り）
   - [1] 言葉の検索が docstring のない `exists_pos_setLIntegral_lt_of_measure_lt`（ε-δ の絶対連続性）に届かない（同 friction 6）
   - [1] メモの補題が結論から構造を落としていた（Bose–Chowla の法の構造。43 の friction 1）
   - 2026-12-03 の 50 `singular` で直したもの: 未知の名前の `did_you_mean` に、最後の部分の隣り合う 2 語を camelCase で繋いだ名前を先に出す（`tendsto_finset_sum` → `tendsto_finsetSum`）。誤りと同じ行の非推奨の警告の 1 行目を誤りの `deprecated` に付ける（`Nat.totient_mul_of_prime_of_dvd` → `Nat.totient_mul_of_dvd`）。どちらも単体テストと MCP 経由（再接続なし）で確認
   - 2026-12-02 改修の周 4 回目で直したもの（続き）: `check` で「declaration uses `sorry`」の警告を行番号だけ（`sorry_lines`）にした（`sorry_decls` と重複。Erdős 50 friction 3）。適用の誤り（「Function expected」「Application type mismatch」）の先頭の定数に `c₀`・`c'` があれば `did_you_mean` に出す（`Finset.prod_le_one` → `Finset.prod_le_one₀`。同 friction 2）。どちらも実際の Lean で確認、MCP 経由は再接続後
   - 2026-12-02 改修の周 4 回目で直したもの: 言葉の検索の語彙のずれ（Q-NL-1、[ADR 0023](decisions/0023-mathlib-type-tokens-in-nl-search.md)）。Mathlib の定理を型の記号の列（`typeTokens`）と隣り合う 2 語で索引に入れ、docstring のない定理も加えた。句は語の上位 50 件の中だけ、メモの押し上げは 2.0。式だけの問い合わせ（`f (i + 1) - f i` → `Finset.sum_range_sub` 2 位）。最初の検索が 41 秒・以後 0.7 秒・メモリ 1.6 GB。ツールの説明が変わったので MCP 経由の確認は再接続後。オフラインで重みを試す道具は残していない（scratchpad。要れば `nl.NLIndex.load` に `mathlib_doc_page` の写しを渡す）
   - 2026-12-02 の 50 で直したもの: `search(name=)` の `limit` が 20 を超えると失敗していた → 20 に切り詰める。このとき再接続なしで新しいコードが使われ、`server_*` の注記も出ないことを MCP 経由で確認した（ADR 0022）
   - 2026-12-02 改修の周 3 回目（続き）: ユーザーの依頼で、`server/aquifer_mcp/*.py` の変更を次のツールの呼び出しで読み込み直すようにした（`hot.py`、ADR 0022。Lean のプロセスと試行の記録は引き継ぐ。失敗したら前のコードで答えて `server_reload_error`）。区切りの手作業は `/clear` だけ。`attempt_*` も結果を `finish` に通すようにした。単体テストは別名のパッケージの写しで読み込み直しを確かめた。MCP 経由は再接続後
   - 2026-12-02 改修の周 3 回目で直したもの: 回帰テストの Erdős 16 の失敗。原因は 3 つ。(1) `check` の `related_by_meaning` のクエリに作業ファイルの名前空間（`Erdos16VariantDogfood.Q` → "erdos 16 variant dogfood"）が入っていた → 定義名の最後の部分だけにした。(2) メモの押し上げがメモのファイルのヘッダー（全項目で共通、「Erdős 30 …」）にも一致していた → 項目自身の本文（名前・要約・docstring・型）だけで数える。(3) クエリの 1 語（"prime"）だけに一致したメモも押し上げていた（コメントの意図と違った）→ 異なる 2 語以上。回帰のケースのクエリは今の `check` が作る形に直した。`∃ᵉ` の linter 警告は MCP 経由で `style_warnings: 3` を確認
   - 2026-12-02 の 44 で直したもの: `check` の「`∃` syntax is preferred over `∃ᵉ`」（上流の主張を写すと毎回出る）を `style_warnings` に数える（単体テスト済み。MCP 経由は再接続後）。改修の周 2 回目の `memo` の分野の説明と `provenance_sets` は MCP 経由で確認済み
   - 2026-12-02 改修の周 2 回目で直したもの: `memo:Sidon` の一覧を MCP 経由で確認。各行に同じ来歴が繰り返され応答の約 6 割を占めたので、`provenance` を応答の `provenance_sets` の番号にした（全応答で共通）。分野の説明をヘッダーの最初の行ではなく最初の文にした。`search(name=)` で空白を語の区切りにし、0 件なら欠けてよい語を 1 つ増やす（`"IsEquivalent tendsto_div"` が 0 件 → `Asymptotics.IsEquivalent.div` など 5 件。Lean 側は MCP 経由で確認済み）
   - 2026-12-02 改修の周で直したもの: メモの分野ごとの一覧（`search(source="memo")` で分野、`source="memo:Sidon"` で名前・1 行の説明（docstring の最初の文、なければ型）・状態・公理。Sidon 全 66 件で約 1.4 万字、既定の 10 件で約 2 千字）。スキルの原則 1 に書いた。再接続後に MCP 経由で確かめる。`check` の `sorry_decls` は MCP 経由で確認済み（並びが宣言の逆順。害はないので候補にしない）
   - 2026-12-02 の 43 で直したもの: `check` で `sorry` を含む宣言を名前だけ（`sorry_decls`）にした（骨組み 11 件で約 3 千字。再接続後に確認）
   - 2026-12-02 ふりかえり 4 で直したもの: `search(source=)` の一覧を縮めた（行の `axioms` は応答の `axiom_sets` の番号、`sources` は頼んだもの以外の `other_sources`。20 行で約 21% 減。再接続後に MCP 経由で確認済み）、`memo_sync.py --provenance`（メモのコミットの後に来歴だけを作り直す、約 3 秒。確認済み）
3. 次のふりかえり: 3 問の後。Palomar の審査の状態、[ふりかえり 4](retro/2026-12-02-4.md) の Try 1（見送りの記録が出典付きか）・Try 2（最大の 1 ターンあたりのコンテキストが 15 万以下か）・`search(source=)` の 1 回あたりの字数を見る

## 投稿（非同期）

- Erdős 30 `balogh_furedi_roy`・`obryant`: Palomar に申請済み（submission `g0kawo8fh80o`、https://github.com/nyapicom/erdos30-sidon-bounds commit 6b66ea7）。機械的な検証は通過。2026-12-02 09:36 UTC から審査待ち（Challenge の表示の処理が pending のまま。11:25 UTC の確認でも同じ、`review_service_issue` は null）。次のふりかえりで状態を見る。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
