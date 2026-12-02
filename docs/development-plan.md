# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-02（Claude。Erdős 36 `haugland_1996`・`haugland_2022`・`variants.exists` を証明（Swinnerton-Dyer の上界を有限の和で）。Erdős 30 の 2 主張を Palomar に申請。メモに来歴）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。

2026-12-01 から、まず**本人の再利用（Lean のメモ化基盤）**を主用途にする（[ADR 0016](decisions/0016-memoization-base-policy.md)）。難しい定理を Aquifer を使って実際に証明し、詰まった箇所から改修を入れる（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。この期間の結果は効果の測定として扱わない。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮、評価 3 で採用した実行は 41〜147 秒）。ただし AI が自分から検索を呼ぶかが律速。独立に選んだ課題では効果が見えていない | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/stage2/`、`bench/workstate/`、`bench/history/` |
| ドッグフーディング（14 問） | すべて verify L1。競技の幾何 3 問（USAMO 1988 P4・IMO 2025 P2・Bulgaria 1998 P2）と formal-conjectures の Erdős 11 問（16・30 `erdos_turan`・168・30 `lindstrom`・`balogh_furedi_roy`・`obryant`・`singer`・`isEquivalent_sqrt`・36 `upper.MRS_1956`・41 `pairwise`・36 `haugland_1996` ほか 2 主張）。問題をまたいだメモの使用は 7 / 13（41 `pairwise` は Erdős 30 の Lindström の上界を言葉の検索で、窓の 2 乗和を `grep` で見つけて使った）（分野を Sidon 集合に固定した後の 4 問。`isEquivalent_sqrt` は上界と下界のメモを検索で見つけて組み合わせた。`obryant` は BFR のメモの定数を締めただけ。`singer` は下界で上界のメモと無関係）。検索で見つけて使ったのは Compfiles の補題 2 件と Mathlib の補題 3 件（`singer` の弱い素数定理は言葉の検索でモジュールを見つけた）。`carter_hunter_obryant` は論文が約 4 万件の LP に頼るので見送った。`balogh_furedi_roy` は研究論文の結果で、論文の場合分けの穴を数値で見つけて直した形で 1 セッションで証明した。直した不便は検索の言い方の弱さ、`check` の出力の長さ、名前の推測、外部の証明のリンク、import の外との衝突など | `dogfood/log/`、見直し `dogfood/reviews/` |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib の docstring も対象）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`、`dogfood/Bulgaria1998P2.lean`、`dogfood/Erdos16Variant.lean`、`dogfood/Erdos30ErdosTuran.lean`、`dogfood/Erdos168Limit.lean`、`dogfood/Erdos30Lindstrom.lean`、`dogfood/Erdos30BFR.lean`、`dogfood/Erdos30OBryant.lean`、`dogfood/Erdos30Singer.lean`、`dogfood/Erdos30IsEquivalentSqrt.lean`、`dogfood/Erdos36MRS.lean`、`dogfood/Erdos41Pairwise.lean`、`dogfood/Erdos36Haugland.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（3 件）、`dogfood/Memo/Sidon.lean`（Erdős–Turán の不等式、Lindström の上界、窓の数の分散、Lindström の数え上げのゆとり、Balogh–Füredi–Roy・O'Bryant の上界、Bose–Chowla の構成、h(N) の上界・下界と h(N) ~ √N、無限の Sidon 集合の liminf A(N)/√N = 0 など 53 件）、`dogfood/Memo/Counting.lean`（ブロックごとの最大、互いに素な数の個数、Tannery による平均の極限など 4 件）、`dogfood/Memo/Overlap.lean`（最小の重なりの問題: 広げると M(nk) ≤ k M(n)、M(n+1) ≤ M(n) + 2、1 つの値からの limsup の上界、分数の分割の丸め、有理数の段関数からの limsup の上界（Swinnerton-Dyer）など）、`dogfood/Memo/Bernoulli.lean`（独立な 0/1 座標の期待値を有限の和で: 独立性、期待値以下の点の存在、4 次モーメント）。収録は計 124 件。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。
- 検索の回帰テスト: `server/.venv/bin/python dogfood/search_regress.py`（記録から集めた 12 件、12/12）。

## 次の作業

進め方とルールは [dogfood/README.md](../dogfood/README.md)（改修 → 使用 → 改修、2 回以上出た候補は次の問題の前に直す）。3 問ごとに [ふりかえり](retro/README.md)（最新: [2026-12-02 の 2 回目](retro/2026-12-02-2.md)）。

1. 次の使用: ふりかえりの後（3 問たった: 36 `MRS_1956`・41 `pairwise`・36 `haugland_*`）。規則で番号順に次の主張（Erdős 43 `parts.i` から）。直前の 36 `haugland_*` は 1 セッション（[記録](../dogfood/log/2026-12-02-erdos36-haugland.md)。上流の PR #8432 に強い結果があるので投稿しない）
2. 改修の候補（[回数] は記録に出た回数。済んだもの・1 回だけで再発しなかったものは消し、git の履歴と記録に任せる）:
   - [—] メモの自動収録・重複の束ね・来歴、使われないメモの整理（ADR 0016・0018 の方針から。記録には未出）
   - 言葉の検索の語彙のずれ（Mathlib の補題が出ない）は、改修ではなく [Q-NL-1](open-questions.md) に例を集める（2 件）
   - [—] `search(source=...)` の一覧が 1 回約 6 千字（公理の配列が 20 件分）。不変条件 4（全応答で公理を返す）と両立する縮め方を決めてから（[ふりかえり 3](retro/2026-12-02-3.md) の Try 2）
   - [1] メモの補題を Aquifer でなく `grep` で探した（同 friction 4。もう一度出たら、分野ごとの一覧を返す道具を考える）
   - [1] `check` の上限 60 秒で、重いカーネルの計算（証明書の `decide +kernel`）を作業ファイルに置けない（[記録](../dogfood/log/2026-12-02-erdos36-haugland.md) friction 1）
   - [1] メモに移すとき、メモのファイルの `open` で名前が曖昧になる（同 friction 2）
   - [1] `verify` が import を 2 回読む（compile と監査が別のプロセス）。重い import で数分かかる。上限は 600 秒にした（[記録](../dogfood/log/2026-12-02-erdos36-mrs.md) friction 4）
   - [1] メモが外部のコーパス（Compfiles）の補題を import していて、外に出すとき書き直しが要った。メモの注釈に作業ファイルのパスが入っていた（[投稿の記録](../dogfood/log/2026-12-02-publish-erdos30-bounds.md)）
   - 2026-12-02 に直したもの: メモの検索結果の来歴（`provenance`: 宣言を入れた commit の件名・日付・モデル、変更があればその commit、Lean・Mathlib の版。`memo_sync.py` が git から作り、サーバーは更新時刻で読み直す。再接続の後に MCP 経由で確かめる）、`related_by_meaning` を `sorry` のゴールだけに（失敗した tactic の行では毎回無関係だった。2 回出た候補）、`verify` の上限 600 秒（どちらも 2026-12-02 の再接続後に MCP 経由で確認: `sorry` の行だけに候補が出る、`Erdos36MRS.lean` の `verify` が L1 で通る）、アクセント付きの名前の検索、メモのコーパスの等式の補題、メモのファイル自体の `check`（MCP 経由で確認済み）、`search(name=)` が完全一致の名前を返さない（[記録](../dogfood/log/2026-12-02-erdos30-singer.md)の 5）
3. 次のふりかえり: 今（3 問たった）。Palomar の審査の状態もこのとき見る（[最新](retro/2026-12-02-3.md)の Try 1・2 を判定する）

## 投稿（非同期）

- Erdős 30 `balogh_furedi_roy`・`obryant`: Palomar に申請済み（submission `g0kawo8fh80o`、https://github.com/nyapicom/erdos30-sidon-bounds commit 6b66ea7）。機械的な検証は通過、2026-12-02 09:36 UTC から審査待ち（表示の処理が pending のまま）。次のふりかえりで状態を見る。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
