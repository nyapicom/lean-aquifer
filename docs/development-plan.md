# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-03（Claude。Erdős 61 bnss23 の Finish、Palomar の 4 件の登録）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（22 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 19 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・168）。問題をまたいだメモの使用は 11 / 19（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 22 個）。メモは `dogfood/Memo/*.lean` の 13 分野・計 357 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [6 回目](retro/2026-12-03-2.md)）。

1. 次: Erdős 61 `variants.bnss23` の投稿（ルール 6。Plan で先行の Lean の証明なし）。erha89 と同じ形の公開リポジトリ（メモ `InducedFree`・`InducedDensity` を写す）。[記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)
2. その次: 改修の周 8（候補が 5 件を超え、回数 2 以上か費用 10 以上が 4 件ある。ルール 4）

## 改修の候補

`[回数|費用]`（費用は余分に使った道具の呼び出しの数の合計、— は記録にない）。費用の順。回数 2 以上か費用 10 以上は次の問題の前に直す（dogfood/README.md ルール 4）。

1. `[2|16]` 長い作業ファイル（約 2100 行）で `check` が 60 秒の上限（`AQUIFER_REQUEST_TIMEOUT`）を超え、その後の呼び出しもサーバーの再起動待ちで時間切れが続いた。ファイルの一部だけを `check` する手段がない（bnss23 friction 11・13）
2. `[1|4]` `prior_art.repos` は問題番号だけで、どの主張の証明か分からず `gh api` で読んだ（59 EFR friction 2）
3. `[3|3]` 決定可能性・インスタンスだけが違う型の不一致に `note_hidden_args` が出ないことがあり、`differs` は束縛変数の名前の違いしか示さない（Erdős 61 friction 4、bnss23 friction 4・8）
4. `[3|1]` `open Filter` で曖昧な名前（`mem_sdiff`・`mem_pi`）が別の名前空間に解決され、エラーが曖昧さを示さない。`outside_imports` に無関係な定数が付く（Erdős 61 friction 9、bnss23 friction 2・9）
5. `[2|0]` `note_hidden_args`（「表示の上では現れる」）が誤って付く: 部分項として現れない `rw` の失敗（`2 * c * #B` の `c * #B`、`set` の定義の中だけにある変数）（bnss23 friction 3・12。注記を信じれば check 1 ずつ）
6. `[1|1]` `search(source="erdos:N")` の並びが名前の順で、ファイルの中の順（ルール 2 の番号順）が分からない（bnss23 friction 1）
7. `[1|1]` `uses_outside_imports` が、自分の import では別のインスタンスで通る宣言にも出る（59 EFR friction 23）
8. `[1|1]` 省いた明示できるインスタンス引数の「failed to synthesize」に手がかりがない（Erdős 61 friction 7）
9. `[1|0]` エラーの表示の雑音: 連鎖のエラーに無関係な `deprecated`、`Finset.image` が `do` 記法、消えた局所変数の `did_you_mean` に無関係な定数（bnss23 friction 5・7・10）
10. `[1|2]` 調べ物のフックが、メモのパスを含む `git add` や記録の編集も止める（bnss23 friction 14）

直したもの（改修の周 7 回目: 消えた古い名前の改名の表・`search(source=)` の docstring と定義・`related_by_meaning` の繰り返し）は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

## 投稿（非同期）

状態の確認は `/Users/admin/g/erdos30-preflight/doc/status.sh submission 3000 <submission id>`。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

- 2026-12-03 11:27 UTC に 4 件を登録（ユーザーの指示。審査はどれも blocking なし・警告なし）。`registered_url` が出たら記録に足す。次はユーザーの指示があれば formal-conjectures への PR（Google CLA が要る）
  - Erdős 30 `balogh_furedi_roy`・`obryant`（https://github.com/nyapicom/erdos30-sidon-bounds commit 6b66ea7）: submission `hjtrsnfu8d4z`。[記録](../dogfood/log/2026-12-02-publish-erdos30-bounds.md)
  - Erdős 59 `variants.erdos_frankl_rodl`（https://github.com/nyapicom/erdos59-efr commit 54ba523）: `p8ghjuvwaems`。[記録](../dogfood/log/2026-12-03-erdos59-efr.md)
  - Erdős 53 `variants.upper`（https://github.com/nyapicom/erdos53-sums-products commit 6c8ffe8）: `p1hdq4hcb87q`。[記録](../dogfood/log/2026-12-03-erdos53-upper.md)
  - Erdős 61 `variants.erha89`（https://github.com/nyapicom/erdos61-erdos-hajnal commit a0cf707）: `qzqncz01wvv5`。[記録](../dogfood/log/2026-12-03-erdos61-erha89.md)

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
