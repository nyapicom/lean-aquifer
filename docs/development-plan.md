# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-06（`p5` 後の改修の周、検索回帰 22/22）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（23 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 20 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・168）。問題をまたいだメモの使用は 12 / 20（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 23 個）。メモは `dogfood/Memo/*.lean` の 14 分野・計 440 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [6 回目](retro/2026-12-03-2.md)）。

1. 改修の周の続き（時間切れの計測と診断の雑音。候補は残り 6 件で、5 件以下にする）
2. 次の問題（ルール 2 の番号順。61 の次は `c5`）。ふりかえり 7 回目はその後

## 改修の候補

`[回数|費用]`（費用は余分に使った道具の呼び出しの数の合計、— は記録にない）。費用の順。回数 2 以上か費用 10 以上は次の問題の前に直す（dogfood/README.md ルール 4）。

1. `[1|4]` `prior_art.repos` は問題番号だけで、どの主張の証明か分からない（59 EFR 2）
2. `[2|2]` 長い宣言の heartbeats の消費と重い戦術の順位（p5 12・23）。戦術に位置がある時間切れ・再帰の上限にはゴールと戦術位置を付けた。`trace.profiler.useHeartbeats` で宣言・戦術の消費を確認した。入れ子の戦術の位置と重複の扱いが残る
3. `[1|2]` `let` の局所定義で `linarith` が失敗するのに注がない（p5 24）。`nlinarith` の失敗に積の候補がない（p5 27）
4. `[3|0]` エラーの表示の雑音: 局所変数への `ambiguous`・`do` 記法・消えた変数の `did_you_mean`（bnss23 5・10、p5 3・13）。局所変数は Lean が解決した名前で判定できるか確かめる
5. `[1|1]` 各 1 件: `uses_outside_imports` の誤り（59 EFR 23）、省いたインスタンス引数の「failed to synthesize」（61 7）、`rw` の失敗に強制・β 簡約の注がない（p5 18）、使用例を返す道具がない（p5 17）
6. `[1|0]` 各 1 件: `check(only=)` の失敗で宣言ごとの通過なし、同じ誤りの重複、飛ばした `sorry` への `related_by_meaning`、`omega` の反例のメタ変数（p5 20・6・9・26）

直したものは [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

## 投稿（非同期）

状態の確認は `/Users/admin/g/erdos30-preflight/doc/status.sh submission 3000 <submission id>`。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

- Erdős 61 `p5` は 2026-12-05 に Palomar に申請済み（`renk1gm06w9f`）。次のふりかえりで審査結果を確認する。[申請の記録](../dogfood/log/2026-12-03-erdos61-p5.md)
- 登録済みの 4 件（Erdős 30 `balogh_furedi_roy`・`obryant`、53 `upper`、59 EFR、61 `erha89`）の formal-conjectures への `formal_proof` のリンクの PR: #9195（30）・#9196（53）・#9197（59）・#9198（61）。2026-12-04 に 2 人が approve、auto-merge 有効。必須チェックのワークフローが初めての貢献者なので維持者の承認待ち（`action_required`）で BLOCKED。承認を依頼済み。マージされたら索引の `formal_proof` を確かめる。手順は [記録](../dogfood/log/2026-12-02-publish-erdos30-bounds.md) の末尾。61 `erha89` の formalization.yaml の `relationship: "follows"` は v0.4 のスキーマにない（直すかはユーザーに相談）
- Erdős 61 `variants.bnss23`（https://github.com/nyapicom/erdos61-bnss23 commit b252013）: `m0jojqqk2oaz`。2026-12-03 13:14 UTC に `review-ready`（`codex:gpt-6-sol`、blocking なし・警告なし・コメントなし、`review_sha256` 625d89f6…）。2026-12-04 にユーザーの指示で登録した（`review_sha256` を直前に確かめた）。次: #9195〜#9198 がマージされた後に formal-conjectures に `formal_proof` の PR（30・53・59・61 と同じ手順）。初めての貢献者でなくなればワークフローの手動承認が要らず、維持者の手間が減るため（2026-12-04 ユーザーと決めた）。[記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)。以後の投稿は formalization.yaml を `check-jsonschema` で確かめる

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
