# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-03（Claude。使用の周: Erdős 53 `variants.upper` を証明した）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（19 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 16 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・168）。問題をまたいだメモの使用は 10 / 18（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 19 個）。メモは `dogfood/Memo/*.lean` の 10 分野・計 252 件（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [5 回目](retro/2026-12-03.md)）。

1. 次: Erdős 53 `variants.upper`（[作業ファイル](../dogfood/Erdos53Upper.lean)、[記録](../dogfood/log/2026-12-03-erdos53-upper.md)。verify L1、上流にリンクも公開の証明もない）を Palomar に申請する（ルール 6。手順は [投稿の記録](../dogfood/log/2026-12-02-publish-erdos30-bounds.md)）。1 区切り
2. その後: 下の候補のうち 30 分で直せるもの（2・3・5）をその場で直し、次の問題（番号順で 53 の次）

## 改修の候補

`[回数|費用]`（費用は余分に使った道具の呼び出しの数の合計、— は記録にない）。費用の順。回数 2 以上か費用 10 以上は次の問題の前に直す（dogfood/README.md ルール 4）。

1. `[1|4]` `search(source="erdos:N")` に主張ごとの category（research open/solved）・`formal_proof` の有無・本体が `sorry` かが出ず、題材の選び方（ルール 2）に served のソースを shell で読んだ（Erdős 53 friction 1）
2. `[1|3]` `get(Erdos53.sumsAndProducts)`（formal-conjectures の定義）が not found。`search(name=)` は型だけで定義の本体を返さない（同 4。`get` は中核の外だが、served の定義が引けないのは壊れている）
3. `[1|1]` `check` の style warning の中身（使わない simp の引数、非推奨の名前）は `details=true` でしか出ない（同 2）
4. `[1|0]` 失敗した `check` の `related_by_meaning` が作業中でない `sorry` の分も並べて長い（同 3）
5. `[1|0]` 構文の誤りがあっても `check` が `ok: true` で、`decl_counts` に読まれなかった宣言が出ない（同 8）

## 投稿（非同期）

- Erdős 30 `balogh_furedi_roy`・`obryant`（https://github.com/nyapicom/erdos30-sidon-bounds commit 6b66ea7）: 初回の `g0kawo8fh80o` は Palomar 側の運用の問題（`api-credits-exhausted`）で `review-failed`。2026-12-03 に同じ commit で申請し直した: submission `yvu4v6gnqj4n`（[投稿の記録](../dogfood/log/2026-12-02-publish-erdos30-bounds.md)、状態の確認は `/Users/admin/g/erdos30-preflight/doc/status.sh submission`）。審査結果が出たらユーザーに見せ、登録と formal-conjectures への PR（Google CLA が要る）は指示を受けてから。トークンはリポジトリの外（`/Users/admin/g/erdos30-preflight/secret/`）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
