# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-10（Erdős 65 `parts.i` を Palomar に申請）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（25 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 22 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・168）。問題をまたいだメモの使用は 13 / 21（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 24 個）。メモは `dogfood/Memo/*.lean` の 15 分野・計 454 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [7 回目](retro/2026-12-06.md)）。

1. 改修だけの周: 下の改修候補が 5 件を超える（9 件）ので、ルール 4 に従って費用の大きい順に直し、5 件以下にする。その後、次の問題（Erdős 65 の次の `research solved`）。Erdős 65 `parts.i` は証明済み（2026-12-10、`verify` L1、GKS 1984 の §2〜§5、メモ +33）で、Palomar に申請した（https://github.com/nyapicom/erdos65-cycle-lengths commit 2344fd9、submission `158wqgodhbrp`、審査はふりかえりで見る）。[作業記録](../dogfood/log/2026-12-06-erdos65-cycle-lengths.md)

### 改修候補（Erdős 65 の friction 69 件から。`[回数|費用]`、費用の大きい順）

- メモの import と末尾（名前空間が閉じているか）を Aquifer で見られず、`head`・`tail`・`grep` で見た（friction 21・33・39・43・48・49・64・69）`[8|10]`。`search(source="memo:…")` に import と末尾の状態を出す
- `omega` の失敗で原因が読めない: `set`・`let`・インスタンス違いの同じ式を別の原子として扱う、反例が変数を消す（13・14・24・32・36・58・61）`[7|10]`。`check` の `note_hidden_args` を `omega` の失敗にも付ける
- 論文の本文を Aquifer が持たず、PDF の取得（403）・描画（pdftoppm なし、Swift PDFKit）で主張を読んだ（12・29・41・44・65）`[5|8]`。中核の外（B 先行調査の延長）。描画の手順をスキルに書くだけにするか、ふりかえりで決める
- 言葉の検索で Walk・距離・漸近の補題が出ない（`Path` の位相の結果が先に出る）（6・26・63・67）`[4|6]`
- `did_you_mean` が明示引数の取り違えや存在しない補題の代わり（`neighborSet_top`、`Walk.support_concat`）を示さない（28・51・62）`[3|5]`
- 作業ファイルの `check` が通っても、メモの細かい import では足りず同期のビルドで初めて落ちる。落ちたときは Python のトレースバックだけ（8・17・19・50）`[4|4]`
- `check(only)` がファイルの private 構造体 `DescentGraph` と関連 3 件を毎回 `not_elaborated` と誤報する（10・25・34・40・42・54・66）`[7|1]`
- 同期済みのメモファイルへの `check` が 1855 秒無応答（16）`[1|1+30 分]`。メモ同期が約 5 分かかる（5・47）`[2|0]`
- `check(only)` の小さいもの: 省いた宣言の `sorry` にも候補を返す（20）、等式コンパイラで書いた省いた補題で壊れる（56）`[2|2]`。`heartbeat_profile` の `tactics` が空（68）`[1|1]`

- Erdős 61 `variants.bnss23`（https://github.com/nyapicom/erdos61-bnss23 commit b252013）: `m0jojqqk2oaz`。2026-12-03 13:14 UTC に `review-ready`（`codex:gpt-6-sol`、blocking なし・警告なし・コメントなし、`review_sha256` 625d89f6…）。2026-12-04 にユーザーの指示で登録した（`review_sha256` を直前に確かめた）。登録は PALOMAR-2026-12-04-000004。#9195〜#9198 のマージ後、2026-12-10 に formal-conjectures に `formal_proof` の PR [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957) を出した（同じ手順。上流 main 1315eea で `rfl`・`Iff.rfl` の照合とビルドが通過、`cla/google` 通過、ワークフローは手動承認なしで走った）。Erdős 61 `p5`（PALOMAR-2026-12-06-000023）も同じ手順で [#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) を出した（2026-12-10）。次: 2 本のマージを待つ。[記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)。以後の投稿は formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く（スキーマでは任意だが Palomar は必須）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
