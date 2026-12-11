# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-11（改修の周 17）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（29 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 25 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・168）。問題をまたいだメモの使用は 13 / 23（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 28 個）。メモは `dogfood/Memo/*.lean` の 17 分野・計 512 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [8 回目](retro/2026-12-11.md)）。

1. 次: Erdős 81 `variants.split`（分割グラフのクリーク分割 3n²/16 + O(n)）の Work。Plan は済んだ（骨組み `dogfood/Erdos81Split.lean`、6 節、冒頭の「Next:」）。[記録](../dogfood/log/2026-12-11-erdos81-split.md)。ふりかえり 9 は 81 の後（80 から数えて 2 問目なので、もう 1 問の後）
2. 改修の周 17 で直したもの（時間切れの案内・`verify` の注記・メモを読むときの案内）は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)

### 改修候補（`[回数|費用]`、費用の大きい順）

- 推測した名前に無関係な `did_you_mean` だけが出る `[1|1]`: `Finset.sum_const_nat_mul_eq`（欲しいのは `Finset.sum_const` と `nsmul_eq_mul`、79 の節 2）。51・62 の先送りと同じ種類（周 12・17 で名前の語の順位では届かず先送り）

### 投稿の進行

- Erdős 65 `parts.i`・70 `erdos_rado` の再申請（2026-12-11。10:28 UTC もまだ `registered_url` は空）: 審査の blocking（人間の寄与、概略と Lean の食い違い）を直して新しい submission で出した。65 は `cj0ahxjc9gtr`（commit 624a6fc）、70 は `9rqazy5nz7zt`（commit 0a1be3e）。2026-12-11 に両方 `review-ready`（blocking なし）、ユーザーの指示で同日に登録した（`review_sha256` を直前に確かめた）。2026-12-11 08:51 UTC の時点で両方とも `registered_url` は空（登録の依頼は 07:35 UTC に受理）。次: `registered_url` を確かめ、65 は URL が出たら formal-conjectures に `formal_proof` の PR を出す（2026-12-11 ユーザーの指示。`~/g/formal-conjectures-pr` の `erdos65-palomar`、#10054 と同じ形）。70 は上流に他の人のリンク PALOMAR-2026-11-27-000043 があるので出さない。[65 の記録](../dogfood/log/2026-12-06-erdos65-cycle-lengths.md)・[70 の記録](../dogfood/log/2026-12-10-erdos70-erdos-rado.md)の末尾
- Erdős 80 `parts.i`（https://github.com/nyapicom/erdos80-books commit 20c76b0）: 2026-12-11 に申請、submission `owzr3sewm98g`。事前検査 `status: pass`。次: 審査はふりかえりのときに見る。[記録](../dogfood/log/2026-12-11-erdos80-books.md)の末尾
- Erdős 61 `variants.bnss23`（https://github.com/nyapicom/erdos61-bnss23 commit b252013）: `m0jojqqk2oaz`。2026-12-03 13:14 UTC に `review-ready`（`codex:gpt-6-sol`、blocking なし・警告なし・コメントなし、`review_sha256` 625d89f6…）。2026-12-04 にユーザーの指示で登録した（`review_sha256` を直前に確かめた）。登録は PALOMAR-2026-12-04-000004。#9195〜#9198 のマージ後、2026-12-10 に formal-conjectures に `formal_proof` の PR [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957) を出した（同じ手順。上流 main 1315eea で `rfl`・`Iff.rfl` の照合とビルドが通過、`cla/google` 通過、ワークフローは手動承認なしで走った）。Erdős 61 `p5`（PALOMAR-2026-12-06-000023）も同じ手順で [#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) を出した（2026-12-10）。2 本とも 2026-12-10 18:06 UTC にマージ済み。[記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)。以後の投稿は formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く（スキーマでは任意だが Palomar は必須）

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
