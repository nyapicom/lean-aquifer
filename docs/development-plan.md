# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-11（改修の周 18）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（30 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 26 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・81 `variants.split`・168）。問題をまたいだメモの使用は 13 / 24（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 29 個）。メモは `dogfood/Memo/*.lean` の 17 分野・計 515 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [8 回目](retro/2026-12-11.md)）。

1. 次: Erdős 82 `variants.F_upper_bound`（AKS07 Thm 1.4、数セッションの見込み）の Work 1（§1 重み）。Plan 済み、骨組み `dogfood/Erdos82Upper.lean`（10 節・`sorry` 31）、[記録](../dogfood/log/2026-12-11-erdos82-upper.md)。ふりかえり 9 はこの問題の後
2. Erdős 81 `variants.split` は verify L1。上流 PR #9013 が既に Palomar の証明をリンクしていたので投稿しない。[記録](../dogfood/log/2026-12-11-erdos81-split.md)

### 改修候補（`[回数|費用]`、費用の大きい順）

- `rcases` の「Quot.lift … is not an inductive datatype」（`simp only [mem_filter, cov] at ha` が filter の述語の中を先に展開）`[1|1]`: 周 18 で `note_quot` を入れたが元の場面を MCP で再現できず、単体テストだけ（81 の節 2）
- 推測した名前に無関係な `did_you_mean` だけが出る `[1|1]`: `Finset.sum_const_nat_mul_eq`（欲しいのは `Finset.sum_const` と `nsmul_eq_mul`、79 の節 2）。51・62 の先送りと同じ種類（周 12・17 で名前の語の順位では届かず先送り）

### 投稿の進行

- Erdős 65 `parts.i` は [PALOMAR-2026-12-11-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1) に登録済み。2026-12-13 に formal-conjectures の [#10438](https://github.com/google-deepmind/formal-conjectures/pull/10438) を提出。対象の Lean モジュールのローカルビルド、上流 CI、CLA 検査は通過。メンテナーのレビュー待ち。[記録](../dogfood/log/2026-12-06-erdos65-cycle-lengths.md)
- Erdős 70 `erdos_rado` は [PALOMAR-2026-12-11-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1) に登録済み。上流の既存リンクは PALOMAR-2026-11-27-000043。[記録](../dogfood/log/2026-12-10-erdos70-erdos-rado.md)
- Erdős 80 `parts.i` は初回申請 `owzr3sewm98g` の審査指摘3件を [修正](https://github.com/nyapicom/erdos80-books/compare/20c76b0...183e095)。Lean ビルドと metadata v0.4 のスキーマ検証は通過。[修正後の事前検査](https://github.com/nyapicom/erdos80-books/actions/runs/49092624840) は警告・エラーなしで通過し、Palomar が再申請 `m6qx9sd11xvw` を受理。次は審査結果の確認。同じ定理の独立した証明をリンクする上流 [#8934](https://github.com/google-deepmind/formal-conjectures/pull/8934) は引き続き開いている。[記録](../dogfood/log/2026-12-11-erdos80-books.md)
- Erdős 61 `variants.bnss23`（PALOMAR-2026-12-04-000004）・`p5`（PALOMAR-2026-12-06-000023）: formal-conjectures の [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957)・[#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) が 2026-12-10 にマージ済み（手順は [記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)）。以後の投稿は formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
