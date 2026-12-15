# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-15（Erdős 82 `F_upper_bound` の Palomar 申請）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（31 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 26 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・81 `variants.split`・82 `F_upper_bound`・168）。問題をまたいだメモの使用は 13 / 24（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 30 個）。メモは `dogfood/Memo/*.lean` の 17 分野・計 520 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [8 回目](retro/2026-12-11.md)）。

1. 次: [ふりかえり](retro/README.md) 9（3 問ごと）と改修の周 19（候補が 5 件を超え、回数 2 の候補がある。規則 4）
2. その後: 次の問題（規則 1。83 から）

### 改修候補（`[回数|費用]`、費用の大きい順）

番号は [82 の記録](../dogfood/log/2026-12-11-erdos82-upper.md) の friction。

- 冒頭コメントの `/-` を含むパスで閉じないコメントになり、`check` が位置なしの「could not parse the file header」だけを返す `[1|6]`（2）
- `open Filter` で `Finset`/`Filter` の同名が曖昧になり、`note_ambiguous` が型の合う改名先（`Finset.prod_le_prod₀`）を示さない `[2|5]`（10・12）
- 宣言全体で heartbeats を使い切ったのに、`note_timeout_defeq` がインスタンスの違いを疑うよう示す `[1|4]`（15）
- `rw`・`simp only` が表示の同じ別インスタンス（`Classical` と `DecidableEq`）で失敗し、`note_hidden_args` が出ない `[1|3]`（8）
- 関数を量化した補題を `rw` に `_` で渡すと失敗する `[1|3]`（4）
- `gcongr` が自分で閉じた副ゴールが見えず、後の箇条が「No goals」や未使用で失敗する `[2|2]`（14・16）
- 非推奨の置き換え先（`if_pos`→`ite_eq_left`、`ite_cond_eq_true`→`ite_eq_left_of_eq_true`）がそのまま置けない形 `[2|2]`（9・12）
- `rcases` の「Quot.lift … is not an inductive datatype」`[2|2]`: 周 18 の `note_quot` は元の場面を MCP で再現できず単体テストだけ（81 の節 2）。82 の 11 でも同じエラー（原因は束縛変数の型が強制から `ℕ` になったこと。`note_monadic_bind` で分かった）
- 推測した名前に無関係な `did_you_mean` だけが出る `[1|1]`: `Finset.sum_const_nat_mul_eq`（79 の節 2）。51・62 の先送りと同じ種類
- その他 1 回・費用 2 以下: 82 の 5・6・7・11・13・17・18・19（投稿の準備の読み取りも `lookup_guard` が止める）・20（照合の `check` が 120 秒超）（ふりかえり 9 で捨てるか決める）

### 投稿の進行

- Erdős 82 `variants.F_upper_bound` は 2026-12-15 に申請（submission `6hzaodz88cu0`、[nyapicom/erdos82-regular-induced](https://github.com/nyapicom/erdos82-regular-induced) commit dbb06e4）。登録簿・上流に先行なし。事前検査は警告・エラーなしで通過。審査はふりかえりで見る。[記録](../dogfood/log/2026-12-11-erdos82-upper.md)
- Erdős 65 `parts.i` は [PALOMAR-2026-12-11-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1) に登録済み。2026-12-13 に formal-conjectures の [#10438](https://github.com/google-deepmind/formal-conjectures/pull/10438) を提出。対象の Lean モジュールのローカルビルド、上流 CI、CLA 検査は通過。メンテナーのレビュー待ち。[記録](../dogfood/log/2026-12-06-erdos65-cycle-lengths.md)
- Erdős 70 `erdos_rado` は [PALOMAR-2026-12-11-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1) に登録済み。上流の既存リンクは PALOMAR-2026-11-27-000043。[記録](../dogfood/log/2026-12-10-erdos70-erdos-rado.md)
- Erdős 80 `parts.i` は初回申請 `owzr3sewm98g` の審査指摘3件を [修正](https://github.com/nyapicom/erdos80-books/compare/20c76b0...183e095)。Lean ビルドと metadata v0.4 のスキーマ検証は通過。[修正後の事前検査](https://github.com/nyapicom/erdos80-books/actions/runs/49092624840) は警告・エラーなしで通過し、Palomar が再申請 `m6qx9sd11xvw` を受理。次は審査結果の確認。同じ定理の独立した証明をリンクする上流 [#8934](https://github.com/google-deepmind/formal-conjectures/pull/8934) は引き続き開いている。[記録](../dogfood/log/2026-12-11-erdos80-books.md)
- Erdős 61 `bnss23`・`p5` は formal-conjectures の #9957・#10054 が 2026-12-10 にマージ済み（[記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)）。投稿では formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
