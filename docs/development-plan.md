# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-11（Erdős 81 `variants.split` の Finish）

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

1. 次: 改修の周 18（候補が 5 件を超え、費用 10 以上の `prior_art` の見落としがあるため）。費用の大きい順に直す。その後に次の問題（81 の次から番号順）、ふりかえり 9 はその問題の後
2. Erdős 81 `variants.split` は verify L1（6 節を subagent で、詰まりなし）。上流 PR #9013 が既に Palomar の証明をリンクしていたので投稿しない。[記録](../dogfood/log/2026-12-11-erdos81-split.md)

### 改修候補（`[回数|費用]`、費用の大きい順）

- `prior_art` が served の版より後の上流の `formal_proof` 属性と Palomar の登録簿を見ない `[1|28]`: 81 は PR #9013（2026-12-02）が PALOMAR-2026-10-29-000006 をリンク済みだったのに `public_proofs`・`repos` が空。上流 main の該当ファイルの属性（と、可能なら Palomar の登録簿）を出所に足す（81 の Finish の friction 1）
- 非推奨の置き換え先がまた非推奨（`dif_pos` → `dite_cond_eq_true`）でも連鎖の終点を示さない `[1|2]`（81 の節 3）
- Lean のエラーが原因を指さない形に注記がない `[1|3]`: `simp only [mem_filter, cov]` が filter の述語の中を先に展開して `rcases` が「Quot.lift … is not an inductive datatype」、`obtain … := f ?_` の `?_` が消える（81 の節 2・3）
- `check(only=…)` が主張に `let x : T := …` を含む別の定理を `:=` で切って構文エラー `[1|1]`（81 の節 1）
- `style` の「未使用の仮定」の警告に、tactic（`linarith`）が使う仮定でも出ると添えない `[1|1]`（81 の節 5）
- 推測した名前に無関係な `did_you_mean` だけが出る `[1|1]`: `Finset.sum_const_nat_mul_eq`（欲しいのは `Finset.sum_const` と `nsmul_eq_mul`、79 の節 2）。51・62 の先送りと同じ種類（周 12・17 で名前の語の順位では届かず先送り）

### 投稿の進行

- Erdős 65 `parts.i`・70 `erdos_rado` の再申請（2026-12-11。10:28 UTC もまだ `registered_url` は空）: 審査の blocking（人間の寄与、概略と Lean の食い違い）を直して新しい submission で出した。65 は `cj0ahxjc9gtr`（commit 624a6fc）、70 は `9rqazy5nz7zt`（commit 0a1be3e）。2026-12-11 に両方 `review-ready`（blocking なし）、ユーザーの指示で同日に登録した（`review_sha256` を直前に確かめた）。2026-12-11 08:51 UTC の時点で両方とも `registered_url` は空（登録の依頼は 07:35 UTC に受理）。次: `registered_url` を確かめ、65 は URL が出たら formal-conjectures に `formal_proof` の PR を出す（2026-12-11 ユーザーの指示。`~/g/formal-conjectures-pr` の `erdos65-palomar`、#10054 と同じ形）。70 は上流に他の人のリンク PALOMAR-2026-11-27-000043 があるので出さない。[65 の記録](../dogfood/log/2026-12-06-erdos65-cycle-lengths.md)・[70 の記録](../dogfood/log/2026-12-10-erdos70-erdos-rado.md)の末尾
- Erdős 80 `parts.i`（https://github.com/nyapicom/erdos80-books commit 20c76b0）: 2026-12-11 に申請、submission `owzr3sewm98g`。事前検査 `status: pass`。次: 審査はふりかえりのときに見る。[記録](../dogfood/log/2026-12-11-erdos80-books.md)の末尾
- Erdős 61 `variants.bnss23`（PALOMAR-2026-12-04-000004）・`p5`（PALOMAR-2026-12-06-000023）: formal-conjectures の [#9957](https://github.com/google-deepmind/formal-conjectures/pull/9957)・[#10054](https://github.com/google-deepmind/formal-conjectures/pull/10054) が 2026-12-10 にマージ済み（手順は [記録](../dogfood/log/2026-12-03-erdos61-bnss23.md)）。以後の投稿は formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
