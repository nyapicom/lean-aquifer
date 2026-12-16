# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-16（90 の申請）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（35 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 28 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・81 `variants.split`・82 `F_upper_bound`・83 `extremal`・`ahlswede_khachatrian`・89 `grid_upper_bound`・90 `sawin_lattice_reduction`・168）。問題をまたいだメモの使用は 13 / 25（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 34 個）。メモは `dogfood/Memo/*.lean` の 20 分野・計 596 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [10 回目](retro/2026-12-16.md)）。

1. 次: 改修の周 22（候補 8 件 → 5 件以下。回数 2 以上の 2 件を含む）。その後の 2 問のどちらかは「仮説: 図書館」（ルール 2、ADR 0031）

### 改修候補（`[回数|費用]`、費用の大きい順）

番号は [82 の記録](../dogfood/log/2026-12-11-erdos82-upper.md)・[83 AK の記録](../dogfood/log/2026-12-16-erdos83-ak.md)（AK と書く）・[89 の記録](../dogfood/log/2026-12-16-erdos89-grid.md)（89 と書く。節ごとの番号は「節 2a-1」）・[90 の記録](../dogfood/log/2026-12-16-erdos90-lattice.md)（90 と書く）の friction。周 19 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- 先行調査が、上流の PR・リンクのない別名の公開の証明（formal-papers の `Nat.exists_sumTwoSqCount_le` の形）を主張の中身（論文の arXiv 番号・著者）から探さず、`prior_art.repos` の証明がこの主張を別名で含むかも示さない。中核 B `[3|13]`（89 P1、90 Plan 1・P1。周 21 で PR とリンクからたどる分は直した）。**次の問題の前に直す**
- `Nat.factorization_def` が `multiplicity` を返し `padicValNat` とつなぐ補題を探した `[1|3]`（89 節 1-2）
- `memo_sync.py` が 2 分半（周 21 の後も。README の目安より長い）`[1|3]`（90 Finish 17）
- `library_fixes` が役に立たない候補だけ（`Real.log_pow 2 sorry`、`Sym2.mk` に対を渡した型の不一致）`[2|2]`（89 節 2b-2、90 の 11）。**次の問題の前に直す**
- 射影 `(n, a).1` が簡約されず `rw` が失敗するのに `note_higher_order` が別の原因を示す `[1|1]`（89 節 2b-3）
- lookup_guard が補題の検索ではない読み取り（自分で書いたばかりのメモの `grep -c`、投稿のための上流の主張の写し）も止める `[2|2]`（89 Finish 16、90 の投稿 19）
- 言葉の検索「volume of closed ball … radius to the dimension」が `Measure.addHaar_closedBall` を出さない `[1|1]`（90 Plan 2）
- `simp only` の中の補題のインスタンス（`Nontrivial E`）の合成失敗が「`simp` made no progress」としか出ない `[1|1]`（90 の 3）

### 投稿の進行

- Erdős 90 `sawin_lattice_reduction` は 2026-12-16 に申請（submission `exlpeeg5eoj0`、[nyapicom/erdos90-lattice-reduction](https://github.com/nyapicom/erdos90-lattice-reduction) commit 0b35548、事前検査 pass）。審査はふりかえりのときに見る。[記録](../dogfood/log/2026-12-16-erdos90-lattice.md)
- Erdős 82 `variants.F_upper_bound` は 2026-12-15 に申請（submission `6hzaodz88cu0`、[nyapicom/erdos82-regular-induced](https://github.com/nyapicom/erdos82-regular-induced) commit dbb06e4）。登録簿・上流に先行なし。初回の審査は blocking なし・警告 1（README の概略の条件付き分布）。2026-12-16 に直して再申請（`lx1fnzvgw3zt`、commit f7fbaf8、事前検査 pass）。審査はふりかえりのときに見る。[記録](../dogfood/log/2026-12-11-erdos82-upper.md)
- Erdős 65 `parts.i`（[PALOMAR-…-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1)）・70 `erdos_rado`（[…-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1)）は登録済み。65 の上流 #10438 はマージ済み
- Erdős 80 `parts.i` は 2026-12-15 に登録（再申請 `m6qx9sd11xvw`、審査は指摘なし）。[PALOMAR-2026-12-16-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000003&version=1)。上流へのリンクの PR [#10665](https://github.com/google-deepmind/formal-conjectures/pull/10665)（2026-12-16、ユーザーの指示）。上流 [#8934](https://github.com/google-deepmind/formal-conjectures/pull/8934)（同じ定理の独立した証明）は開いたまま。[記録](../dogfood/log/2026-12-11-erdos80-books.md)

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
