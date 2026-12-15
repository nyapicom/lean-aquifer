# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-16（Erdős 83 `ahlswede_khachatrian` の Finish）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)。効果の測定ではない）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮）。ただし AI が自分から検索を呼ぶかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（33 問） | すべて verify L1（競技の幾何 3 問、formal-conjectures の Erdős 27 主張: 16・30 の 7 主張・36・41・43・44・50 `schoenberg`・`singular`・53 `upper`・59 EFR・61 `erha89`・`bnss23`・`p5`・`c5`・65 `parts.i`・70 `erdos_rado`・78 `nonconstructive`・79 `erdos_79`・80 `parts.i`・81 `variants.split`・82 `F_upper_bound`・83 `extremal`・`ahlswede_khachatrian`・168）。問題をまたいだメモの使用は 13 / 25（同じ分野が続いたとき）。道具の使われ方は ADR 0024 の表 | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib も対象。ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（作業ファイル 32 個）。メモは `dogfood/Memo/*.lean` の 18 分野・計 544 件（memo_sync の数）（一覧は `search(source="memo")`）
- 起動・メモの同期・回帰テストは [dogfood/README.md](../dogfood/README.md) の「道具と場所」

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)（Work は subagent、`/clear` は Plan と Finish の後、改修候補は費用で並べる）。3 問ごとに [ふりかえり](retro/README.md)（最新: [9 回目](retro/2026-12-15.md)）。

1. 次: 改修だけの周（候補が 5 件を超えた。ルール 4）。回数 2 の「`note_hidden_args` が出ない」と、30 分で直せる「`search(name=)` の誤った `work_proof`」は必ず直す。候補が 5 件以下になるまで費用の大きい順に
2. その後、83 の次の主張から番号順に 1 問。ふりかえり 10 はその問題の後（83 AK は 2 セッション、[記録](../dogfood/log/2026-12-16-erdos83-ak.md)。先行の証明 joshlf/pnp があり投稿しない）

### 改修候補（`[回数|費用]`、費用の大きい順）

番号は [82 の記録](../dogfood/log/2026-12-11-erdos82-upper.md)・[83 AK の記録](../dogfood/log/2026-12-16-erdos83-ak.md)（AK と書く）の friction。周 19 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- `prior_art`・`public_proofs` が主張の名前でしか探さず、定理の通称（"Ahlswede–Khachatrian"、"complete intersection theorem"）・別の定義で書かれた完全な証明（joshlf/pnp）を出さない `[1|7]`（AK 1）
- 冒頭コメントの `/-` を含むパスで閉じないコメントになり、`check` が位置なしの「could not parse the file header」だけを返す `[1|6]`（2）
- `rw`・`simp only` が表示の同じ別インスタンス（`Classical` と `DecidableEq`）や誤って推論された暗黙の引数（`card_eq_sum_card_fiberwise` の `s`）で失敗し、`note_hidden_args` が出ない `[2|4]`（8、AK 7）
- 宣言全体で heartbeats を使い切ったのに、`note_timeout_defeq` がインスタンスの違いを疑うよう示す `[1|4]`（15）
- 関数を量化した補題を `rw` に `_` で渡すと失敗する `[1|3]`（4）
- `search(source="erdos:N")` が兄弟の主張の証明の補助モジュールにある一般の道具を示さない `[1|3]`（AK 2）
- `apply` の単一化の失敗に `library_fixes`・変種が付かない `[1|1]`（AK 3）
- 言葉の query で `Fin.card_filter_val_lt` が出ない（式なら出る）`[1|1]`（AK 5）
- 「simp made no progress」の goal に `Fin.revPerm_symm` のような畳む補題の示唆がない `[1|1]`（AK 6）
- 未知の名前 `coe_powersetCard` の `did_you_mean` が無関係な `Set.powersetCard.*` だけ `[1|1]`（AK 9）
- 新しいメモ領域を import した作業ファイルの `check` が「imports outside the served environment」で止まり、`memo_sync.py` を先に、と示さない `[1|1]`（AK 11）
- `memo_sync.py` が 5 分 19 秒`[1|1]`（AK 12）
- メモへ移すと移動先の `open Filter` で名前が曖昧になる`[1|1]`（[83](../dogfood/log/2026-12-15-erdos83-extremal.md) Finish 1）
- `search(name="exists_push")` が Mathlib の `Vector.exists_push` に作業ファイルの `work_proof` を付ける（短い名前の照合による誤リンク）`[1|0]`（AK 10）

### 投稿の進行

- Erdős 82 `variants.F_upper_bound` は 2026-12-15 に申請（submission `6hzaodz88cu0`、[nyapicom/erdos82-regular-induced](https://github.com/nyapicom/erdos82-regular-induced) commit dbb06e4）。登録簿・上流に先行なし。事前検査は警告・エラーなしで通過。ふりかえり 9（同日）の時点で審査なし。[記録](../dogfood/log/2026-12-11-erdos82-upper.md)
- Erdős 65 `parts.i`（[PALOMAR-…-000048](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1)）・70 `erdos_rado`（[…-000051](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000051&version=1)）は登録済み。65 の上流 #10438 はマージ済み
- Erdős 80 `parts.i` は 2026-12-15 に登録（再申請 `m6qx9sd11xvw`、審査は指摘なし）。`registered_url` はまだ空。出たら開発計画に書き、上流へのリンクの PR はユーザーの指示を受けて。上流 [#8934](https://github.com/google-deepmind/formal-conjectures/pull/8934)（同じ定理の独立した証明）は開いたまま。[記録](../dogfood/log/2026-12-11-erdos80-books.md)
- 投稿では formalization.yaml を `check-jsonschema` で確かめ、`classification.arxiv` を必ず書く

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
