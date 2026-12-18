# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-18（ふりかえり 13 完了: 探索予算上限・同一セッション投稿のコンテキスト分離・`metrics.py` 監視強化を適用、改修候補 3 → 2 件、97 `three_unit_distance` は Palomar `awaiting-review` へ進行）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致重複は小さい（0.3%）。別々の形式化は正規化ではほぼ一致せず出典で束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤補題は見つかれば効く（T4 で約 22% 短縮）。AI が自発的に検索するかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（44 問） | すべて verify L1（幾何 3 問＋Erdős 37 主張: 16〜97・156・158・168・329）。問題横断のメモ再利用 25 / 37（直近 9 問連続、`grep_outside` 19 問連続 0） | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。`AQUIFER_NL_MATHLIB=on` で Mathlib も対象、ADR 0023）、`check`（候補・`did_you_mean`・`deprecated`・欠落インスタンス）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（44 ファイル）。メモは `dogfood/Memo/*.lean` の 21 分野・計 658 件（`search(source="memo")`）
- 進め方（ADR 0032・ふりかえり 12・13）: 役割別 subagent とモデル階層（難所は最上位、探索反復・定型 Work・論文読み・メモ移動・改修バッチ・投稿レビューは軽量モデル: Claude `sonnet` / `agy` は `Model="flash"` 明示）、親探索上限 ~15 ターン／~100k・150 行超の Plan 後 `/clear`・Finish 後 >80k 投稿の fresh subagent 分離、並列呼び出し・`Edit` 差分編集・部分読込、`metrics.py` で前回ふりかえり以降の `p_max`・`nonTop`・`serial` を自動監視

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)。3 問ごとに [ふりかえり](retro/README.md)（最新: [13 回目](retro/2026-12-18-2.md)）。

1. 次:
   - 改修の周 27（`aquifer-fixer` 1 バッチ・`Model="flash"` で下の `[1|2]` 2 件を修正し候補 2 → 0 件にする。完了後 `/clear`）
   - その後、次の 3 問サイクルへ（`erdos:unproven:98` から番号順で 2 問＋3 問に 1 問は「仮説: 図書館」`memo:targets:98`）

### 改修候補（`[回数|費用]`、費用の大きい順）

周 19〜26 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- `[1|2]` `work_proof` の未検出: `dogfood/Erdos156Ruzsa.lean` が `work_proof` に付かず `search(source="memo:targets:97")` / `erdos:156` に再出現（Erdős 158 `variants.isSidon`）
- `[1|2]` `check` タイムアウト後の `aquifer-serve` バックグラウンド再起動中に再呼び出しすると即座に「再起動中」を返さず再び 60s ブロックする（Erdős 97 `variants.three_unit_distance`）

### 投稿の進行

- 審査待ち（機械検証通過、`awaiting-review`）: Erdős 97 `variants.three_unit_distance`（`j8mpi64jtoyo`、[nyapicom/erdos97-three-unit-distance](https://github.com/nyapicom/erdos97-three-unit-distance) `3816156`）、Erdős 91 `variants.nine`（`tn1id744bssq`、[nyapicom/erdos91-nine](https://github.com/nyapicom/erdos91-nine) `ffb5848`）、Erdős 91 `variants.eight`（`3gg2aft32yyr`、[nyapicom/erdos91-eight](https://github.com/nyapicom/erdos91-eight) `0f2d8eb`）
- 登録発行待ち（審査通過・`POST /register` 送信済み、`registered_url` 発行後に上流 PR を自動作成）: Erdős 90 `sawin_lattice_reduction`（`exlpeeg5eoj0`、`0b35548`）、Erdős 82 `variants.F_upper_bound`（`lx1fnzvgw3zt`、`f7fbaf8`）
- 完了（登録・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（#10665）。70 `erdos_rado` は登録済み（上流は別証明 #8518）

## 保留中（測定）

ドッグフーディングの間は止めている。再開時は課題・比較条件・判定基準を先に固定する（Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
