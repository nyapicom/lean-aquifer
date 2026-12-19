# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。**開いているものだけ**を置き、直したものはその周の記録（`dogfood/log/`）に書いてここから消す（ADR 0025。8KB 以下を保つ。`metrics.py` が知らせる）。判断の理由は ADR。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)。

最終更新: 2026-12-19（Erdős 114 `variants.two` verify L1 完了・`Memo/HausdorffCurve.lean` 5 定理追加・PR #10573 既存証明のため投稿見送り、91 `nine` 再申請受理 `jq232vifzwe5`。次は [16 回目のふりかえり](retro/README.md) → `[1/3 規則]` `erdos:unproven:115`）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。中核は **A 作業台・B 先行調査・C 図書館**（[ADR 0024](decisions/0024-workbench-prior-art-library.md)）。正規化・ID は維持だけ、段階 3・4 は凍結。主用途は本人の再利用（[ADR 0016](decisions/0016-memoization-base-policy.md)）で、難しい定理を実際に証明しながら直す（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致重複は小さい（0.3%）。別々の形式化は正規化ではほぼ一致せず出典で束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤補題は見つかれば効く（T4 で約 22% 短縮）。AI が自発的に検索するかが律速 | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/` |
| ドッグフーディング（53 問） | すべて verify L1（幾何 3 問＋Erdős 46 主張: 16〜98・107・110・111・114・156・158・168・329・862）。問題横断のメモ再利用 31 / 46（`grep_outside` 28 問連続 0） | `dogfood/log/`、[ADR 0024](decisions/0024-workbench-prior-art-library.md) |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・名前・言葉。`AQUIFER_NL_MATHLIB=on` で Mathlib も対象、ADR 0023。外部カタログ `source="catalog[:Topic]"` / `external_catalog` 21,731 件・Apache-2.0 6 ソース、ADR 0033）、`check`（候補・`did_you_mean`・`deprecated`・欠落インスタンス）、`verify`、`get`・`expand`・`resolve`、試行の記録
- 証明済み: `dogfood/*.lean`（53 ファイル）。メモは `dogfood/Memo/*.lean` の 25 分野・計 800 件（`search(source="memo")`）
- 進め方: [dogfood/README.md](../dogfood/README.md) 5a（役割別 subagent とモデル階層・Finish の `memo_sync.py` → 直接 `verify`・`memo:targets` 関連度順化・`metrics.py` 監視）

## 次の作業

進め方は [dogfood/README.md](../dogfood/README.md)。3 問ごとに [ふりかえり](retro/README.md)（最新: [15 回目](retro/2026-12-19-2.md)）。

1. 次:
   - **[16 回目のふりかえり](retro/README.md)**（3 問サイクル完了: 111 `variants.lower` → 862 `lower_bound` → 114 `variants.two`；Palomar 申請 6 件の審査・登録確認、ADR 0033 パイロットの再利用効果・Palomar/`TauCeti` 拡張可否確認、改修候補の棚卸し）
   - ふりかえり後: **`[1/3 規則]`** `search(source="erdos:unproven:115")` から番号順で最初の未証明 `research solved` 主張を選ぶ

### 改修候補（`[回数|費用]`、費用の大きい順）

周 19〜29 の記録は [改修の記録](../dogfood/log/2026-12-02-fix-cycles.md)。

- `[1|5]` `verify` の `phase: audit` が `check` 11 秒のファイル（`Erdos114Two.lean`・`FormalConjectures` import）に対して 141〜150+ 秒かかり 150 秒制限でタイムアウトした（2026-12-19 Erdős 114 `variants.two` Finish）。
- `[1|2]` `search(name=...)` に複数補題名を空白区切りで渡すと AND 検索になり空結果になる（2026-12-19 Erdős 114 `variants.two` Work 節 1）。
- `[1|1]` 大規模メモファイル（`Memo/Sidon.lean` 2920 行・`own_imports`）への `check(..., only=[...])` が 1〜2 分かかり 90 秒で `restarting: true` に当たって再試行する（2026-12-19 Erdős 862 Finish）。
- `[1|1]` Mathlib 改名 `NoAtoms` → `NullSingletonClass` が `search(module=..., name="NoAtoms")` で 0 件になる（2026-12-19 Erdős 114 `variants.two` Work 節 2）。

### 投稿の進行

- 検証・審査待ち: Erdős 91 `variants.nine`（再申請 `jq232vifzwe5`、[nyapicom/erdos91-nine](https://github.com/nyapicom/erdos91-nine) `c8977ea12674f14c2ae00ed2601557576f638577`、旧 `tn1id744bssq` の警告 1 件を修正）、Erdős 97 `variants.three_unit_distance`（再申請 `oqkkshkzeggs`、[nyapicom/erdos97-three-unit-distance](https://github.com/nyapicom/erdos97-three-unit-distance) `7b0c16f`、旧 `j8mpi64jtoyo` の警告 3 件を修正）、Erdős 91 `variants.eight`（再申請 `va7umo28iv31`、[nyapicom/erdos91-eight](https://github.com/nyapicom/erdos91-eight) `9871939`、`awaiting-review`）、Erdős 98 `variants.upper_bound`（`u89g2x67hdnf`、[nyapicom/erdos98-upper-bound](https://github.com/nyapicom/erdos98-upper-bound) `37b5e64`、`awaiting-review` レンダリング待ち）
- 登録発行待ち（審査通過・`POST /register` 送信済み、`registered_url` 発行後に上流 PR を自動作成）: Erdős 90 `sawin_lattice_reduction`（`exlpeeg5eoj0`、`0b35548`）、Erdős 82 `variants.F_upper_bound`（`lx1fnzvgw3zt`、`f7fbaf8`）
- 完了（登録・上流 PR マージ済み）: 30（#9195）・53（#9196）・59（#9197）・61 `erha89`（#9198）・`bnss23`（#9957）・`p5`（#10054）・65 `parts.i`（#10438）・80 `parts.i`（#10665）。70 `erdos_rado` は登録済み（上流は別証明 #8518）

## 保留中（測定）

ドッグフーディングの間は止めている。再開時は課題・比較条件・判定基準を先に固定する（Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
