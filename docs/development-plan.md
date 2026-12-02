# Aquifer 開発計画

現在地と次の作業だけを置く文書。作業の区切りごとに書き換える（追記して伸ばさない）。判断の理由は ADR、細かい経過は各作業の記録（`dogfood/log/`、`bench/*/README.md`）に書き、ここからはリンクする。2026-12-01 までの経過は[旧版の開発計画](archive/2026-11-29-development-plan.md)に残してある。

最終更新: 2026-12-02（Claude。Erdős 30 `balogh_furedi_roy` と `check` の警告の改修の後）

## 目標と今の進め方

長期の目標は、AI が形式化した数学を、別の AI が出典と証明を確かめながら検索・登録・再利用できる基盤（AGENTS.md §0）。

2026-12-01 から、まず**本人の再利用（Lean のメモ化基盤）**を主用途にする（[ADR 0016](decisions/0016-memoization-base-policy.md)）。難しい定理を Aquifer を使って実際に証明し、詰まった箇所から改修を入れる（[ADR 0015](decisions/0015-dogfooding-hard-theorems.md)）。この期間の結果は効果の測定として扱わない。

## ここまで（要点）

| 段階 | 結果 | 詳しく |
|---|---|---|
| 段階 1（解析） | 主張の完全一致の重複は小さい（コーパス内 0.3%）。同じ問題の別々の形式化は正規化ではほぼ一致せず、出典では束ねられる | [ADR 0007](decisions/0007-stage1-findings-and-direction.md)〜[0009](decisions/0009-l2-minimal.md)、`bench/stage1/` |
| 段階 2（読み取り専用 MCP） | 基盤の補題は見つかれば効く（T4 で約 22% 短縮、評価 3 で採用した実行は 41〜147 秒）。ただし AI が自分から検索を呼ぶかが律速。独立に選んだ課題では効果が見えていない | [ADR 0010](decisions/0010-stage2-read-only-mcp.md)〜[0014](decisions/0014-natural-language-search.md)、`bench/stage2/`、`bench/workstate/`、`bench/history/` |
| ドッグフーディング（8 問） | すべて verify L1。競技の幾何 3 問（USAMO 1988 P4・IMO 2025 P2・Bulgaria 1998 P2）と formal-conjectures の Erdős 5 問（16・30 `erdos_turan`・168・30 `lindstrom`・30 `balogh_furedi_roy`）。問題をまたいだメモの使用は 3 / 8（分野を Sidon 集合に固定した後の 2 問。`balogh_furedi_roy` ではメモ 4 件）。検索で見つけて使ったのは Compfiles の補題 2 件と Mathlib の補題 2 件。`balogh_furedi_roy` は研究論文の結果で、論文の場合分けの穴を数値で見つけて直した形で 1 セッションで証明した。直した不便は検索の言い方の弱さ、`check` の出力の長さ、名前の推測、外部の証明のリンク、import の外との衝突など | `dogfood/log/`、見直し `dogfood/reviews/` |

## 現在地

- 動いているもの: MCP の `search`（goal・出典・言葉。言葉の検索は `AQUIFER_NL_MATHLIB=on` で Mathlib の docstring も対象）、`check`（未解決ゴールへの候補、カーネル検査済みの証明項）、`verify`、`get`・`expand`・`resolve`、試行の記録。
- 証明済み: `dogfood/Usa1988P4.lean`、`dogfood/Imo2025P2.lean`、`dogfood/Bulgaria1998P2.lean`、`dogfood/Erdos16Variant.lean`、`dogfood/Erdos30ErdosTuran.lean`、`dogfood/Erdos168Limit.lean`、`dogfood/Erdos30Lindstrom.lean`、`dogfood/Erdos30BFR.lean`。メモ: `dogfood/Memo/Triangle.lean`（1 件）、`dogfood/Memo/Plane.lean`（3 件）、`dogfood/Memo/Sidon.lean`（Erdős–Turán の不等式、Lindström の上界、窓の数の分散、Lindström の数え上げのゆとり、Balogh–Füredi–Roy の上界など 42 件）、`dogfood/Memo/Counting.lean`（ブロックごとの最大、互いに素な数の個数、Tannery による平均の極限など 4 件）。
- メモの収録: `python3 dogfood/memo_sync.py` で、作業ファイルから `import AquiferMemo.<分野>` でき、`search` にコーパス `memo` として出る。起動中のサーバーは次の呼び出しで読み込み直す（[記録](../dogfood/log/2026-12-01-memo-sync.md)）。
- 起動: `python3 dogfood/mcp_config.py` → `claude --mcp-config dogfood/mcp.local.json`。
- 検索の回帰テスト: `server/.venv/bin/python dogfood/search_regress.py`（記録から集めた 12 件、12/12）。

## 次の作業

進め方とルールは [dogfood/README.md](../dogfood/README.md)（改修 → 使用 → 改修、2 回以上出た候補は次の問題の前に直す）。3 問ごとに [ふりかえり](retro/README.md)（最新: [2026-12-02](retro/2026-12-02.md)）。

1. 次の使用: Sidon 集合の分野の 4 主張目、番号順で Erdős 30 `variants.obryant`（h(N) ≤ √N + 0.99703 N^{1/4}、十分大きい N）。選び方・仮説は前回と同じ。主導項では `balogh_furedi_roy` と同じ論法・同じ定数で成り立つ（[記録](../dogfood/log/2026-12-02-erdos30-bfr.md) のまとめ）ので、メモの `bfr_real` の段を締め直すだけで済むかを見る。MCP を再接続してから始める（`check` の警告の改修）
2. 改修の候補（[回数] は記録に出た回数。済んだものは消し、git の履歴と記録に任せる）:
   - [1] `search` の出力: 2026-12-02 に詰めた JSON・空の値と重複の `module` の省略・説明 200 字で 25〜30% 減。`source` の検索が `limit` を無視していた（44 件）のは直した（問題自身のファイルを先に、`total` を返す）。次の手は、ほぼ同じ結果の束ね（例: `Imo1991P3.coprimeSet1〜6_pairwise` が 6 件並ぶ）。[ふりかえり 1](retro/2026-12-02.md) の Try 1 は次のふりかえりで判定
   - [1] 同じファイルの強い主張からの含意（Erdős 30 の `lindstrom` → `erdos_turan`。L3 の含意の辺が要る）
   - [1] MCP が使えないセッションでも道具を呼べる CLI（IMO 2025 P2）
   - [1] メモのファイル自体を `check` すると、常駐の環境の同期済みのメモと衝突してすべて「宣言済み」になる（[Erdős 30 BFR](../dogfood/log/2026-12-02-erdos30-bfr.md) の friction 1）
   - [—] メモの自動収録・重複の束ね・来歴、使われないメモの整理（ADR 0016・0018 の方針から。記録には未出）
3. **次のふりかえり: 今（Sidon の 3 主張が済んだ）**。次の問題の前に行う。前回の Try 1〜4 を判定する

## 保留中（測定）

ドッグフーディングの間は止めている。再開するときは、課題・比較条件・判定基準を先に固定する（独立レビューの指摘。Q-EVAL-1）。

- 履歴の課題（Mathlib Topology、[ADR 0013](decisions/0013-historical-reuse-opportunities.md)）でのモデル比較。過去版で型を表せて、旧名の同値定理がない課題を、検索前に決めた規則で選ぶ。[bench/history/README.md](../bench/history/README.md)
- 自己再利用の評価（ADR 0016「評価」）。複数セッションで長い形式化を進める場面で測る。
