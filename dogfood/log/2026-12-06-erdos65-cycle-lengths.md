# Erdős 65 `parts.i` — 閉路長の逆数和

結果: Plan 完了。Aquifer `check` で補題 4 件の `sorry` と、その補題に依存する
目標定理を確認。Lean のエラーとスタイル警告は 0 件。

規則: 前回の 61 の次から served の版で番号順に、未証明の `research solved`
を選ぶ。62 は該当行なし、63 は外部の Lean 証明へのリンクあり、64 は
`research open`。65 の最初の該当行は `Erdos65.erdos_65.parts.i`。
Aquifer の出典検索ではこの主張への公開 Lean 証明のリンクは出なかった。

## Plan

- `attempt_list` は空。GKS (1984) の §5 Theorem 4 とその系 Theorem 4′ を読み、
  辺密度から最小次数へ帰着する。Theorem 4 の反復は Theorem 3 と Corollary 1
  を使い、各段で頂点数を減らして閉路長の区間ごとの寄与を加える。
  [論文](https://www.renyi.hu/~gyarfas/Cikkek/20_GyarfasKomlosSzemeredi_OnTheDistributionOfCycleLengthsInGraphs.pdf#page=20)
- 言葉の検索では、頂点削除後の辺数を数える
  `SimpleGraph.card_edgeFinset_induce_compl_singleton` と
  `SimpleGraph.card_filter_edgeFinset_toFinset_subset` が帰着に使えそうだった。
  閉路長の逆数和と最長路の検索では GKS の評価そのものは出なかった。
- 同じ MCP 接続で出典検索、試行履歴、言葉の検索、`check` 2 回を実行。
  初回の Lean 起動はサーバー報告で 26,975 ms。最終 `check` は計測用の
  5 秒の読み取り枠内で応答。初回検索の個別の応答時間は未計測。
  起動待ちによる直接 Lean 呼び出し・ソース参照は 0 回。

## Work — 最小次数と閉路長の包含

- 非空の頂点集合の中で `辺数 − k × 頂点数` を最大にする集合を取った。
  次数が `k` 未満の頂点を除くとこの値が増え、空集合の値は 0 なので、
  削除後の集合も非空になる。辺数を引く式には名前の検索で見つけた
  `card_edgeFinset_induce_compl_singleton` と
  `card_edgeFinset_deleteIncidenceSet` を使った。頂点と辺の濃度は
  `Nat.card` に揃え、グラフ同型で移した。失敗した書き換えは
  `attempt_record`（`att:72e9d102-5ca1-4a0f-86f4-6decdbc53fdd`）に記録した。
- `Walk.IsCycle.map` と `Embedding.induce` を名前で引き、閉路を同じ長さの
  閉路に写した。`cycleLengths_finite` には親が見つけた
  `Walk.IsCycle.length_le_natCard` を使った。
- メモを先に探したが既存の証明は見つからなかった。
  `CycleLengths` に 3 件を追加した。最小次数のメモは `k > 0` を省けた。
  作業ファイルの補題の型は保持した。
- この区間の呼び出しは `check` 10、`verify` 4、言葉の検索 1、名前の検索 22、
  出典・メモ一覧 1、試行の記録 1、対象コーパスの直接参照 0。
- 最終版のメモ 3 件を個別の `verify` で L1 と確認した。同期後に作業ファイルと
  メモを `check` し、エラーは 0 件。作業ファイルには元の仮定 `hk` が未使用という
  スタイル警告があり、メモにはローカルインスタンスなどのスタイル警告が残った。

## friction

1. 既定の uv キャッシュがサンドボックスで書き込み不可。承認を得て同じ CLI を
   起動し直した。（費用: 起動 1）
2. 二重に誘導したグラフの辺を数えると、`check` が Compfiles の無関係な
   `Fintype` インスタンスを候補環境から拾った。Mathlib のインスタンスを明示し、
   異なるインスタンスを要する濃度は `Nat.card` に変換した。（費用: check 3）
3. メモのビルドと同時に出した `check` は再ビルド中の olean 欠落で終了した。
   同期完了後に再実行した。（費用: check 1）

## 数字

check: 2
verify: 0
search_query: 3
search_name: 0
search_source: 11
grep_outside: 0
papers: 1
memo_added: 0
memo_reused: 0
prior_art: none
clears: 0
friction: 1
friction_cost: 1
fixed_now: 0
