# Erdős 79 `erdos_79` — 任意に大きい極小な非 Ramsey size linear グラフ

結果: in progress（Plan 済み、2026-12-11）。作業ファイル `dogfood/Erdos79Minimal.lean`。

規則: 前回の 78 の次から served の版で番号順に、未証明の `research solved` を選ぶ。
79 の `Erdos79.erdos_79` が該当（`formal_proof` なし、served の版で主張は 1 つ）。
数セッションかかる見込み（論文の subagent の見積もりで 2500〜5000 行）。ルール 2 の
「数セッションかかる主張があれば含める」に当たる。

## Plan

- `search(source="erdos:79")`: `work_proof`・`external_proof` なし。`prior_art.repos` に
  plby/lean-proofs `src/latest/ErdosProblems/Erdos79.lean`（kind proof、中身は見ていない）。
  `prior_art: before`。投稿には値しない見込み（ルール 6。Finish で確かめ直す）。`attempt_list` は空。
- 定義（`get` 1 回）: `IsRamseySizeLinear G := ∃ c > 0, ∀ n (H : SimpleGraph (Fin n)),
  (∀ v, 0 < H.degree v) → graphRamsey G H ≤ c * #E(H)`。主張は全ての真部分グラフ
  （頂点を減らすものも含む）が RSL なので、K₄ に孤立点を足すだけでは成り立たない。
- 論文（subagent、ADR 0029）: Wigderson arXiv:2409.05931 は非構成的。大きい girth で平均次数の
  大きいホスト `G0` を取り、RSL でない極小の部分グラフ `G` を取る。森は RSL なので `G` は閉路を
  持ち、その長さ ≥ girth で頂点数が大きい。論文で大きな定理は Lemma 3（EFRS の
  「e ≥ 2v − 2 なら非 RSL」、Lovász の局所補題）だけで、ホストの密度を自分で選べるので
  第 1 モーメントの削除法で置き換えられる。飛ばさない。要約は scratchpad の
  `erdos79/paper-summary.md`（コミットしない）。
- 道具: メモ `Ramsey`（`exists_isNClique_or_compl` で `graphRamsey` の集合が空でない）、
  メモ `CycleLengths`（`subgraph_cycleLength_le_ncard` など）。部分集合の重み付きの和の補題は
  Mathlib・メモにない（言葉の検索で `Finset.sum_powerset_insert` だけ）。自分で証明する。
- 方針の選択: Lemma 4（大きい girth と平均次数）は貪欲法ではなく、Lemma 3 と同じ重み付きの和の
  削除法にする（節 1 を使い回す。濃度の評価は要らず、平均以上の結果が 1 つあればよい）。
- 骨組み（6 節。順は 1・5・4・2・3・6）:
  1. 重み付きの和 `wt U p S`（全体 1、`T ⊆ S` の重み `p ^ #T`、`T ∩ S = ∅` の重み
     `(1 - p) ^ #T`、平均以下・以上の結果がある）
  2. `exists_dense_girth`: 長さ `< g` の閉路なしで辺 ≥ 3·頂点数（`G(M, 8/M)`、短い閉路ごとに辺を 1 本消す）
  3. `not_isRamseySizeLinear_of_dense`: 辺 ≥ 3·頂点数なら非 RSL（`H = K_n`、`G(q³, 1/q)`、
     `q = 2 ^ s`、`n = 2 ^ (s+1) (3s+1) + 1`、コピーごとに頂点を 1 つ消す）
  4. `isRamseySizeLinear_of_isAcyclic`: 森は RSL（最小次数 ≥ t − 1 なら葉から貪欲に埋め込む、
     そうでなければ貪欲な独立集合、`c = 2t`）
  5. `graphRamsey` の集合が空でない、RSL は含まれるグラフに遺伝する
  6. `erdos_79`: 極小の部分グラフを取り `Fin n` に移す
