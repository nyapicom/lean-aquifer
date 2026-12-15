# Erdős 83 `variants.extremal` — 交わり 2 以上の族の上界が達成されること

結果: verify L1（2026-12-16。公理は `propext`・`Classical.choice`・`Quot.sound`）。先行の証明が Palomar に登録済みなので投稿しない。

規則: 前回の 82 の次から served の版で番号順に、未証明の `research solved` を選ぶ。
83 の `Erdos83.erdos_83`（上界）は served の版で `formal_proof`（plby/lean-proofs）があるので飛ばす。
次の `erdos_83.variants.extremal`（上界を達成する族の構成）が該当（served の版で `formal_proof` なし）。
1 セッションで終わる見込み（前回の 82 は数セッション。ルール 2 の最後の項に反しない）。

## Plan

- `search(source="erdos:83")` 1 回で先行が出そろった: `extremal` は上流 main の `formal_proof` が
  Palomar の登録（PALOMAR-2026-12-05-000071、ChironTheCentaur/formal-conjectures-proofs）を指し、
  `palomar` の行にも同じ登録が出た（`prior_art: before`）。投稿はしない。
  - 周 19 で直した `prior_art.palomar` の効果: 登録の題名（「Extremal Set Systems, … (Erdős #83, …)」）
    と定理名 `Erdos83.erdos_83.variants.extremal` が応答に直接出て、投稿の要否が Plan の 1 回の
    呼び出しで決まった。今回は定理名でも見つかる場合で、別名の登録の検出は試されていない。
  - `ahlswede_khachatrian`（完全交差定理）は次の候補。
- 論文は読まない（構成は docstring に書いてあり、数え上げは自明）。
- 道具: `search(query=…)` 2 回・`search(name=…)` 1 回で「`#(A ∩ s) = i` の `(i+j)` 部分集合の数 =
  `C(#s,i) C(#sᶜ,j)`」を探したが、Mathlib にもメモにもなかった（`card_filter_powersetCard_subset` は
  部分集合を含む数で、別物）。自分で証明する（メモ候補）。
- 骨組み（4 節）: `dogfood/Erdos83Extremal.lean`、`sorry` 8 個。`check` 1 回で通過、上流の主張と `rfl`。
- friction: なし

## Work（節 1、subagent）

- `sorry` 8 個をすべて埋めた。補題の追加なし。最初の `check` で通過（エラー 0）、
  `verify(Erdos83Extremal.erdos_83_extremal)` も通過（標準公理のみ、L1）。
- `search(name="card_filter_add_card_filter_not")` → `Finset.card_filter_add_card_filter_not`（`card_split` の 3 分割に使用）。
- `search(query="#(s \\ t) + #(s ∩ t) = #s")` → `Finset.card_sdiff_add_card_inter` が 4 位、
  `card_union_add_card_inter` も同時に出た（`card_inter_inter_ge`・`card_compl_inter`・中層の全単射に使用）。
- `search(query="card of filter of Fin n by val < m equals m")` → `Fin.card_filter_val_lt`（`{i | ↑i < m}.card = min n m`）が 1 位、
  `card_L` は `rw` + `omega` の 1 行。
- 中層 `card_powersetCard_inter_eq` は `card_nbij'` で `A ↦ (A ∩ s, A \ s)`、逆写像 `(X, Y) ↦ X ∪ Y`。
  補集合は `card_nbij'` で `A ↦ Aᶜ`。
- 最初の `check` の style 警告で `Set.mem_setOf_eq` の非推奨（置換先 `Set.mem_ofPred_eq`）が分かり、置換した。
- メモの再利用なし（Counting・Overlap は使わず、Mathlib の補題で足りた）。
- friction: なし

## Finish（メモ、subagent）

- 移動: `card_inter_inter_ge`・`card_compl_inter`・`card_powersetCard_inter_eq` を `dogfood/Memo/Counting.lean`（`AquiferMemo`、節「Traces of subsets on a fixed set」）へ。作業ファイルは `import AquiferMemo.Counting` にして局所の写しを消し、`AquiferMemo.` 付きで使う。`card_inter_inter_ge` の docstring は内容と合っていなかったので書き直した。
- 道具: `search(source="memo")` 1、`search(query=…)` 2、`search(name=…)` 2（同名・同等の既存なし）、`check(imports=["Mathlib"], only=…)` 1（passed）、`check` 作業ファイル 1（passed、L1 10、sorry なし）。`memo_sync.py` で 523 件。
- friction:
  1. メモ側の `open Filter` で `mem_sdiff` が `Finset.mem_sdiff` と `Filter.mem_sdiff` の曖昧になり、`memo_sync` の `lake build` が 7 エラーで失敗（作業ファイルは `open Finset` だけなので通っていた）。`Finset.mem_sdiff` に書き換えて解決（費用: memo_sync 1 回分の再実行、約 4 分）。`check(imports=…, only=…)` は移動前に使えば `opens_in_effect` で気づけたはずで、順序を誤った。

## 親の Finish

- `verify(Erdos83Extremal.erdos_83_extremal)` をメモの移動の前後に 1 回ずつ: 通過、L1。
- 候補の振り分け: Finish の friction 1 を開発計画の改修候補へ（`[1|1]`）。
- コミットの署名（1Password）が一時的に失敗し、ユーザーが復旧してから続けた（道具の外の中断）。

## 数字
check: ?
verify: ?
search_query: ?
search_name: ?
search_source: ?
grep_outside: 0
papers: 0
memo_added: 3
memo_reused: 0
prior_art: before
clears: 1
friction: 1
friction_cost: 1
fixed_now: 0
