# 2026-12-02 Erdős 44 `variants.empty_start`（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。MCP の `verify(Erdos44EmptyStartDogfood.erdos_44_variants_empty_start)` → passed、trust L1（propext, Classical.choice, Quot.sound）。主張は formal-conjectures の `Erdos44.erdos_44.variants.empty_start` を写したもの（`verify` の型で同じ形を確認）。作業ファイル `dogfood/Erdos44EmptyStart.lean`（本体 4 行）、メモ `dogfood/Memo/Sidon.lean` に 1 件（`exists_isSidon_card_eq_maxSidonSubsetCard`。メモの中の同じ展開もこれで置き換えた）。メモの収録は 136 → 137 件。
所要: 約 10 ターン。`search` 3 回（`source="erdos:44"`・言葉 1 回、ほかに確認用の `source="memo"`・`"memo:Sidon"`）、`check` 1 回（1 回で通過）、`verify` 2 回。
投稿: しない。lefttosolve2/open-math-agents の `proofs/Erdos44.erdos_44.variants.empty_start.lean` に公開の証明がある（`gh search code "empty_start"`）。
選び方: 規則（[dogfood/README.md](../README.md) のルール 2。番号順で最初の主張）。Erdős 44 の `erdos_44` は open、ほかの `sorry`（`sidon_set_lower_bound`・`greedy_sidon_construction`）は textbook で対象外。

## 1 Plan
- `search(query="large Sidon subset of {1..M} of size (1 - ε) sqrt M for all large M")` → 1 位がメモ `eventually_le_maxSidonSubsetCard_Icc`（Erdős 30 `singer` のときに作った h(N) ≥ (1 − ε)√N）。残りは h(M) を実現する集合を取り出すことだけ
- 取り出しはメモの中（`maxSidonSubsetCard_Icc_le`）と上流の `maxSidonSubsetCard_icc_bound` で同じ 4 行を展開していた。一般の形（任意の `Finset α`）で補題にした

## 2 Work
- 作業ファイルに補題と本体を書いて `check` 1 回で通過 → `verify` L1 → 補題をメモに移して同期 → 再び `verify` L1

## 問題をまたいだメモの使用
あり。Erdős 30 `singer` の `eventually_le_maxSidonSubsetCard_Icc`（言葉の検索の 1 位）。主張がメモの補題の系だった。

## friction
1. `check` の `messages` に、写した主張の `∀ᵉ`・`∃ᵉ` への「Try this … The basic `∃` syntax is preferred over `∃ᵉ`」が 2 件残った（`style_warnings` の対象外）。上流の主張をそのまま写すので毎回出る。その場で直した（`STYLE_WARNING` に `syntax is preferred over` を足し、単体テストに 1 件足した）
