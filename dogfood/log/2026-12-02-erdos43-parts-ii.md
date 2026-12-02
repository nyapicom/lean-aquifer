# 2026-12-02 Erdős 43 `parts.ii`（と `parts.i` の見送り）（Claude Opus 5.5、skills/aquifer-prove 下書き）

結果: 証明完了。MCP の `verify(Erdos43PartsIIDogfood.parts_ii)` → passed、trust L1（propext, Classical.choice, Quot.sound）。主張は formal-conjectures の `Erdos43.erdos_43.parts.ii` と同じ（`example : type_of% … := parts_ii`）。作業ファイル `dogfood/Erdos43PartsII.lean`（Erdős 43 に固有なのは本体の約 80 行だけ）、メモ `dogfood/Memo/Sidon.lean` に 11 件（節 `DisjointDifferences` と Bose–Chowla の法の版）、`dogfood/Memo/Counting.lean` に 1 件（離散の中間値）。メモの収録は 124 → 136 件。
所要: 約 25 ターン（論文の調べを含む）。`check` 5 回、`verify` 1 回。見込みは 1 セッションで、そのとおり。
投稿: しない。上流にリンクも PR もないが、plby/lean-proofs の `ErdosProblems/Erdos43.lean`（Barreto の論法、両方の部分、760 行、Apache-2.0）が公開済み。同じ結果の後追いになる。
選び方: 規則（[dogfood/README.md](../README.md) のルール 2。番号順で最初の主張）。

## 0 `parts.i` の見送り（ルール 2: 足りない定理と出典）
- `parts.i` は Erdős 42（最大の Sidon 集合 A の隣に、差が交わらない大きさ M の Sidon 集合 B がある）から従う。A を f(N) より小さく取ると k·f(N) ほど失い、|B| が N^{1/4} 程度要るのでもっと難しい。A と B の役割を入れ替えても同じ問題
- 42 の証明は Shashi456/erdos-formalizations の `Erdos/P42/CompactCayley`（Apache-2.0、57 万字の Lean）。核心は、法 p ∈ (4N, 8N) で許される差の Cayley グラフに大きさ 8R のクリークがあるという「コンパクトな Cayley グラフのクリーク定理」（Fourier・Pontryagin 双対・Haar 測度、論文の Theorem 2.1）。web-fetch のエージェントで README と冒頭 4 万字を読んで確かめた。Mathlib・メモにない → 見送り。`attempt_record` に残した

## 1 Plan
- Barreto の論文は取れなかった（erdosproblems.com は 403、teorth/erdosproblems のデータに構成の記述なし）。自分で構成した: Bose–Chowla の集合 S（法 m = p² − 1 で和が相異なる、|S| = p）を回転して [0, m/2) にちょうど ⌊p/2⌋ 個入るようにし、前半を A（+1）、後半を B（−(m/2 − 1)）にする。元が Sidon なので、互いに素な部分の差は 0 以外で交わらない。N = m/2 で C(k,2)·2 ≈ p²/4 ≈ C(f(N),2)
- 数値の確認（Python）: p ≤ 101 で、法の Sidon 性・回転・差の交わりが空・範囲を確かめた。粗い上界 √N + N^{1/4} + 1 との比は 0.76（p = 101）までゆっくり 1 に近づく。極限だけを使うので足りる
- 道具: `search(query="Bose-Chowla Sidon set modulo p^2-1 of size p")` → メモ `exists_sidon_card_prime`（整数の版。法の構造を捨てていた）、`eventually_le_maxSidonSubsetCard_Icc`、`maxSidonSubsetCard_Icc_isEquivalent_sqrt`（使った）。メモの一覧は `grep '^lemma'` で見た（下の friction 2）

## 2 Work
- 骨組み（補題 10 件を `sorry` で）→ 全部を書いた `check`: 誤り 9 件（`mem_sub` が `Filter.mem_sub` と曖昧、`card_filter_add_card_filter_not` の引数の順、`omega` がメンバーシップを含む選言を扱えない、`IsEquivalent.tendsto_div` が存在しない、`gcongr` の形）→ 2 回で残り 2 件 → 通過（L1 13 件）
- `IsEquivalent` から比の極限を出す補題は `search(name="IsEquivalent tendsto_div")` で 0 件、`search(name="IsEquivalent.tendsto")` で `isEquivalent_iff_tendsto_one` が見つかった（使った）
- 新しいメモ: `exists_modSidon_card_prime`（法の版。整数の版はこれから 4 行で出すように書き換えた）、`isSidon_rotate`、`card_image_rotate`、`exists_rotate_half`、`isSidon_mono`、`isSidon_image_add`、`sub_inter_sub_eq_zero`、`image_add_sub_self`、`image_sub_sub_self`、`exists_sidon_pair_disjoint_differences`、`eventually_maxSidonSubsetCard_Icc_le`、Counting の `exists_eq_of_step_le_one`。同期の後、`search(query="two Sidon sets whose difference sets intersect only in zero, large")` で 1・2 位に出た

## 問題をまたいだメモの使用
あり。Erdős 30 の `maxSidonSubsetCard_Icc_isEquivalent_sqrt`（言葉の検索で見つけた）と Bose–Chowla の構成（同じ検索。ただし法の版が要り、メモの中身を書き換えた）。

## friction
1. メモの `exists_sidon_card_prime` が法の構造（和が法 p² − 1 で相異なる）を結論から落としていて、回転に使えなかった。証明を写して法の版を作り、元の補題をそこから出すように直した。メモの補題を一般に書く（SKILL の「一般の形」）ときの見落とし。記録だけ（1 回目）
2. メモの補題の一覧を `grep '^lemma'` で見た（`isSidon_image_sub` の引数を確かめるため）。改修候補「メモを `grep` で探した」はふりかえり 4 で捨てたが、2 回目。分野ごとの一覧（名前と 1 行の説明）を返す道具の候補に戻す
3. 骨組みの `check` の出力が、`sorry` の宣言ごとに公理の配列を繰り返す（11 件で約 3 千字。`search(source=)` と同じ形）。`sorry` を含む宣言は数と名前だけでよい
4. `search(name="IsEquivalent tendsto_div")` が 0 件で、近い名前の候補を返さなかった（`check` の `did_you_mean` は返す）。小
