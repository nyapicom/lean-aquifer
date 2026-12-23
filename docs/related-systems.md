# 外部の類似の取り組み

AI に難しい数学を解かせる外部のシステムから、Aquifer の設計に効く知見を拾う置き場所。ふりかえり（[README](retro/README.md) 層 1）で 3 回ごとに新しい公開を調べ、ここを書き換える。各項目は「何をしているか → Aquifer との対応 → 取り入れる候補」の順で、論文に書かれていないことは書かない。

最終更新: 2026-12-23（ふりかえり 21）

## AlphaProof Nexus（Google DeepMind、arXiv 2605.22763、2026-05／*Science* 2026-10）

- 構成: Lean の骨組み（`sorry` 入りの sketch）を Gemini の prover が直し、残った `sorry` を AlphaProof に投げる。証明・反証・失敗が返る。sketch は共有の集団データベースに入り、評価役の Elo で親を選ぶ。formal-conjectures の Erdős 353 主張で 9 件、OEIS の予想 44 件を証明（1 問あたり数百ドル）
- Global Goal Caching（付録 A.1）: sketch の各 `sorry` の「Lean の文脈 + ターゲットの厳密な deep hash」をキーに、証明済み・反証済みの結果（タクティク列）を引いて差し込む。正規化の記述はない。範囲は 1 回の実行（集団）の中だけ。ヒット率・節約の数字はない。AlphaProof の失敗は文章にしてその subgoal に結び付け、後の prompt に出す（再利用の結果としては持たない）
- 失敗分析（§3）: (a) 核心の難しさを、目標を少し言い換えただけの `sorry` の補題に押し込む。prompt で禁じても止まらなかった。(b) 「文献の既知の結果」と称した `sorry` の補題が幻覚だった
- 忠実性: 解けるたびに専門家が主張を確かめた。Erdős #125・#741 では、natural density で証明できてしまったことから density の形式化の誤りが分かった（反証・自明な証明が誤形式化の検出器になる）。OEIS では数列の最初の数項を定義から確かめる test lemma を先に証明させた
- 共有の効果（B.3）: 集団からの sampling は非同期でデータベースを協調に使うときだけ効く
- Aquifer との対応: `check` は `sorry` のゴールを自動で引く（`proof_checked`・`related_by_meaning`）。キーは正規化、範囲は問題・セッションをまたぐ。呼び出しをエージェントに任せない点は同じ（段階 2 の律速の答えと同じ方向）
- 取り入れる候補（改修候補は上限 5 件なので、記録に同じ種類の friction が出たときに費用を付けて開発計画に入れる。Erdős 61 `p5` の 17 個の `sorry` で 1・2 を見る）:
  1. `sorry` のゴールに、他の subagent・セッションの試行の失敗（`attempt` の `stuck_goals`）を結び付けて `check` で出す（ADR 0026 で節ごとに subagent を分けたので Nexus と同じ状況）
  2. `sorry` の補題が目標（または同じファイルの `sorry` の主張）の言い換えであることの検出。正規化・主張 ID・含意で見る
  3. `sorry` のゴールの否定に安い自動化（`decide`・`plausible`・小さな値の評価）を短い時間で当てる。反証は誤った補題・誤形式化の検出になる
  4. 自前の定義には、小さい場合を定義から確かめる補題を先に証明する（手順の候補）

## Aletheia（Google DeepMind、arXiv 2602.10177・2601.22401、2026-02）

- 構成: Gemini Deep Think の上の Generator・Verifier・Reviser。自然言語だけで Lean は使わない。試行をまたいだ記憶の記述はない。検索の道具は「インターネットに繋ぐだけでは足りず」、使い方の訓練で文献の捏造が減った
- Erdős の 700 の未解決問題: 検証役で 212 → 人手で 13 が「意味のある正しさ」。最も重い作業は文献の確認で、「新規」は 9 → 4 に減った（減ったのはすべて文献の切り分けで、数学の誤りではない）
- 最多の失敗は主張の読み違い（規約の違い: 加法的とディリクレの畳み込みなど）で、自明な解になる。成果を「文献にあった・独立の再発見・部分的・自律的」に分けて報告する
- Aquifer との対応: 中核 B（先行調査、ADR 0024・0027）を裏付ける。Lean は主張の忠実性を保証しない
- 取り入れる候補: Palomar への申請の前に、成果を上の 4 分類のどれかに書く（文献の確認の結果を記録に残す）

## LeanMarathon（arXiv 2606.05400、2026-06）

- 構成: 1 つの Lean の blueprint（`sorry` の骨組み + 自然言語の証明のグラフ）を記録の正とし、4 役（骨組みを書く Blueprinter、読むだけで誤形式化を issue にする Target-Reviewer、依存の済んだ 1 節点だけを凍結した範囲で証明する Worker、複数節点の欠陥を直す Refiner）。葉から並列に CI で門を通す。役ごとに入力と編集範囲を狭くして文脈を抑える。Erdős #1051・#1196・#164・#1217 の 7 定理を `sorry` なしで形式化（1 問 $190〜$620、2.5〜8 億トークン）
- 報告された失敗: 誤形式化、偽の主張、Mathlib の全域化の規約による空虚な主張、出版された証明の穴、Worker が仮の値で数論をごまかして CI を通した例。対策は着手前の対抗的な主張のレビューと Worker の安価な反証
- Aquifer との対応: 区間と subagent（ADR 0025・0026・0030）とほぼ同じ形。違いは、主張の忠実性のレビューを独立の役として着手前に置くこと
- 取り入れる候補: Plan の後に、読むだけの subagent に主張と骨組みの補題を反証させる（小さい場合の計算・空虚さ）。今の記録に誤形式化の friction はないので、出たときに入れる

## DreamProver（arXiv 2604.26311、2026-04）

- 構成: wake-sleep。wake で直接の証明 → 骨組みに分けて `sorry` を独立の定理にする。sleep で証明済みの定理に自然言語の説明を付け、K-Means でまとめ、まとまりごとに一般化した補題を作り、木の編集距離で重複を落とし、LRU で 100 件未満に保つ。分野ごとに訓練の 100 問から作る
- 数字: 訓練で作った補題の平均 58% がテストで再利用され、証明した定理の 71% に寄与。補題の一般化（まとめ）を外すと 104 → 53 問
- Aquifer との対応: 中核 C（図書館）。メモの `memo_reused` は 80・81・82 で 0（番号順の題材で分野が毎回変わる）。DreamProver の再利用は同じ分野の中の数字
- 取り入れる候補: メモの移動の subagent（ADR 0030）に「問題の固有の定義を外した一般形にし、既存の補題と近ければまとめる」を明示する（スキルの Memo 節に既にある方針を、移動の担当に渡す）

## LeanGraphSearch（arXiv 2610.22339、2026-10）

- 構成: Mathlib の前方依存グラフを構築し、埋め込みによる seed 検索のスコアを Personalized PageRank で多段（multi-hop）依存辺へ伝播させてから再ランキングする前提検索。MathlibQR で LeanSearch v2 比 Recall 最大 +12%、MathlibMPR の経路被覆率および反復証明ループの成功率（FATE-H・Lean-IMO-Bench 等）を向上
- Aquifer との対応: `search(query=)` は単段の語彙＋型トークン BM25（`nl.py`）。語彙が直接一致しない多段の補助補題を引く課題に対応
- 取り入れる候補: 言葉の検索で「見つかった定理の証明が使う周辺補題を辿る」摩擦が記録に出たら、依存グラフ 1-hop 展開を候補に入れる（直近 2 問は friction 0 のため今は入れない）

## DAPS: Dependency-Aware Premise Selection（arXiv 2610.41536、2026-10）

- 構成: Mathlib4 の型付き多段依存と 53 件の Lean Blueprint（3,805 節点）から、構造近傍エンコーダ＋group-level contrastive 学習で前提選択を訓練。従来の意味検索が持つ頻度偏り（定番補題ばかり出て希少な研究補題が埋もれる）と孤立ランキングを抑え、Mathlib4-Heldout Recall@32 で 89.25（LeanHammer 比 +11.41）、miniF2F・IMO-ProofBench の成功率も向上
- Aquifer との対応: 中核 C（図書館）のメモ（891 件）が増えたときに Mathlib 23 万件の定番補題に希少なメモ補題が埋もれる課題（逆向きの課題として、800 件超のメモへの一律 `MEMO_BOOST` が Mathlib 定番補題を押し出す現象もふりかえり 18 で確認、周 33・34 の IDF 被覆率ゲート＋被覆順 `MEMO_DEPTH` で対処）。現状は `search(source="memo:<Topic>")` と `memo:targets` の明示分離も併用している
- 取り入れる候補: メモが 1,000 件を超えてトピック単位の一覧が重くなったら、メモ内の依存近傍スコアや頻度補正を候補に入れる

## HyperLean（*Beyond Isolated Proofs via Multi-Corpus Proof Hypergraphs*、2026-12）

- 構成: 72 の Lean 4 リポジトリ（Google DeepMind・OpenAI・Anthropic・Teorth 等の formal-papers 含む、1,724 万宣言・1.64 億前提記録）を統一 AND-OR 依存ハイパーグラフに統合し、`sorry`/公理の推移的汚染タグを付与。推論時は部分証明を Lean 4 で実行してアクティブな subgoal に対し数百万宣言の索引から動的検索（subgoal-guided retrieval）を行い、単一試行の成功率を上げつつ対話ターン数を削減
- Aquifer との対応: `check` における `sorry` ゴール自動検索（`related_by_meaning`）・公理/trust L1 監査・中核 B（先行調査の多リポジトリ/formal-papers 連携）と同一方向
- 取り入れる候補: 先行調査の対象リポジトリを広げるときや、`check` の `sorry` ゴール検索で局所定義を跨ぐ多ファイル補題の取りこぼし friction が出たときに参照する

## Theo（*Beyond the Library: An Agentic Framework for Autoformalizing Research Mathematics*、arXiv 2606.31134、2026-06）

- 構成: Mathlib 外の研究数学（STOC 論文 5 本・PutnamBench 32 問）を一般用途 LLM のオーケストレータ＋特化エージェントで自動形式化。新定義の候補ごとに **Auxiliary Lemma technique**（簡単な補助補題の証明しやすさを定義の質の代理指標にして候補を選ぶ）を用い、査読済み STOC 論文の証明ギャップも検出して修正版を証明
- Aquifer との対応: Plan で自前の中間定義を導入する段に対応（AlphaProof Nexus の test lemma・LeanMarathon の Target-Reviewer と同系統）
- 取り入れる候補: Work 途中で自前定義を作り直す friction が記録に 2 回以上出たら、Plan に「定義の使いやすさを試す 1〜2 行の補助補題を先に通す」手順を入れる

## Paper2Lean（Shanghai Jiao Tong University、arXiv 2611.26272、2026-11）

- 構成: 数学論文全体を OCR・抽出から依存グラフ化し、主張形式化・意味検証と修復・証明構築・統合の特化エージェントで Lean 4 プロジェクトへ変換するエンドツーエンド枠組み。各部品のインターフェースを Lean コンパイルゲートで検証・凍結してから後続を並列証明する。最適化論文 20 本（OptPaper-20: 494 ファイル・110,910 行）が `sorry` なしでコンパイル通過
- 知見: コンパイル通過と意味的忠実性は別問題であり、自動検証を通った後でも人手監査で仮定の脱落や結論の微妙なずれが見つかり修復が必要だった
- Aquifer との対応: 骨組みの `sorry` 宣言を固定して節ごとに `lean-worker` を回す構成と一致。また Palomar 審査（91 `eight`・91 `nine`・97u）で連続した「選択定理の結論範囲と証明中の中間結果の混同」と同根の課題
- 取り入れる候補: 論文全体の多ファイル形式化へ広げる際に、インターフェース凍結と意味検証修復の段を参照する

## Knowledge Compression and Reuse in AI and Human Contributions to Mathematics（arXiv 2612.04372、2026-12）

- 構成: Mathlib 上で人間と AI エージェントの貢献を比較し、数学的知識の圧縮を Conceptual・Technical・Deductive の 3 次元で整理したうえで、一般補題へ切り出さずモノリシックに書き下した度合いを **compression debt（圧縮負債）** として定量化
- 知見: 問題の複雑さを揃えても AI の証明は人間より長くモジュール化が弱くなりがちであり、圧縮負債が大きい定理ほど人間も AI も後から再利用しにくい
- Aquifer との対応: 中核 C（図書館: `memo-mover` で問題固有の定義・仮定を外して `AquiferMemo.*` の一般補題へ切り出す仕組み）の直接的な裏付け。Erdős 110→111、98→107、30/41/329L→329K で問題横断再利用が起きているのは圧縮負債を都度払っているため
- 取り入れる候補: メモが 1,000 件に近づいた段階で、トピック内の重複・冗長なメモ補題を整理統合して圧縮負債を下げる定期手入れ（DreamProver の整理と同系統）を候補に入れる

## Aria（arXiv 2510.04520、ICLR 2026）

- 構成: 予想レベルの自動形式化向けに、2 段階 Graph-of-Thought（トップダウンで非形式的主張を概念の依存グラフに分解→`LeanSearch` で Mathlib 定義へ接地→見つからない定義をボトムアップ合成）と、語レベルの接地検証器 `AriaScorer` を組み合わせる。ProofNet 68.5%（コンパイル 91.6%）・FATE-X 44.0%（既存 24.0%）・Homological Conjectures 42.9%（既存 0%）
- Aquifer との対応: Plan で未定義概念を Mathlib・メモから引き、無い定義だけを自前導入する段に対応
- 取り入れる候補: 自前定義を導入する問題で Mathlib 既存定義の見落とし・再定義 friction が 2 回以上出たら、Plan の定義確認手順に「概念分解→`search` 接地」のチェックを入れる

## AutoformBench（Meta AI (FAIR) ほか、arXiv 2611.33165、2026-11）

- 構成: 代数幾何・数論・位相・グラフ理論など 24 の大学院〜研究水準ソースから 341 件の Lean 4 形式化課題を収録（`facebookresearch/autoformbench`）。主張は専門家が形式化・監査済みで、エージェントには非形式証明と主張を与え、Mathlib にない定義・中間補題・周辺インフラを自前で構築してコンパイルを通す力を測る
- 知見: フロンティアモデルの成否は数学分野そのものより、欠落した形式インフラ（定義と橋渡し補題群）を設計・構築できるかに強く依存する
- Aquifer との対応: 中核 C（図書館: `AquiferMemo.*` の漸進的インフラ蓄積）と Plan の骨組み設計を裏付ける。直近サイクルでも `AnalyticNT` シード→`Squarefree` 新設→次問題での即再利用というインフラ蓄積が機能した
- 取り入れる候補: 外部ベンチマーク評価を再開する際（Q-EVAL-1）に、単発主張だけでなくインフラ構築・再利用の測定題材候補として参照する

## Lean Refactor（arXiv 2605.20244、2026-05）

- 構成: 凍結 LLM に検索と Lean コンパイラフィードバックを組み合わせ、生成済み Lean 証明を**多目的（証明長・コンパイル費用・Mathlib 版互換性）**に制御可能リファクタリングするエージェント枠組み
- 知見: LLM が通した証明は正しくても冗長かつ Mathlib 更新に脆く、検索付きの反復リファクタリングで長さとコンパイル費用を削れる
- Aquifer との対応: `memo-mover` の一般化抽出と、1,000 行上限に近づくメモファイル（`Squarefree` 936 行・`AnalyticNT` 892 行）の保守に対応
- 取り入れる候補: メモ総数が 1,000 件を超える段階や Mathlib 版上げ時に、重複・冗長なメモ証明の整理手順（DreamProver・compression debt と同系統）として参照する

## AXLE（Axiom Math、arXiv 2606.26442、ICML 2026 AI4Math Workshop）

- 構成: Lean 4 の高スループット検証・操作を担うクラウド基盤（Axiom Lean Engine）。厳密検証（`sorry`/許可公理/型一致検査）、決定的な証明修復・簡約、宣言・依存・構造メトリクス抽出の 14 種の Lean 4 メタプログラミング道具を複数 Lean/Mathlib 版・リクエスト単位の隔離で提供し、Python SDK・CLI・HTTP API・**MCP サーバー**で公開
- Aquifer との対応: 中核 A（作業台: `check`・`verify`）の直接的な先行例。Aquifer は常駐 `aquifer-serve` による低遅延 `check`＋`only` 証明スキップ・`memo_overlay` と、先行調査（中核 B）・図書館（中核 C）を 1 つの MCP に統合している点が異なる
- 取り入れる候補: 証明の決定的な修復や自動簡約に関する摩擦が記録に 2 回以上出たら、AXLE の修復・抽出ツールの粒度を設計参照にする

## OpenProver（Charles University、arXiv 2607.09217、2026-07）

- 構成: Aletheia に着想を得たオープンソースの Lean 4 証明エージェント（Planner・Worker・Verifier）。Planner が圧縮した作業状態（*Whiteboard*）と中間知見・補題・文献メモの蓄積（*Repository*）を管理し、並列 Worker が複数方針・補助補題を探索し、Lean 4（`lake env lean`）が検証する。自律モードと人手介入できる対話端末モードを持ち、Claude や Lean 特化モデル（Leanstral）など複数モデルに対応（ProofNet で線形ベースラインを大幅改善）
- Aquifer との対応: Plan 親＋並列/節別 `lean-worker`＋`scratch/` 論文メモ＋`AquiferMemo.*` の役割分担と同じ構造。Plan が得た論文メモ（Repository）を Work の Worker へ直接渡して親の再導出を避ける点が運用上の鍵
- 取り入れる候補: ふりかえり 21 で確認した Work 親の論文再導出（Erdős 346 `7cbb1e5b` `t8` 25.8k 出力）の対策として、Plan の `scratch/` メモ経路を骨組み冒頭に書いて `lean-worker` へ直接渡す運用を取り入れる（即適用）

## AutoformBot / Atlas（Meta AI ほか、arXiv 2605.29955、2026-05）

- 構成: 大規模自動形式化用のオープンソースマルチエージェント枠組み（AutoformBot）と、それにより 26 冊のオープンアクセス大学院教科書から構築された Lean 4 形式ライブラリ **Atlas**（45,000 超の宣言・約 50 万行）。依存関係を考慮したタスクスケジューリング、ブランチ/PR 型の協調版管理、形式検証を統合して大規模ライブラリを生成
- Aquifer との対応: 中核 C（図書館）および外部カタログ（ADR 0033、`external_catalog` 21,731 件）の拡張先候補に該当
- 取り入れる候補: 外部カタログ（`ingest/external_catalog_sync.py`）のソースを拡充する際、Apache-2.0/MIT 互換ライセンスを確認のうえ Atlas の収録可否を検討する

## QED_LEAF（arXiv 2612.17783、2026-12）

- 構成: Riemann 予想などの大規模 Lean 4 形式化を対象とする外側の検証ゲート（Release Gate）。候補コードを実行する前に定理仕様を暗号学的ダイジェストで保護し、固定ツールチェーン・許可公理・精査済みコンパイル成果物を強制する。判定方針（`passed` / `failed` / `inconclusive`）自体を Lean 4 で 20 定理として形式検証している
- Aquifer との対応: `verify` および未確定事項 `Q-SEC-1`（段階 3 の外部提出物・信頼境界監査、エラボレータ隔離と独立カーネル検証）の直接の参照先
- 取り入れる候補: 段階 3 で外部提出物の自動検証ゲート（`Q-SEC-1`）を実装するとき、仕様ダイジェスト保護と判定方針の明確化を参照する

## その他（2026-12 の検索で見つけたもの）

- kubakos/lean-proofs: Claude が人の指示で書いた formal-conjectures の Erdős の証明を Palomar の Challenge/Solution の形で置く公開リポジトリ。先行調査（中核 B）の公開リポジトリの索引に入っているか確かめる
- LeanSearch v2（arXiv 2605.13137）: 証明の骨組みを書き、段ごとに補題を引き、集合として整合するまで直す「大域的な前提の検索」。Aquifer の `check` の `library_fixes`（誤りの場所ごとの検索）より上の段
- Formal Conjectures（arXiv 2605.13171 v2、2026-11 更新）: 本プロジェクトの題材元ベンチマーク論文の改訂版
