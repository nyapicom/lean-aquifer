# 0032. パフォーマンスを保ちつつ総トークン消費を抑えるワークフロー再設計

- 状態: Accepted
- 日付: 2026-12-17
- 関連: [ADR 0025](0025-loop-segments-cost-metrics.md)、[ADR 0026](0026-subagents-for-work-sections.md)、[ADR 0029](0029-paper-reading-and-outline-subagents.md)、[ADR 0030](0030-finish-memo-subagent-size-normalized-metrics.md)、[ADR 0031](0031-fix-cycle-subagents-compact-source-search-library-topic.md)（一部置き換え）、[AGENTS.md](../../AGENTS.md)、[dogfood/README.md](../../dogfood/README.md)、[docs/retro/README.md](../retro/README.md)

## 背景

ユーザーから「パフォーマンスを落とさずトークン消費量を極力抑えるようにワークフローを組み替えて」と指摘を受けた。直近 15 セッション（親 499 ターン＋subagent 30 回・648 ターン＝計 1,147 ターン、等価入力トークン `eff = in + 1.25*cc + 0.1*cr + 5*out` 合計 20.38M）を実測分析した結果、以下の構造的な無駄が判明した。

1. **計測の盲点（親の `max` しか見ていなかった）**: `metrics.py` が subagent ログを集計しておらず、親の `max` ≤ 15 万を守るために分割した結果、subagent が全コストの 60.5%（subagent 使用セッション単体では 70〜90%）を占めていた。特に改修の周は、親直接の周 20（1.47M）から候補 1 件ごとの subagent 化（ADR 0031）で周 21（2.77M）・周 22（3.41M）と **2 倍超に増加**していた。
2. **全ターンの 99.8%（1,145 / 1,147 ターン）が最上位 Opus**: 論文要約、メモ移動、README 突き合わせ、定型 Python 改修まで全て最上位モデルで実行されていた。
3. **95.7% が 1 ツール/ターンの完全直列**: `sed`/`cat`/`grep` や `search` を 1 回ずつ往復し、高コンテキスト × 多数ターンで `cache_read` が全コストの 47.5%（96.8M トークン）を占めていた。
4. **毎回・毎 subagent の巨大な固定費（Turn 1: 親 38〜44k、subagent 28〜35k）**:
   - MCP ツール定義＋`INSTRUCTIONS` が 20,128 字（`search` 7,559 字、`check` 5,926 字、37 問中 0〜1 回の `resolve`/`expand` も常時登録）。
   - 常時ロード・ループ文書が肥大・重複（`AGENTS.md` 8.7KB、`dogfood/README.md` 17.1KB、`SKILL.md` 13.8KB）。
   - MCP 不要の論文読み・投稿レビューにも `general-purpose` で全ツールを載せていた。
5. **巨大 `Bash` heredoc 書き出しによる Output 爆発（全コストの 26.5%）**: アシスタント出力文字数の 68.6% が `Bash` コマンド引数で、ファイル全体の書き出しや長い置換スクリプトが 5 倍単価の output を消費し、単一ターン 38k 出力（320 秒超）による 5 分キャッシュ TTL 切れ（117k `cache_create` 再課金）まで引き起こしていた。
6. **スキャン PDF の過剰レンダリング**: `render_pdf.swift` が常に 2 倍 PNG（約 650KB/頁）で全頁画像化しており、テキスト層がある PDF や不要ページまで画像トークンを消費していた。

## 決定

数学的推論・難所の Lean 証明・Lean カーネル検証（`check`/`verify` L1）の品質は一切落とさず、以下の 6 点でワークフローを組み替える。

1. **計測を「親 + subagent 合計」へ刷新（`docs/retro/metrics.py`、`docs/retro/README.md`）**:
   - セッションごとに親と全 subagent を合算し、`eff_M`・`sub%`・非 Opus 比率・1 ツール直列率・キャッシュ再生成スパイク・非画像テキストツール結果内訳を標準出力する。ふりかえり層 3 と作り直しの合図に組み込む。
2. **役割別カスタム subagent（`.claude/agents/`）とモデル階層化**:
   - 難所の証明・Plan 設計・Stuck 再計画は最上位モデル（Opus 等）を維持する一方、Lean 型検査や単体テスト・事実照合で品質が保証される定型段は中位モデル（`sonnet`）＋最小ツールに分離する:
     - `lean-worker`（難所 `inherit`/Opus、定型・計算節は `sonnet` 指定可。最小 5 MCP ツール、Work 手順内蔵で `SKILL.md` 再読不要）
     - `memo-mover`（`sonnet`、最小 3 MCP ツール）
     - `aquifer-fixer`（`sonnet`、最小 4 MCP ツール）
     - `paper-reader`（`sonnet`、MCP なし）
     - `publish-reviewer`（`sonnet`、MCP なし・read-only）
   - Codex 運用でも同じ役割・モデル階層を適用する。
3. **subagent 粒度の適正化（ADR 0031 の決定 1 を置き換え、ADR 0026 を調整）**:
   - 改修の周は「候補 1 件ごとに fresh subagent」をやめ、同じファイル群・層を触る候補 1〜3 件を 1 つの `aquifer-fixer` にまとめる。
   - Work の節は 3〜6 補題（100〜300 行目安）を 1 節とし、小問題（全体 ≤150 行・`sorry` ≤4）は subagent を立てず親で完結可とする。
   - `lean-worker` が最終 `check` 通過後にコミットした節では、親の重複 `check` を省く（最終 `verify` と詰まったときのみ）。
4. **MCP ツール定義・既定ツールの圧縮（機能変更なし）**:
   - `dogfood/mcp_config.py` の既定ツールを `search,get,check,verify,attempt_record,attempt_list` の 6 ツールとし、`resolve`/`expand` は opt-in にする（実装・テストは維持）。
   - `server/aquifer_mcp/main.py` の `INSTRUCTIONS` と `search`/`check`/`verify` の docstring を引数と代表例に絞る（応答 JSON の各診断フィールドは応答自体に説明が出るため事前列挙しない）。これによりアクティブ MCP スキーマを **20,128 字 → 7,281 字（-63.8%）** に削減。
5. **文書のスリム化とオンデマンド分離**:
   - `AGENTS.md` を 8,722 → 5,355 bytes（-38.6%）、`dogfood/README.md` を 17,054 → 8,828 bytes（-48.2%）、`skills/aquifer-prove/SKILL.md` を 13,848 → 5,537 bytes（-60.0%）へ圧縮。
   - 投稿手順を `dogfood/PUBLISH.md`（3,212 bytes）へ分離し、投稿時のみ読む構成にする。
6. **省トークン実行規約と PDF テキスト優先化**:
   - 独立した読み取り・検索の並列呼び出し、`Edit` 差分編集（`Bash` heredoc 書き出し禁止）、`search(source=..., name=...)` による 1 行詳細取得、`check(suggest=False)` / `only=[...]` の徹底を全エージェント共通規約とする。
   - `dogfood/render_pdf.swift` に `--text`（テキスト層抽出）と既定 JPEG 出力（scale 1.5, quality 0.78）を追加し、テキスト層があれば画像トークン 0、スキャンでも必要ページのみ低容量画像で読む。

## 選択肢

- すべて親セッションで直列実行し subagent を全廃する: 長い証明や論文読みで親コンテキストが 20〜40 万に達して推論品質が劣化するため不採用。
- すべての Work 節を `sonnet` に下げる: 難しい研究定理の証明成功率（パフォーマンス）が落ちる恐れがあるため不採用。難所は `inherit`（Opus）を維持し、検証で品質が担保される段と定型節のみ `sonnet` にする。

## 結果（良い点・悪い点・後続作業）

- **良い点**:
  - 固定オーバーヘッドの大幅削減: 常時読込文書 -38.6%、ループ文書 -48.2%、スキル -60.0%、MCP スキーマ -64.4%、MCP 不要 subagent はスキーマ 0。
  - 改修の周・Finish メモ移動・論文読み・投稿レビューのコストを、モデル階層化＋バッチ化＋並列化により大きく削減しつつ、証明の難所は最上位モデル＋Lean カーネル検証を完全維持。
  - `metrics.py` が総実効トークンを監視するため、再び「親の `max` だけ最適化する」歪みを防げる。
- **悪い点**:
  - `sonnet` に移した `aquifer-fixer` や `memo-mover` が複雑な設計判断で詰まった場合は、親（Opus）へ差し戻す判断が必要になる。
- **判定（次のふりかえり）**:
  - `chk100`・`verify` L1 達成率・改修完了率が維持されていること（パフォーマンス不変）。
  - `metrics.py` で (a) 改修の周 1 周あたりの `eff` が 1.5M 以下、(b) 非 Opus ターン比率が 30% 以上、(c) 1 ツール直列率が 75% 以下、(d) 親の `p_max` が 15 万以下に収まること。
