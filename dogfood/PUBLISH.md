# Palomar 申請・登録・上流 PR 手順

投稿に値する主張を証明したときだけ読む文書（`dogfood/README.md` ルール 6 から分離、ADR 0032）。手順の実例は [投稿の記録](log/2026-12-02-publish-erdos30-bounds.md)。

## 1. 投稿対象かの確認

上流の formal-conjectures にリンクも開いた PR もなく、公開の Lean 証明も見つからない研究結果。確認には `search(source="erdos:<N>", name="<主張の末尾>")` を使う（`work_proof`・`public_proofs*`・`upstream_formal_proof`・`upstream_pr`・`palomar`・`prior_art.{repos,proof_files,palomar,papers}` を確認。`prior_art.palomar` は別名登録もあるため題名も読む）。

## 2. リポジトリ作成と検証

- **コンテキスト分離と構築委譲（ふりかえり 13・14）**: 独立セッションの投稿でも、テンプレート複製・Lean/メモ移植・`lake build`・`type_of%` 照合・`formalization.yaml` / `README.md` 作成・ローカル検査の定型工程は **`Model="flash"` の投稿構築 subagent** へ委譲し、親（最上位）は難所修正・レビュー反映確認・CI/事前検査・申請・記録更新のみを担う。Finish 後の同一セッションで親 >80k なら投稿本体ごと fresh subagent へ委譲するか `/clear` 後に進める。

1. PalomarTemplate 形式の公開リポジトリ（`nyapicom/<repo>`）を作成。既存リポジトリの `.lake/packages` は `cp -c` で再利用可。
2. 上流の主張や定義を写す読み取りは `# aquifer-copy: <写し先>` を付けて通し（friction に数えない）、served 環境で `type_of%` により主張の一致を確認する。
3. `formalization.yaml` の要件:
   - スキーマ検証: `uvx check-jsonschema --schemafile https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json formalization.yaml`
   - `classification.arxiv` はスキーマ上任意だが Palomar 事前検査では必須。
   - `project.authors`: Palomar 方針（Leiden Declaration）により人間のみ・空不可。`nyapicom` を残し、寄与の説明に「道具 Aquifer と作業設計・指示、申請の判断」を書く（2026-12-11 ユーザー決定）。証明の計画・Lean・確認はエージェントの寄与として書く。
   - `automation.methods`: 記録の区間と commit trailer（Claude は `Co-Authored-By`、Codex はなし）から担当モデルを漏れなく記載。
   - `review`: `publish-reviewer`（Gemini Flash 等）で申請前レビューを行った事実を README・`automation` に書く場合、`review` 欄を `"none"` にせずエージェント名と監査範囲（Lean・Comparator とは別の記述整合確認であること、および人間の数学的査読はないこと）を明記する。
   - `sources`: 論文を参照せず独自に証明した既知結果では関係ラベルに `formalizes` でなく **`independently-proves`**、論文の議論を実質的に取り込んで改変した場合は `background` でなく **`adapts`**（変更箇所の注記付き）を使う。
4. `Challenge.lean` 導入部と `README.md` の証明概略は `verify` 後の Lean 証明から書く。**選択定理（Comparator 対象）の結論そのもの**と**証明開発中で確立した中間結果・具体例・定数値**を明確に区別し（選択定理が述べていない最小値や具体 witness を選択定理の主張として書かない）、`decide` 等の計算ステップと後続の解析ステップの射程、および**証明が示す部分構造・下界**（例: 特定辺の全域部分グラフや次数 ≥3）と**完全一致**（例: full graph・exact degree）も書き分ける。
5. **申請前レビュー（ADR 0029・0032・ふりかえり 14）**: `.claude/agents/publish-reviewer.md`（`sonnet` / `agy`: `Model="flash"`、MCP なし）に `Challenge.lean`・`README.md`・`formalization.yaml`・docstring と Lean 証明を突き合わせさせ、食い違いや選択定理の主張範囲の言い過ぎを直す。
6. 事前検査が `status: pass` になることを確認し、エージェント手順で申請する（リポジトリ・commit・Comparator 設定・関係 maintainer の事前確認は不要。2026-12-02 包括了承済み）。申請結果を記録と報告に書く。

## 3. 審査確認・自動登録・上流 PR

- 審査状態はふりかえり時に確認する（常時監視しない）。
- **自動登録・自動 PR（2026-12-17 包括了承済み）**:
  - 審査通過（blocking・警告なし）かつ登録可能な申請は、ユーザー事前確認なしで進めてよい。
  - 直前に `GET /api/review` を読み直して `review_sha256` と指摘なしを確認し、`POST /register` を実行。
  - `registered_url` 発行後、上流 formal-conjectures との競合確認・照合・ビルドを経て PR 作成まで進める。
  - blocking または非ブロッキング警告がある場合は修正ののち再申請する（2026-12-19 ユーザー方針）。上流競合がある場合は判断する。登録・再申請・PR 作成したら記録と報告に書く。
