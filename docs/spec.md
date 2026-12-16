# Aquifer 仕様（§3〜§12）

AGENTS.md から分けた仕様の詳細（ADR 0020）。その領域を触るときに読む。§0〜§2 と §13 は AGENTS.md にある。節番号はリポジトリ内の「§N」「AGENTS.md §N」という参照と共通。
仕様を変えるときは ADR を書き、同じコミットでこのファイルを書き換える（ADR 0019）。

## 3. データモデル

| 単位 | ID | フィールド |
|---|---|---|
| Definition | `v1:def:<hash>` | lean_decl, deps[ID or mathlib name], nl_summary, aliases[], provenance |
| Statement | `v1:stmt:<hash>` | type_expr, deps, sources[], fidelity_state, status ∈ {unproven, proved, disproved}, warnings[] |
| Proof | `v1:proof:<hash>` | stmt_id, axioms[], trust_level, lean_version, mathlib_commit, provenance, check_log |
| EquivLink | `v1:eq:<hash>` | a_id, b_id, kind ∈ {iff, defeq, implies(a→b), port}, proof_id |
| Source | URL + locator | 論文・教科書の該当箇所。主張の意味の外部基準 |
| Attempt | `att:<uuid>`（内容アドレスにしない） | stmt_id, strategy, stuck_goals[], rejected_counterexamples[], model, timestamp |

- Attempt はカーネルで検証できないため、信頼レベルの対象外。検索では証明とは別枠で返す。
- `implies` は有向辺として保持する（一般化・特殊化の関係）。
- `port` は Mathlib の版をまたぐ同一物の移植リンク（§8 参照）。

## 4. ID とハッシュ（v1）

- `id = "v1:" + kind + ":" + base32(SHA-256(canonical_bytes))`
- canonical_bytes = 正規化器の版 ‖ mathlib_commit ‖ 正規化済み Expr の正準シリアライズ（方式 A。ADR 0001 の選択は ADR 0007 で決定）
  - Lean core と Mathlib の定数は名前で参照する（mathlib_commit で意味が固定される）
  - コーパス固有の定数・レジストリで登録された定数は、内容のダイジェスト（ID）で参照する（マークル構造。ADR 0006）
  - 本体が `sorry` の定義（答えが未知の問題の答え）は、主張の自由変数として、主張の中の登場順と型で参照する（ADR 0006）
  - Mathlib の版をまたぐ同一性はハッシュでは判定できない（インスタンスの経路などエラボレーションの結果が変わるため。ADR 0007）。§8 の移植で扱う
- 段階 1 では公開 ID を発行しない。解析用のキー（`a0` / `a1` / `h0` / `h1`。英字は定数の参照方式、数字は正規化の段階。ADR 0005・0006）だけを計算する
- 正準直列化の形式は ADR 0004: 構造的に等しい部分式を 1 回だけ書く表形式（ノードは後順で番号付け）、整数は LEB128、ヘッダは `"AQF"` ‖ 形式の版 ‖ キーの種類。
  キーの表記は `<キーの種類>:<対象の種類>:<base32>`（base32 は RFC 4648 の小文字・パディングなし、52 文字）。実装は `lean/Aquifer/Core/`、golden test は `lean/AquiferTest/Golden.lean`
- 正規化器（normalizer）の v1 仕様は、リリース後に凍結する。変更が必要になったら v2 を新設し、全データを再ハッシュして v1↔v2 の対応表を自動生成する。
- ハッシュはクライアント側で計算するのが基本（§7 `resolve`）。正規化とハッシュの実装は Lean の Lake パッケージとして配布し、サーバーも同じ実装を使う。

## 5. 正規化レベル

| L | 揃えるもの | 根拠 | 用途 |
|---|---|---|---|
| 0 | 名前、束縛変数名（de Bruijn）、位置情報・mdata、universe 名（出現順に振り直す）、universe レベルの形（`Level.normalize`）、binder info、`let` の nonDep | 自明（カーネルが見ない、またはカーネルのレベル同値） | ID |
| 1 | β/η/ζ、mvar の具体化、reducible と abbrev の展開（`>`→`<`、`≥`→`≤` など）、インスタンスの正準化、射影の表現（`Expr.proj` と射影関数） | カーネルの defeq（結果をカーネルで検査） | 同値類（派生）・DiscrTree 索引 |
| 2 | カリー化、独立な仮定の並べ替え（依存順は保つ）、量化子の順序、二重否定、キャストの位置（push_cast）、固定の補題集合による `simp only` | 変換ごとに生成した `Iff` の証明 | 同値類（派生） |
| 3 | 一般化・特殊化、仮定の強弱 | 含意の証明 | `implies` 辺、特殊化による検索 |
| 4 | 定義をまたぐ同値（例: `Nat.Prime p` ↔ `Irreducible p`） | AI や人間が与えた同値性の証明 | EquivLink で union-find |

- ID の計算は L0 だけで行う（ADR 0005）。L1 は ID ではなく派生の索引（同値類の第一段）で、L1 のキーは環境と正規化器の Lean の版に依存するため。
- L1 の展開は reducible 透過度で止め、それより深くは展開しない（項の爆発や誤った同一視を避けるため）。
- インスタンスの正準化（ADR 0002）: インスタンス引数の位置にある項 `i : C α` ごとに、固定した環境で `C α` を合成し直して `i'` を得る。instances 透過度で `i` と defeq なときだけ `i'` に置き換え、それ以外は `i` を残す。インスタンス引数を消したりダミーに置き換えたりはしない。
- L1 のカーネル検査（ADR 0002）: 元の型 `T` と正規化後の型 `T'` について、`T ↔ T'` を `Iff.rfl` で示す宣言をカーネルに通し、通ったときだけ `T'` を採用する。通らなければ正規化器のバグとして記録し、その主張は L0 だけで ID を計算して warnings に記録する。
- L2 の補題集合は小さく明示的に始め、正規化器の版と一緒に管理する。同値類はこの集合を変えるたびに再計算する。
- 注意点:
  - `decide` を経由した `Prop` と `Bool` の主張は、表面の形が大きく変わる
  - auto-bound implicit によって、書き手の意図と違う一般性になっていることがある

## 6. 検証と信頼

- 全登録物は、サンドボックス内で、固定したツールチェーンと mathlib_commit を使ってビルドする。さらに独立したカーネルで再検査する（lean4checker や、Lean を別実装した検査器）。ビルド時にコードを実行するマクロの危険があるため、サンドボックスは必須。
- trust_level:
  - `L1` = 標準公理のみ（`propext`, `Classical.choice`, `Quot.sound`）
  - `L2` = `Lean.ofReduceBool` などを含む（`native_decide`）
  - 上記以外 = 登録を拒否
  - 段階2の暫定運用（ADR 0012）: native公理の出自・計算の検証が未実装のため、該当する証明は `unverified` として扱い、成功判定・goal検索の適用候補から除外する。公理名だけでL2を付与しない。L2の正式な受理は検証手段の実装後。
- 登録時の自動検査:
  - 仮定が矛盾していないか
  - 主張が空虚に真になっていないか（量化の範囲が空など）
  - 疑わしいものは warnings に記録したうえで登録する
- fidelity_state ∈ {unevaluated, ai_match, ai_split, human_verified, mismatch_reported, no_source}
  - 登録時に、生成したモデルとは別系統のモデルで出典との照合を行う（必須）
  - 人間レビューのキューに載せるのは、被参照数が上位のもの、または AI 間で判定が割れたもの（ai_split）だけ。レビューした人を記録する
- 登録基準:
  - 出典のある主張は、すべて受け付ける
  - 証明付きの補題は、`simp` / `omega` / `aesop` / `exact?` が時間制限 T 秒（未定。まず 10 秒で開始）以内に証明できるものを拒否する。ただし他の登録済み証明から参照されているものは例外とする
  - 検索のランキングは、被参照数と証明の長さで決める

## 7. API（AI 向け。MCP と HTTP の両方で同じ操作を提供）

| op | 入力 | 出力（既定は最小） |
|---|---|---|
| `get` | id, fields?（例: `proof_body`） | 実体。既定は型・要約・公理・trust・fidelity のみ |
| `resolve` | stmt_id（クライアントで計算）または {source_text, mathlib_commit, imports, opens} | 登録の有無、同値類の代表、既存の証明の有無 |
| `search` | goal（Expr またはテキスト）、pattern（Loogle 形式）、nl | 候補 [{stmt_id, type, trust, fidelity, imports, apply_hint}] |
| `check` | lean_file, mathlib_commit | {ok, errors[], axioms[]}。数秒での応答を目標とする |
| `verify` | lean_file, declaration | 完成ファイルを自身のimportでコンパイルし、指定定理の公理・trustを監査（段階2、ADR 0012） |
| `attempt` | 登録: {stmt_id, strategy, stuck_goals, rejected_counterexamples, model} / 検索: stmt_id | 登録結果、または過去の試行の一覧 |
| `submit` | definitions/statements/proofs, sources, provenance | 検証結果と付与された ID、warnings |
| `expand` | id, known（mathlib_commit / モジュール集合 / ID 集合） | known に含まれない依存定義を依存順に、各 nl_summary 付きで |

- `resolve` で文字列を受け付けるのは補助的な経路。基本は、クライアントが手元でエラボレーションして ID を計算する（`open`・記法・import の違いで別の項になるのを避けるため）。
- `search` が goal を受け取ったときは、`exact` / `apply` でそのまま使える候補を、必要な import とともに優先して返す。
- 段階2（ADR 0012）: MCPの `check` は既定で未解決ゴールの候補を提示する（`suggest=False` で停止可）。閉じる候補は証明項をカーネル検査し `proof_checked` を付ける。完成ファイルは常駐環境とは別に `verify` へ通す。

## 8. Mathlib の版への追従

- 対応する版は「最新」と「月次の安定コミットを数個」に限る。
- 新しい版が出たら、全登録物を再ビルドする:
  - 通ったもの → 新しい ID を発行し、旧 ID とを `port` リンクで結ぶ（方式 C を採用した場合、依存先の内容が変わっていなければ ID は変わらないので、リンクは不要）
  - 名前が変わったもの → Mathlib の deprecated 別名をたどって追う
  - 失敗したもの → `needs_port` として、AI 向けの作業キューに載せる

## 9. アーキテクチャ

| 役割 | 中央が必要か | 実装 |
|---|---|---|
| データの保管 | 不要 | 内容アドレス方式のオブジェクトストア（git か S3 で開始。将来は IPFS やミラーでも配れる） |
| 検証 | 不要 | 再現可能なビルド（Nix など） |
| 索引・検索・`check` | 必要 | DiscrTree（Lean。Loogle や `exact?` と同じ方式）と、Mathlib をビルド済みの常駐プロセス |
| クライアント | — | Lake パッケージ（正規化・ハッシュ・`#aquifer_search` コマンド）と、その上の MCP サーバー |

構成（ADR 0003・0010）: normalizer / hasher / indexer は Lean 4（Expr に直接触れるため）。MCP の層は Python で薄く作る。MVP はサーバー 1 台（個人のホームラボ）。

コーパスの取り込み（ADR 0003）:

1. 各コーパスのツールチェーンで書き出す。lean4export（版のタグに固定し、`spike/adr0003/lean4export-aquifer.patch` を当てる）を
   `--omit-proofs --all-constants --export-unsafe` で実行し、カーネルの宣言を NDJSON にする。
   aquifer-probe で、カーネル以外の情報（sidecar: reducibility、instance の優先度・登録順・合成順序、class、構造体の宣言順のフィールド、射影関数、matcher）と、全定数のモジュール・種類を書き出す
2. 正規化器の Lean（1 つの版に固定。正規化器の版の一部）で、書き出しを逐次読み込んでカーネルに無検査で追加し、sidecar を復元して `.olean` に保存する（コーパスと mathlib_commit ごとに一度だけ）
3. 正規化とハッシュは、その `.olean` を読み込んで行う
4. 回帰テストとして、元のツールチェーンで直接正規化した結果と、再生した環境での結果を標本で比較する

推奨ディレクトリ構成:

```
lean/Aquifer/Core/      -- normalizer, hasher, axiom checker, vacuity checker（Lake パッケージ aquifer）
lean/Aquifer/Index/     -- DiscrTree 索引の構築と検索
lean/Aquifer/Probe/     -- 各コーパスのツールチェーンでビルドする sidecar の書き出し器（安定した API だけを使う）
lean/Aquifer/Replay/    -- 書き出しからの環境の再構成と .olean への保存（正規化器の Lean）
ingest/                 -- 外部コーパスの取り込みスクリプト
server/                 -- HTTP と MCP の層
store/                  -- 内容アドレスのオブジェクト（git-lfs か外部ストア。リポジトリにはコミットしない）
docs/decisions/         -- ADR
bench/                  -- 指標の計測（重複率、再利用の効果、依存展開の大きさ）
```

## 10. MVP の段階と完了条件

各段階の終わりに、続行するかを判断する。段階を先取りして作らないこと。ただし本人だけが参照できる収録は、段階3を先取りして作ってよい（ADR 0016。公開の登録とその条件は段階3のまま）。

2026-12-03 から、段階 3・4 は凍結し、作業は下の「中核の 3 つ」で進める（ADR 0024）。§3〜§9（データモデル・ID・正規化・信頼）は維持だけにし、壊れたら直す。

**中核の 3 つ**（優先は作業記録で時間を使った順に、ふりかえりで見直す）

- A. 作業台: `check` の誤りから直し方へ（改名・非推奨・引数の違い。`did_you_mean`・`deprecated` は入れた）、モジュールの宣言の一覧（`search(module=)`）、ゴールへの候補
- B. 先行調査: 主張（formal-conjectures の名前、出典、型、言葉）から、外部の Lean の証明（formal-conjectures の `formal_proof`、公開リポジトリ、Mathlib の PR、Palomar）と、要る道具が Mathlib・メモにあるかを返す。最小版は `search(source=…)` の `work_proof`・`public_proofs`・`upstream_formal_proof`（上流 main の `formal_proof`。served の版より新しい。Palomar の登録はここに出る）・`prior_art`（リンクだけ。ADR 0027）。既定は行ごとの有無と件数だけで、リンク・docstring・主張は `detail=True` か `name`（行の名前）を渡したときに返す（ADR 0031）。Mathlib の PR と、上流にリンクのない Palomar の登録は未対応
- C. 図書館: メモの自動収録、作業ファイルで証明した主張の索引（出典で引ける）、一般化と重複の束ね、使われないものの整理、上流への昇格

1. **解析のみ**（サービスは作らない）
   - 各コーパスは、それぞれが固定している mathlib_commit のまま扱う。一つのコミットへ移植はしない（ADR 0001）。各コーパスの環境で Expr を版に依存しない形式で書き出し、正規化とハッシュは書き出した後に一つの実装で行う
   - 取り込み対象: google-deepmind/formal-conjectures、optpku/ReasBook（M2F の生成物）、Reservoir 上の Mathlib 依存パッケージ数個
   - 実装: L0〜L1 の正規化 → 解析用キー（`a0` / `c0`）の計算 → コーパス間の重複率の計測。L2 は小さな補題集合で試す
   - 完了（2026-11-27）。結果は開発計画の「ここまで」、続行の判断は ADR 0007
   - 成果物: 重複率のレポート（完全一致・L2 同値・類似候補）。Zulip に投稿できる形にする
   - 続行の条件: 重複が無視できない量であること（しきい値はこの結果を見てから決める）
2. **読み取り専用の MCP**
   - `get` / `resolve` / `search` / `check` / `expand` と、Attempt の保存を実装する
   - 計測: 同じ証明課題を、検索を使える AI と使えない AI に解かせ、成功率・時間・トークン数を比べる
   - 履歴に現れた再利用の機会と、モデルへの効果は分けて測る（ADR 0013）
   - 続行の条件: 再利用の効果が誤差を超えること
3. **登録の開放**（凍結、ADR 0024）
   - `submit`、サンドボックスでの検証、忠実性の照合、登録基準による拒否を実装する
4. **複数の Mathlib 版への対応**（凍結、ADR 0024）
   - §8 の追従処理を実装し、Mathlib への提案を支援する

撤退案: 段階 1 か 2 で効果が出なければ、正規化パッケージ・索引・`check` を Loogle や Reservoir への機能追加として提案する形に縮小する。

## 11. 指標（bench/）

| 指標 | 測り方 |
|---|---|
| コーパス間の重複率 | 別々のコーパスの間で、主張 ID が一致するものと L2 同値類が一致するものの割合 |
| 再利用の効果 | 検索ありとなしで比べた、証明の成功率・所要時間・トークン数 |
| 忠実性のずれの検出数 | AI の照合で出た「ずれの候補」を、人手でサンプル確認した結果 |
| 依存展開の大きさ | 典型的なゴールに対して `expand` が返す定義の数とトークン数 |
| 作業台の摩擦（ADR 0024） | 1 問あたりの `check` の回数、Aquifer の外（Mathlib のソースの `grep` など）で調べた回数。`docs/retro/metrics.py` が記録から数える |
| 先行調査の当たり（ADR 0024） | 着手前の先行調査で見つかった外部の証明と、後から手で見つかった外部の証明の数 |

## 12. 既存の関連物（重複して作らない・流用を検討する）

- Mathlib https://github.com/leanprover-community/mathlib4
- Reservoir https://reservoir.lean-lang.org/
- Loogle https://loogle.lean-lang.org/ （DiscrTree による検索。実装を参考にする）
- LeanSearch https://leansearch.net/ / LeanExplore https://arxiv.org/abs/2506.11085 （自然言語検索。MCP あり）
- Formal Conjectures https://github.com/google-deepmind/formal-conjectures （2,615 件の主張、うち 1,029 件が未解決。2026-05 時点）
- Equational Theories Project https://teorth.github.io/equational_theories/ （大規模な共同証明。主張の管理ツールを都度自作していた）
- M2F / ReasBook https://arxiv.org/abs/2602.17016 , https://github.com/optpku/ReasBook （旧 optsuite/ReasBook から移転）
- 忠実性の監査: https://arxiv.org/abs/2606.14000 （カーネルを通った形式化のうち、18〜42% が原文とずれていた）
- Unison https://unison-lang.org/docs/the-big-idea （内容アドレス方式の設計の参考）
