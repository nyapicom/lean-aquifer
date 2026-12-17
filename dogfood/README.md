# 自分で使って直す期間（ドッグフーディング、2026-12〜）

難しい定理を Aquifer を使って証明しながら、必要な改修を入れる。手順は [aquifer-prove スキル](../skills/aquifer-prove/SKILL.md)（下書き。lean4-skills を参考にした）。効果の測定ではない（作った本人が使うため）。数字は後で別の解き手で測り直す。

このファイルがループの**現行のルール**の置き場所。理由と経緯は ADR（[0015](../docs/decisions/0015-dogfooding-hard-theorems.md)・[0016](../docs/decisions/0016-memoization-base-policy.md)・[0018](../docs/decisions/0018-loop-review.md)・[0025](../docs/decisions/0025-loop-segments-cost-metrics.md)・[0026](../docs/decisions/0026-subagents-for-work-sections.md)）とふりかえりの記録（`docs/retro/`、それ以前は `reviews/`）にあり、作業には読まなくてよい。ルールを変えたらここを書き換える（ADR 0019）。

## ループのルール

1. **進め方**: 改修 → 使用（1 問）→ 改修。問題をまたがないと見えないこと（メモの使い回しなど）を確かめるとき以外は、続けて 2 問を解かない。
2. **題材**: formal-conjectures の解決済み（`category research solved`）で本体が `sorry` の主張。番号順で、下の「飛ばす」に当たらない最初の主張を取る（[ふりかえり 3](../docs/retro/2026-12-02-3.md) の Try 1。それまでの Sidon 集合の固定は 6 問で区切った）。
   - 飛ばす: served の版で `formal_proof` 属性がある主張、同じファイルの強い主張が served の版で証明済みの主張、同じファイルの別の主張に付いた外部の証明がこの主張も証明している主張（例: Erdős 35 `plunnecke`）。飛ばしたら記録に理由を書く
   - 飛ばす（Plan で分かったとき）: 証明が Mathlib にない大きな定理（短い区間の素数の Hoheisel–Ingham、等差数列の素数の一様な評価など）や計算機の大規模な探索に頼る主張。見込みを立てる前に論文を読み、使う道具を Mathlib・メモで確かめる。飛ばす理由には、足りない定理を名前で挙げ、それを使うと確かめた出典（論文の箇所・外部の証明）を書く。挙げられなければ飛ばさずに始める（推測で見送った Erdős 36 `haugland_*` の誤り。[ふりかえり 4](../docs/retro/2026-12-02-4.md) の Try 1）。飛ばしたら `attempt_record` に理由を残す
   - 飛ばさない: 上流の最新版の状態や開いた PR（投稿を検討するときだけ確かめる）
   - 1 セッションで終わる見込みの主張だけを続けない。数セッションかかる主張があれば含める
   - 3 問に 1 問は「仮説: 図書館」で選ぶ（ADR 0031。番号順の題材では分野が毎回変わり、`memo_reused` が 6 問続けて 0）: 飛ばす規則に当たらない主張のうち、Plan の `search(query=…)` で要の道具にメモ（`AquiferMemo.*`）が当たる番号順で最初のもの。選んだ主張と、その前に見て外した主張を記録に書く
3. **選び方を書く**: 記録の冒頭に「仮説」（何を試すために選んだか）か「規則」（選ぶ前に決めた規則）かを書く。
4. **改修の数**: 1 問ごとに、記録の friction をすべて開発計画の改修候補に振り分ける。候補は `[回数|費用]` で書き、費用（その不便のせいで余分に使った道具の呼び出しの数: `grep`・やり直しの `check`・手で探した回数）の合計で並べる（ADR 0025）
   - 回数 2 以上か費用の合計 10 以上の候補は、次の問題の前にすべて直す（直せなければ理由を書いて先送り）
   - 候補が 5 件を超えたら、改修だけの周を入れて 5 件以下にする
   - 30 分程度で直せる不便は、回数によらず直す。ただし Work の区間では直さず（回避して候補に入れる）、その問題の Finish の後の区間で直す（[ふりかえり 6](../docs/retro/2026-12-03-2.md)。59 の親が Work 中にサーバーのソースを読んで最大 18.7 万）
   - 中核（ADR 0024 の A 作業台・B 先行調査・C 図書館）の外の機能（正規化・goal 検索・`resolve`・`expand`）は、壊れているときだけ直す
   - 改修の周では、候補（同じ道具・同じ場面のまとまり）を 1 つずつ新しい `general-purpose` の subagent に任せる（ADR 0031。周 20 で親がソースを読んで最大 18.4 万）。渡すもの: 候補の行・元の場面・下の完了の条件。subagent は再現・修正・テスト・周の記録の 1 行・コミットまでする。親は `server/`・`lean/` のソースを読まず、報告を読み、最後に全体のテストを 1 回回して開発計画を書き換える
   - **完了の条件**: 記録の元の場面（失敗した問い合わせ・ファイル）を MCP 経由で同じセッションの中で再現して直ったことを確かめ、回帰（単体テストか `search_regressions.jsonl`）に入れる。確かめられなければ候補に残す。直したものは周の記録に書き、開発計画からは消す
5. **ふりかえり**: 3 問ごと、またはおかしいと気づいた時点で、[docs/retro/README.md](../docs/retro/README.md) に従ってふりかえる（プロダクト・ループ・作業環境・ふりかえり自体）。1 回だけ出て再発しなかった改修候補は捨てる（費用 10 以上は残す）。
5a. **区間・subagent・区切り**（ADR 0025・0026・0030。1 問で 1 ターンあたり 25 万・最大 40 万になった）:
   - 親のセッションは Plan（先行調査・骨組み）、組み立て、Finish（`verify`・メモの同期・記録の `## 数字`・候補の振り分け・開発計画）を持つ
   - Finish のメモの移動（補題を選んで `Memo/*.lean` へ移し、docstring を書き、`check(imports=…, only=…)` で確かめる）も新しい `general-purpose` の subagent に任せる。親はメモのファイルを読まない（ADR 0030。82 の Finish で親が 2 ファイルを丸ごと読んで最大 19.5 万）
   - Plan で論文を読む段も新しい `general-purpose` の subagent に任せる（ADR 0029。スキャン 1 ページ約 5 千で、70 の Plan は親が 19 ページ読んで 20.7 万）。subagent は描画したページを読み、scratchpad に論文の要約（使う主張、証明の段とページ番号、見つけた道具）を書いて、短い要約とパスを返す。親は画像を読まない
   - Work の節（`sorry` の補題のまとまり 1 つ）は、新しい `general-purpose` の subagent に 1 つずつ順に任せる（`fork` は親の文脈を引き継ぐので使わない）。渡すもの・返させるものは ADR 0026 の決定 2。subagent は記録に自分の節（使った道具・friction と費用）を書き足し、in progress でコミットまでする。親は短い報告を読んで `check` を 1 回し、記録は書かない（ふりかえり 6）。詰まって返ったら親が方針を見直す（同じ指示で 2 回は任せない）
   - `/clear` の区切りは Plan の後と Finish の後（改修の周や申請は 1 つで 1 区切り）。subagent を使わずに親が Work をした区間は、節が終わるか `check` が 10 回を超えたところでも区切る
   - 区切りでは、作業ファイルの冒頭のコメントに「次:」の行（次に埋める `sorry` と方針、1〜3 行）を書き、in progress でコミットし、ユーザーに `/clear` してよいと伝える。再開は開発計画の現在地 → 「次:」の行 → `check`
   - `server/aquifer_mcp/*.py` の変更は次の呼び出しで読み込み直されるので再接続は頼まない。結果に `server_stale` か `server_tools_changed` が出たときだけ `/mcp` での aquifer の再接続も伝える（ADR 0022）
6. **投稿**: 投稿に値する主張（上流の formal-conjectures にリンクも開いた PR もなく、公開の Lean の証明も見つからない研究の結果。`search(source="erdos:<番号>", detail=True)` の `work_proof`・`public_proofs`・`upstream_formal_proof`・`upstream_pr`（上流の開いた PR が足すリンク）・`palomar`・`prior_art`（`prior_art.proof_files` はリンク先の証明が import する別リポジトリのモジュール。89 は formal-papers の `LandauSieve`）（`prior_art.palomar` は Palomar の登録簿で問題に触れる登録。別の定理名で登録されることがあるので題名を読む）で探す（ADR 0027）。Erdős 43 `parts.ii` は plby/lean-proofs に証明があった）を証明したら、その場で Palomar への申請まで進める（2026-12-02 ユーザーの指示）。手順は [投稿の記録](log/2026-12-02-publish-erdos30-bounds.md)（PalomarTemplate の形の公開リポジトリ、formalization.yaml を v0.4 のスキーマで確かめる（`uvx check-jsonschema --schemafile https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json formalization.yaml`。テンプレートの検査は値を確かめない。`classification.arxiv` はスキーマでは任意だが Palomar の事前検査は必須）、事前検査が `status: pass`、エージェントの手順で申請）。README の証明の概略は `verify` 後の Lean の証明から書き、申請の前に新しい subagent に README・formalization.yaml の説明・docstring と Lean の証明を突き合わせさせる（ADR 0029。65・70 の審査が概略と Lean の食い違いで blocking）。著者の欄は nyapicom を残し、その寄与（証明に使った道具 Aquifer とこの作業の進め方の設計・指示、申請の判断）を寄与の説明に書く。証明の計画・Lean・確認はエージェントの寄与のまま書く（2026-12-11 ユーザーの決定。65・70 の審査が人間の寄与の説明がないことで blocking）。`automation.methods` には、記録の区間と commit の trailer（Claude は `Co-Authored-By`、Codex はなし）から、担当したモデルをすべて挙げる（65 で Codex の区間が漏れた）。Palomar の方針（PalomarPolicy の CONTRIBUTING.md）では `project.authors` は空にできず人間だけ（Leiden Declaration の人間の著者性。AI の寄与は `automation.methods` と経緯の説明に書く）なので、著者から外す選択肢はない。申請の内容（リポジトリ・commit・Comparator の設定・関係 maintainer）は事前に確かめなくてよい（2026-12-02 に包括的に了承済み）。申請したら記録とユーザーへの報告に書く。審査の状態はふりかえりのときに見る（常時の監視はしない）。審査を通った（blocking・警告なし）登録可能な申請は、ユーザーの事前確認なしで自動登録（直前に `GET /api/review` を読み直し `review_sha256` と指摘なしを確かめて `POST /register`）し、`registered_url` の発行後に上流への競合確認・照合・ビルドを経て formal-conjectures への PR 作成まで進めてよい（2026-12-17 に包括的に了承済み。登録・PR 作成したら記録と報告に書く。blocking・警告や上流の競合があるときは修正・判断する）
6a. **調べ物は Aquifer で**（ADR 0028）: Mathlib・served のコーパス・メモ（`dogfood/Memo`）を `grep`・`find`・`sed`・`cat` で調べない。`.claude/settings.json` のフック（`dogfood/lookup_guard.py`）が止める。Aquifer で答えが出なければ、コマンドに `# aquifer-miss: <失敗した呼び出し>` を付けて通し、friction（費用付き）に書いて `grep_outside` に数える。改修の周でソースを読むときは `# aquifer-dev: <理由>`。補題の検索でない読み取りは止めない: メモの件数（`grep -c`・`| wc`）、ファイルの行数（`cat`・`head`・`tail` を `wc` へ）、Lean 以外のファイル（`lean-toolchain`・`*.json`・`*.md` など）、`cp`・リダイレクトでの写し。投稿のリポジトリへ上流の主張や定義を写す読み取りは `# aquifer-copy: <写し先>` を付けて通し、friction に数えない。Mathlib・コーパスでの数え上げ（`grep -c 名前`）は名前の在りかを調べるので止める。`memo_reused` は Aquifer の検索・`check` で見つけたメモだけを数える
7. **先行研究**: 設計の新しい領域に入るときに一度だけ調べる（毎周はしない）。

## 道具と場所

- 起動: `python3 dogfood/mcp_config.py` で `dogfood/mcp.local.json` を作り、`claude --mcp-config dogfood/mcp.local.json` で始める。試行の記録は `dogfood/attempts.sqlite` に残る（コミットしない）
- Codex CLI はリポジトリ直下で `python3 dogfood/mcp_config.py --codex` から起動する。Aquifer をそのセッションの MCP として登録し、`server/.venv` の Python を直接使う。追加の引数は Codex に渡る。
- 記録: `log/<日付>-<対象>.md`。冒頭に結果・選び方、段（Plan・Work の節・Finish）ごとに使った道具・問い合わせ・結果、friction（番号付き。各行の末尾に `（費用: grep 12）` のように費用）。末尾に `## 数字` を `キー: 値` の行で置く（`metrics.py` が問題ごとの表にする。値は数、`prior_art` だけは `before`（着手前に先行の Lean の証明を見つけた）・`after`・`none`（見つからない）。数えていないものは `?`。`check`・`verify`・`search_*` の `?` は `metrics.py` が MCP サーバーの呼び出しの記録 `dogfood/calls.ndjson` から、記録が名指す作業ファイルの区間を数えて埋める）:

  ```
  ## 数字
  check: 26
  verify: 2
  search_query: 4
  search_name: 6
  search_source: 2
  grep_outside: 12
  papers: 1
  memo_added: 71
  memo_reused: 11
  prior_art: before
  clears: 0
  friction: 6
  friction_cost: 14
  fixed_now: 2
  ```
- メモ: `Memo/<分野>.lean`（名前空間 `AquiferMemo`）。追加・変更したら `python3 dogfood/memo_sync.py`（served のプロジェクトにライブラリ `AquiferMemo` として載せて増分ビルドし、コーパス `memo` のキーを `ingest/work/serve/memo-*.ndjson` に書く。変更なしは約 0.1 秒、1 ファイル変更はビルドとキー計算を 1 プロセスで行い約 5〜35 秒、新規ファイル追加は約 1 秒。最後に段ごとの秒数を出す）。作業ファイルから `import AquiferMemo.<分野>` でき、`search` でも出る。起動中の MCP サーバーは次の呼び出しで読み込み直す。メモをコミットした後は `python3 dogfood/memo_sync.py --provenance`（来歴だけ、約 0.1 秒。コミット前の同期では来歴が「not committed yet」になる）。`mcp_config.py` は同期済みのメモがあれば設定に加えるので、初回の同期の後に作り直す
- 論文のスキャン: users.renyi.hu（Erdős の論文。番号は `Erdos.html` の索引で引く）や matwbn.icm.edu.pl の古い論文は文字のない画像の PDF。`swift dogfood/render_pdf.swift <pdf> <出力先> <最初> <最後>` でページを PNG にして読む
- CLI から MCP を使うときは `server/.venv/bin/python dogfood/mcp_session.py` を作業中開いておく。標準入力に 1 行ずつ `["search", {"name": "IsComb", "limit": 5}]` のような `[tool, arguments]` を渡すと、標準出力に対応する MCP 応答が 1 行ずつ返る。複数行を一括で渡すこともできる。接続ごとに初回の Lean import・索引構築が走るので、候補の検索から `check`・`verify` まで同じ接続を使う。EOF で終了する。既定の設定は `dogfood/mcp.local.json`。
- 検索の回帰テスト: 記録に出た問い合わせで答えが分かったものを `search_regressions.jsonl` に足し、検索を変えたら `server/.venv/bin/python dogfood/search_regress.py`（約 2 分）
- Mathlib の改名の表: `ingest/work/serve/mathlib-renames.ndjson`（`check` の `did_you_mean` と `search(name=)` が、消えた古い名前から今の名前を `renamed_from` 付きで出す。`prior-art.ndjson` の隣から読む）。作り直すには古い版の Mathlib のソースを `ingest/work/mathlib-history/` に置き（`curl -sSL https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v4.20.0 | tar xz --include='*/Mathlib/*.lean'`。今は v4.12・16・20・27・30）、`python3 ingest/mathlib_renames.py ingest/work/serve/mathlib-renames.ndjson <ソース>=<版> …`（古い順、served の版を最後に。約 10 秒）
