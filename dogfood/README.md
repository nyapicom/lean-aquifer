# 自分で使って直す期間（ドッグフーディング、2026-12〜）

難しい定理を Aquifer を使って証明しながら、必要な改修を入れる。手順は [aquifer-prove スキル](../skills/aquifer-prove/SKILL.md)（下書き。lean4-skills を参考にした）。効果の測定ではない（作った本人が使うため）。数字は後で別の解き手で測り直す。

このファイルがループの**現行のルール**の置き場所。理由と経緯は ADR（[0015](../docs/decisions/0015-dogfooding-hard-theorems.md)・[0016](../docs/decisions/0016-memoization-base-policy.md)・[0018](../docs/decisions/0018-loop-review.md)）とふりかえりの記録（`docs/retro/`、それ以前は `reviews/`）にあり、作業には読まなくてよい。ルールを変えたらここを書き換える（ADR 0019）。

## ループのルール

1. **進め方**: 改修 → 使用（1 問）→ 改修。問題をまたがないと見えないこと（メモの使い回しなど）を確かめるとき以外は、続けて 2 問を解かない。
2. **題材**: formal-conjectures の解決済み（`category research solved`）で本体が `sorry` の主張。番号順で、下の「飛ばす」に当たらない最初の主張を取る（[ふりかえり 3](../docs/retro/2026-12-02-3.md) の Try 1。それまでの Sidon 集合の固定は 6 問で区切った）。
   - 飛ばす: served の版で `formal_proof` 属性がある主張、同じファイルの強い主張が served の版で証明済みの主張、同じファイルの別の主張に付いた外部の証明がこの主張も証明している主張（例: Erdős 35 `plunnecke`）。飛ばしたら記録に理由を書く
   - 飛ばす（Plan で分かったとき）: 証明が Mathlib にない大きな定理（短い区間の素数の Hoheisel–Ingham、等差数列の素数の一様な評価など）や計算機の大規模な探索に頼る主張。見込みを立てる前に論文を読み、使う道具を Mathlib・メモで確かめる。飛ばす理由には、足りない定理を名前で挙げ、それを使うと確かめた出典（論文の箇所・外部の証明）を書く。挙げられなければ飛ばさずに始める（推測で見送った Erdős 36 `haugland_*` の誤り。[ふりかえり 4](../docs/retro/2026-12-02-4.md) の Try 1）。飛ばしたら `attempt_record` に理由を残す
   - 飛ばさない: 上流の最新版の状態や開いた PR（投稿を検討するときだけ確かめる）
   - 1 セッションで終わる見込みの主張だけを続けない。数セッションかかる主張があれば含める
3. **選び方を書く**: 記録の冒頭に「仮説」（何を試すために選んだか）か「規則」（選ぶ前に決めた規則）かを書く。
4. **改修の数**: 1 問ごとに、記録の friction をすべて開発計画の改修候補に振り分け、遭遇回数を数える（既存の候補なら回数とリンクを足す）。
   - 2 回以上出た候補は、次の問題の前にすべて直す（直せなければ理由を書いて先送り）
   - 候補が 5 件を超えたら、改修だけの周を入れて 5 件以下にする
   - 30 分程度で直せる不便は、回数によらずその場で直す
5. **ふりかえり**: 3 問ごと、またはおかしいと気づいた時点で、[docs/retro/README.md](../docs/retro/README.md) に従ってふりかえる（プロダクト・ループ・作業環境・ふりかえり自体）。1 回だけ出て再発しなかった改修候補は捨てる。
5a. **区切り**: 1 問（または申請など 1 つの作業）を終えてコミットと開発計画の更新をしたら、ユーザーに `/clear` してよいと伝える（再起動は要らない。MCP の接続が残るので Lean の読み込みを待たない）。`server/aquifer_mcp/*.py` の変更は次のツールの呼び出しで自動で読み込み直されるので、再接続は頼まない。結果に `server_stale`（`hot.py` 自身の変更）か `server_tools_changed`（ツールの説明や引数の変更）が出たときだけ、`/mcp` での aquifer の再接続も伝える（ADR 0022）（1 セッションで 5 つの作業を続けて 1 ターンあたり 29 万になった。ふりかえり 4 の Try 2）
6. **投稿**: 投稿に値する主張（上流の formal-conjectures にリンクも開いた PR もなく、公開の Lean の証明も見つからない研究の結果。`gh search code "erdos_<番号>"` で探す。Erdős 43 `parts.ii` は plby/lean-proofs に証明があった）を証明したら、その場で Palomar への申請まで進める（2026-12-02 ユーザーの指示）。手順は [投稿の記録](log/2026-12-02-publish-erdos30-bounds.md)（PalomarTemplate の形の公開リポジトリ、事前検査が `status: pass`、エージェントの手順で申請）。申請の内容（リポジトリ・commit・Comparator の設定・関係 maintainer）は事前に確かめなくてよい（2026-12-02 に包括的に了承済み）。申請したら記録とユーザーへの報告に書く。審査の状態はふりかえりのときに見る（常時の監視はしない）。登録（取り消し不可）と formal-conjectures への PR は、審査結果をユーザーに見せて指示を受けてから。登録の直前に審査結果を読み直す（差し替わることがある）
7. **先行研究**: 設計の新しい領域に入るときに一度だけ調べる（毎周はしない）。

## 道具と場所

- 起動: `python3 dogfood/mcp_config.py` で `dogfood/mcp.local.json` を作り、`claude --mcp-config dogfood/mcp.local.json` で始める。試行の記録は `dogfood/attempts.sqlite` に残る（コミットしない）
- 記録: `log/<日付>-<対象>.md`。各段で使った道具・問い合わせ・結果・不便だった点（friction）
- メモ: `Memo/<分野>.lean`（名前空間 `AquiferMemo`）。追加・変更したら `python3 dogfood/memo_sync.py`（served のプロジェクトにライブラリ `AquiferMemo` として載せてビルドし、コーパス `memo` のキーを `ingest/work/serve/memo-*.ndjson` に書く。約 1 分）。作業ファイルから `import AquiferMemo.<分野>` でき、`search` でも出る。起動中の MCP サーバーは次の呼び出しで読み込み直す。メモをコミットした後は `python3 dogfood/memo_sync.py --provenance`（来歴だけ、数秒。コミット前の同期では来歴が「not committed yet」になる）。`mcp_config.py` は同期済みのメモがあれば設定に加えるので、初回の同期の後に作り直す
- 論文のスキャン: users.renyi.hu（Erdős の論文。番号は `Erdos.html` の索引で引く）や matwbn.icm.edu.pl の古い論文は文字のない画像の PDF。`swift dogfood/render_pdf.swift <pdf> <出力先> <最初> <最後>` でページを PNG にして読む
- 検索の回帰テスト: 記録に出た問い合わせで答えが分かったものを `search_regressions.jsonl` に足し、検索を変えたら `server/.venv/bin/python dogfood/search_regress.py`（約 2 分）
