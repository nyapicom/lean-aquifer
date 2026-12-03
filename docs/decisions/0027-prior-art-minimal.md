# 0027. 先行調査の最小版: `search(source=…)` に作業ファイル・公開リポジトリ・コード検索のリンクを付ける

- 状態: Accepted（2026-12-03）
- 関連: [ADR 0024](0024-workbench-prior-art-library.md)（B 先行調査）、[未確定事項](../open-questions.md) Q-PRIOR-1、[dogfood/README.md](../../dogfood/README.md) ルール 6
- 担当: Claude

## 背景

- `search(source="erdos:N")` は dogfood で証明した主張も `unproven` で返し、作業ファイルに行き着けなかった（[36 haugland](../../dogfood/log/2026-12-02-erdos36-haugland.md)、[50 singular](../../dogfood/log/2026-12-03-erdos50-singular.md) friction 1。改修候補 `[2|3]`）
- 外部の Lean の証明は、各問題の前に手で `gh search code "erdos_<N>"` を呼び、公開リポジトリ（plby/lean-proofs、ChironTheCentaur/rh-lab-erdos50 など）を見て探していた。Erdős 43 `parts.ii` は着手後に plby/lean-proofs で見つかった
- Q-PRIOR-1 は、索引にするか問い合わせ時に検索するか、ライセンスのないリポジトリの扱い、照合の仕方を決めていなかった

## 選択肢

1. 公開リポジトリの証明を取り込み、型の正規化キーで照合する: ライセンスのないリポジトリを持てない（不変条件 8）。版の違うコーパスの取り込みは重い
2. 問い合わせ時の `gh search code` だけ: 問題番号でファイルを並べるリポジトリ（`Erdos43.lean`）は名前の検索に当たらないことがある
3. リンクだけを持つ: 問題番号で並ぶリポジトリの索引（同期スクリプト）＋ 問い合わせ時のコード検索（キャッシュ付き）＋ 作業ファイルの見出しの索引

## 決定

選択肢 3。すべてリンクだけで、Aquifer は確かめない（応答の `note` で言う）。

1. **作業ファイル**: `dogfood/*.lean` の冒頭のコメントが formal-conjectures の主張の名前（`` `Erdos50.erdos_50_singular` ``）を挙げていれば、その名前の結果に `work_proof`（ファイル・`sorry` がないか・記録）を付ける。`search` 以外の応答にも付く
2. **公開リポジトリの索引**: `ingest/prior_art_sync.py` が、問題番号でパスやリポジトリ名が決まるリポジトリ（plby/lean-proofs、ChironTheCentaur/formal-conjectures-proofs と rh-lab-erdos*、pw/erdosproblemaday-verification）の木を `gh api` で読み、`prior-art.ndjson`（問題・リポジトリ・ライセンス・パス・URL）を書く。`search(source="erdos:N")` の `prior_art.repos` に出す
3. **コード検索**: `search(source=…)` の各主張の名前（formal-conjectures の名前空間を除く）で `gh search code --language lean` を呼び、名前が語として一致するファイルを `public_proofs`（リポジトリ → パス 5 件まで）に出す。formal-conjectures 自身は除く。結果は 7 日キャッシュし、1 回の問い合わせで 6 件まで（GitHub の 10 回/分）。キャッシュの場所を渡したときだけ動く
4. 照合は名前（主張の名前・問題番号）だけ。型の照合は、名前で当たらない例が記録に出てから考える
5. 手順の `gh search code "erdos_<N>"` は `search(source="erdos:N")` に置き換える

## 結果

- 良い点: 着手前の 1 回の呼び出しで、自分の作業ファイル・問題別のリポジトリ・名前の一致する公開ファイルが並ぶ。Erdős 50 では `rh-lab-erdos50` の `Singular.lean` と作業ファイル 2 つが出た
- 悪い点: コード検索のヒットは主張を書き写しただけのことがある（`note` で言う）。GitHub のコード検索は網羅的でない。索引の対象リポジトリは手で足す
- 後続: 記録の `## 数字` の `prior_art`（before・after・none）で、後から手で見つかった証明が出たら、その取り方を足す
