# 2026-12-02 投稿: Erdős 30 `balogh_furedi_roy`・`obryant` を Palomar と formal-conjectures へ（Claude Opus 5.5）

ユーザーの指示（「ぜひ投稿しよう」）で、上流にリンクがない 2 主張を投稿する。

## 調べたこと
- 上流の状態（2026-12-02）: `lindstrom` は Palomar のリンク済み。`erdos_turan`・`singer`・`isEquivalent_sqrt` は他の人の PR #8277、41 `pairwise` は PR #8280（√log 付きの強い形）。`balogh_furedi_roy`・`obryant` はリンクも PR もない
- formal-conjectures の規則: `research solved` の `formal_proof` のリンクは Palomar の登録（palomar-registry.org）でなければならない。PR には Google CLA の署名が要る
- Palomar: 公開の GitHub リポジトリ、PalomarTemplate の形（Challenge は Lean core・Mathlib だけを import、Solution、comparator.json、formalization.yaml、Apache-2.0、全ファイルが module system）。エージェントは API で申請できるが、申請の前に内容をユーザーに確かめ、登録（取り消し不可）はレビューを見せてから指示を受けて行う

## 作ったもの
- 公開リポジトリ https://github.com/nyapicom/erdos30-sidon-bounds（Lean・Mathlib v4.36.0。Mathlib の commit は Palomar の既存の登録と同じ fc4f59e5）
- `Erdos30Sidon/Bounds.lean`: メモ `Memo/Sidon.lean` の先頭から BFR の節の終わりまで（約 1000 行）。依存を外した: `IsSidon` は Challenge と同じ自前の定義、Compfiles の `Imo1974P4.card_mul_succ_le_two_mul_sum` は証明し直した（`Finset.induction_on_max`）
- 主張の照合: Challenge の定義を formal-conjectures の Erdős 30 の隣に写して `check` → `IsSidon` は `Iff.rfl`、`h N = Erdos30.h N` は `congr` で証明、2 つの主張の同値も証明（L1）
- served の `.lake/packages` を APFS の clone（`cp -c`）でコピーしたので、Mathlib を取り直さずに数十秒でビルドできた

## friction
1. メモが Compfiles を import していたので、外に出すときに書き直しが要った（1 件だけ）。メモに外部のコーパスの補題を使うときは、外に出す可能性を考えて依存を記録しておくとよい
2. メモの節には、作業ファイルのパス（dogfood/…）が注釈に入っていた。公開の形に写すときに消した
3. テンプレートの CI のドキュメント生成（doc-gen4）が、`import Mathlib` のせいで Mathlib 全体の文書を作ろうとしてメモリ不足で落ちた。Challenge と定義の import を `Mathlib.Analysis.SpecialFunctions.Pow.Real` に絞り（信頼する範囲も小さくなる）、ドキュメントのジョブは外した（Palomar の要件ではない）。テンプレートの Dependabot が開いた PR 3 件は閉じた

## 検査
- 事前検査（PalomarSubmission の再利用ワークフロー、`palomar-standard-v1`、pipeline 351a8fde）: 最初の commit で `status: pass`、警告・エラーなし。nanoda と Lean 標準のカーネルが受け入れた
- CI: ビルドと Comparator は最初から通った

## 申請（2026-12-02 09:26 UTC）
- ユーザーの確認（リポジトリ・commit 6b66ea7・`comparator.json`・関係 maintainer）の後、エージェントの手順（タグと秘密の gist）で申請。submission `g0kawo8fh80o`。タグと gist は検証の後に消した
- Python の urllib の User-Agent が Cloudflare に弾かれた（1010）。HTTP を `curl` に替えた。弾かれた時点では何も消費していない
- **失敗**: `/api/verify` の応答の `status_url` の `#` 以下がアクセストークンそのものだった。`access_token` の欄は伏せたが `status_url` を伏せずに表示した。漏れた範囲はこの会話の記録。以後の表示は token・secret・status_url を伏せるスクリプトにした。教訓: 資格情報を返す API の応答は、伏せる欄を決めてから表示する（欄の名前で決めず、値が資格情報と一致する欄をすべて伏せる）
- 機械的な検証は 09:31 に通過。Challenge の表示の処理が 09:36 から pending のまま（Palomar 側の Actions は 09:36 に success で終わっている）

## 申請のやり直し（2026-12-03）
- `g0kawo8fh80o` は 2026-12-02 13:45 UTC に `review-failed`（`review_service_issue: "api-credits-exhausted"`、審査は出ていない）。Palomar の文書では settled の後は新しい submission として出す。同じ commit 6b66ea7 で申請し直した
- 1 回目の `/api/verify` が 500（`proof_consumed: false`、「証拠を残して再試行」）を返したが、スクリプトが常にタグと gist を消す作りだったので、その intake は捨てて最初からやり直した。スクリプトを、再試行できる失敗では証拠を残して 90 秒おきに verify をやり直すように直した
- 2 回目で受理: submission `yvu4v6gnqj4n`。古いトークンは `secret/access_token.g0kawo8fh80o` に退避
- 前回の教訓の残り: 前回直したのは状態の表示（`status.sh`）だけで、`submit.py` の verify の表示はまだ `status_url`（トークン）を出す作りだった。今回、出す前に気づいて伏せた（欄の名前に token・secret を含むものと `status_url`、値がトークンを含むもの）

## 2 回目のやり直し（2026-12-03）
- `yvu4v6gnqj4n` は 2026-12-02 17:11 UTC に `dispatch-lost`（Palomar が検証の実行を見失った。次の手順は「リポジトリを変えずに同じ commit を後で出し直す」）。同じ commit 6b66ea7 で申請し直した: submission `hjtrsnfu8d4z`。機械的な検証を通って `awaiting-review`
- 状態の確認は `status.sh submission 3000 <submission id>`（トークンは `secret/access_token.<submission id>`）

- 2026-12-03 11:27 UTC 登録（ユーザーの指示）: 審査（`codex:gpt-6-sol`、blocking なし・警告なし・コメントなし）をユーザーに見せ、「全部登録したい」の指示で、直前に `GET /api/review` の `review_sha256` が見せたものと同じことを確かめて `POST /register`（`{"ok":true}`、`registration_consent: true`）。`registered_url` は登録直後は空

## formal-conjectures への PR（2026-12-03）
- ユーザーが Google CLA に署名した（氏名と GitHub アカウントを登録する形。commit は GitHub の匿名のアドレスのままで `cla/google` が通った）
- 登録の URL（`status.sh submission 200000 <id>` の `registered_url`）: 30 は PALOMAR-2026-12-03-000049、53 は 000051、59 は 000052、61 `erha89` は 000055
- 上流の main（b60645c）の主張が、証明した served の版と同じ文面であることを diff で確かめた（30 には他の人の `lindstrom` のリンクが増えただけ）。同じ主張への開いた PR はない（#8277 は 30 の別の主張）
- 問題ごとに 1 本: `@[category research solved, AMS n,\n  formal_proof using lean4 at\n    "<registered_url>"]` を足すだけ。上流の Mathlib のキャッシュを取って 4 ファイルをビルドした（通過）。本文は Palomar の entry、リポジトリと commit、主張の照合の方法、AI を使ったこと。commit に `Co-Authored-By` は付けない（CLA のボット）
- #9195（30）・#9196（53）・#9197（59）・#9198（61）。`cla/google` は通過

## 古い申請の状態（2026-12-10）
- 全申請の状態を確かめた。`g0kawo8fh80o`（2026-12-02 に `review-failed` で捨てた申請）が `review-ready` に変わっていた。同じリポジトリは `hjtrsnfu8d4z` で登録済み（PALOMAR-2026-12-03-000049）なので、重複になる登録はしない
