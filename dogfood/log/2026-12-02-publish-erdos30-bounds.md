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
