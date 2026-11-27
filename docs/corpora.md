# 取り込み候補コーパスの調査

調査日: 2026-11-27（各リポジトリの既定ブランチの先頭を GitHub API と raw ファイルで確認）。
版は取り込み時に固定し直すこと。ここの値は調査時点のもの。

## 一覧

| コーパス | リポジトリ | Lean | Mathlib（rev 先頭 12 桁 / inputRev） | ライセンス | 役割 |
|---|---|---|---|---|---|
| Formal Conjectures | google-deepmind/formal-conjectures | v4.33.1 | `0df444a360ea` / v4.33.1 | Apache-2.0 | 主対象 |
| ReasBook | optpku/ReasBook（`ReasBook/` 以下が Lake プロジェクト） | v4.26.0 | `2df2f0150c27` / v4.26.0 | Apache-2.0 | 主対象 |
| PutnamBench | trishullab/PutnamBench（`lean4/` 以下） | v4.33.1 | `0df444a360ea` / v4.33.1 | Apache-2.0（Lean 4 部分。Coq は MIT） | 対照 |
| Compfiles | dwrensha/compfiles | v4.36.0 | `fc4f59e577fe` / v4.36.0 | Apache-2.0 | 対照 |
| miniF2F（Lean 4 版） | yangky11/miniF2F-lean4 | v4.24.0 | `f897ebcf72cd` / v4.24.0 | MIT | 対照 |
| ProofNet（Lean 4 版） | rahul3613/ProofNet-lean4 | v4.20.0 | `c211948581bd` / v4.20.0 | MIT | 対照 |

## 所見

- **ReasBook の移転**: `optsuite/ReasBook` は README だけになっていて、本体は `optpku/ReasBook` に移っている。
  リポジトリには Web アプリなども入っており、Lean のプロジェクトは `ReasBook/` サブディレクトリにある（`Books/` と `Papers/`）。
- **ライセンス**: すべて Apache-2.0 か MIT。MIT は Apache-2.0 と互換なので、不変条件 8 の点では全件取り込める。
  ただし MIT のものは、著作権表示と許諾表示を残す必要がある（登録物ごとに元のライセンスを保存する、§2 の 8 で満たせる）。
  PutnamBench の非形式の問題文は MAA の許諾によるもので、形式の主張とは別扱いにする（取り込まない）。
- **Lean の版の幅**: v4.20.0 から v4.36.0 まで。Expr の書き出し器はこの範囲のツールチェーンでビルドできる必要がある（Q-ID-2、ADR 0003 で扱う）。
- **同じ Mathlib コミットの組**: formal-conjectures と PutnamBench は、どちらも `0df444a360ea`（v4.33.1）を使っている。
  この組では `a0` と `c0` の差が出ないはずなので、ADR 0001 の計測の基準線（誤った同一視が 0 になるべき組）に使える。
- **重複が既知の組（対照）の候補**:
  - miniF2F の `imo_*` と Compfiles の IMO の問題 — 同じ問題を別の人が形式化している
  - PutnamBench と Compfiles の Putnam の問題（Compfiles に含まれる範囲は要確認）
  - ProofNet（学部教科書の演習）と ReasBook（教科書の形式化）— 分野の重なりは要確認
- **未調査**: Lean Workbook（Hugging Face 上のデータセットで、配布形式とライセンスの確認が要る）、Reservoir のパッケージの選定（Q-S1-4）。
