# 未確定事項

推測で仕様を埋めず、ここに記録して作業を進める（AGENTS.md §13）。
解決したら、結論と ADR へのリンクを書いて「解決済み」に移す。

## 未解決

### ID・ハッシュ

- **Q-ID-2** コーパスごとに Lean ツールチェーンが違う。Expr を版に依存しない形式で書き出す方法。
  → ADR 0003（Accepted）: lean4export（修正版）の NDJSON 3.1.0 と自作の probe で書き出し、正規化器の Lean 上で環境を再構成して正規化する。
  spike で formal-conjectures の 300 件中 299 件一致、再生 3 分を確認。
- **Q-ID-4** コーパスの宣言のうち、どれを「主張」として数えるか。モジュール名の接頭辞（例: `FormalConjectures.*` は主張、`FormalConjecturesForMathlib.*` は補助の定義）と、
  自動生成された宣言（`_proof_`、`match_`、`eq_1`、インスタンス、`_aux` など）の除外規則を決める。
  参考: spike の暫定規則（`FormalConjectures.*` の定理で、`_` で始まる部分や数字の部分を含む名前を除く）では 9,767 件。
  `eq_1`（定義の展開等式）が残るなど、まだ粗い。
  2026-11-27: 展開等式（`eq_N`、`eq_def`、`eq_unfold`）も除くようにした（`bench/stage1/select_statements.py`）。
  さらに、`@[deprecated] alias` で残された古い名前を除く必要がある（Mathlib の中の重複の大半がこれ）。probe に deprecated 属性の書き出しを足す。
- **Q-ID-3** ID の長さ。base32 の SHA-256 は約 52 文字で、AI が何度も扱うとトークンの負担になる。
  表示用の短縮形（Git の短縮ハッシュのような形、衝突時は伸ばす）を用意するか。v1 を凍結する前に決める。

### 正規化

- **Q-NORM-1** universe レベルの正規化（`max u v` と `max v u`、`imax`、`succ` の扱い）を L0 と L1 のどちらに入れるか。正準形をどう定めるか。
  → ADR 0004（Accepted）: L0 で、パラメータを最初に現れた順に振り直してから `Level.normalize` をかける（カーネルのレベル同値と同じ基準）。
- **Q-NORM-2** インスタンスを合成するときの環境（ADR 0002）。候補は「`import Mathlib` 全体 + その主張の依存先」か「主張のファイルの import 集合」。
  前者は決定的だが、元のファイルで見えていなかったインスタンスが選ばれうる。defeq 検査があるので安全性は保たれる。
  → ADR 0005（Proposed）: 段階 1 では、再生したコーパスの環境（コーパスの import の閉包）で合成する。コーパスをまたぐ比較への影響は PutnamBench で確かめる。
- **Q-NORM-3**（ハッシュの部分は ADR 0006 で解決: 未知数は主張の自由変数として、登場順と型で表す）答えが未知の問題の扱い。formal-conjectures は 2026-10-15 に `answer(sorry)` 形式を廃止し、次の形に移った（`STATEMENTS.md`）:
  - yes/no の問いは、`@[question]` を付けた普通の命題
  - 値を問う問いは、未知の答えを定義 `<定理名>.answer : T := sorry`（`@[question value]`）とし、主張はその定義を参照する
  論点は「型に sorry を含む主張」から「本体が sorry の定義をどう扱うか」に移った:
  - ハッシュ: 本体が sorry の定義は、内容ベース（`c0`）では問題ごとに別物になる。答えの定義を「穴」として特別扱いするか
  - 登録: 不変条件 3 は証明の sorry だけを想定している。本体が sorry の定義を許すか、答えを仮定として受け取る形に書き換えるか
  - status: unproven / proved / disproved のどれにもうまく当てはまらない。「答えが未確定」の状態を足すか
  - 段階 1 では件数を数えて、別集計にする
- **Q-NORM-5** 正規化器の Lean の版の扱い（ADR 0003 の spike で判明）。インスタンスの正準化の結果は Lean の版に依存する
  （DiscrTree の実装変更で、優先度が同じ候補の列挙順が変わる）。正規化器の Lean を正規化器の版の一部として固定し、
  上げるときは golden test で差分を確認する、でよいか。あるいは、合成結果の最初の 1 件に頼らない、版に依存しない正準インスタンスの選び方を設けるか。
- **Q-NORM-4** L2 の最初の補題集合。カリー化と仮定の並べ替えから始めて、どこまで広げるか。
  方針案（2026-11-27）: 検索の取りこぼしの実例から決める。段階 2 の計測（検索ありとなしの AI の比較）で「あれば使えたのに引けなかった」例を集め、
  多いものから加える。候補は `∧` / `∨` の交換、`=` の対称性、否定と不等号の書き換え（`¬ a ≤ b` ↔ `b < a`）、`↔` と 2 つの含意。
  DiscrTree は結論の形を reducible まで展開して照合するので、仮定の順序は検索では問題にならないが、結論の中のこれらの違いは吸収できない。

### 検証・信頼

- **Q-TRUST-1** `native_decide` の証明（trust L2）は、独立したカーネル（lean4checker、Lean を別実装した検査器）ではコンパイル済みコードを評価できず、再検査できない。
  docs/spec.md §6「全登録物を独立したカーネルで再検査する」との関係をどうするか。L2 だけ例外として明記するか。
- **Q-TRUST-2** 許可する公理を正確に列挙する。`Lean.ofReduceBool` のほかに `Lean.ofReduceNat`、`Lean.trustCompiler` など、
  使うツールチェーンの版で `native_decide` が実際に導入する公理を確認する。
- **Q-TRUST-3** 登録基準の時間制限 T を秒ではなく heartbeats で指定する（秒は計算機や負荷で結果が変わり、決定的でない）。
  また「出典のある主張はすべて受け付ける」と「自明な補題は拒否する」の優先順位を明記する。
- **Q-TRUST-4** 仮定の矛盾・空虚さの検査は一般には決定不能。具体的な手法（自動化で `False` を導けるか試す、`plausible` で例を探す、など）と時間制限、偽陰性があることを仕様に書く。
- **Q-TRUST-5** Lean v4.36 の `native_decide` は、`Lean.ofReduceBool` ではなく、証明ごとに補助の公理（`<名前>._native.native_decide.ax_N : e = true`）を追加する。段階 2 の `check` は、名前と形からこれを trust L2 とみなす（`lean/Aquifer/Serve/Check.lean` の `isNativeAxiom`）。ただし同じ名前と形の公理はファイル自身でも宣言できる。登録（段階 3）の前に、`e` をサーバーで評価し直して `true` になることを確かめる手順を決める。
  → 2026-11-29、ADR 0012: 名前・形だけでL2にする処理は廃止し、現在は `unverified` として成功・goal検索の適用候補から除外する。元の公理名を返す。計算と出自の検証方法は引き続き未解決。
- **Q-EXT-3** コーパスの宣言がトップレベルの名前空間に短い名前（例えば `P`）を置いていると、それを読み込んだ利用者のコードの宣言とぶつかる（段階 2 の計測で、Mathlib だけで通る証明が、コーパスを読み込んだ環境では「`P` はすでに宣言されている」で通らなかった）。登録物を名前空間に入れることを登録基準にするか、`check` で衝突を知らせるかを、段階 3 の前に決める。2026-12-02: `check` で知らせる方は入れた（`outside_imports`、`dogfood/log/2026-12-02-backlog.md` の 3）。登録基準は未定。

### 評価・安全（2026-11-29 の独立レビューから移した。[レビュー](reviews/2026-11-29-independent-review.md)）

- **Q-EVAL-1** 次の測定の前に、対象の課題、主指標、反復数、実行条件、無効な実行の基準、続行・縮小の判定基準を記録して固定する。効果が見えるまで課題を変え続けると、有利な部分だけを測る危険がある。
  比較条件も分ける: Mathlib のみ／同じコーパスを簡単な文字検索で使える／Aquifer／Aquifer＋失敗時の候補提示。独自の検索が要るのか、定理が使えるだけで足りるのかを区別するため。
  一部は実施済み（文字検索との比較、ADR 0012・0014）。ドッグフーディングの間は保留（ADR 0015）。
- **Q-SEC-1** 任意の Lean コードを実行する `check` / `verify` の OS レベルの隔離。Lean のコマンドのエラボレータは IO を実行できるので、組み込みシェルを禁止しても隔離にはならない。
  本人だけの収録でも必要（ADR 0016）。外部の入力を扱う前（段階 3 の前）に用意する。
  候補（2026-12-02 の検討）: IO・通信が起きるのはエラボレーション（ファイル内の `#eval`・`run_cmd`・`elab`・`initialize` などはふつうのプログラムとして実行される）で、カーネルが検査する項の言語には IO がない。そこで外部の登録は、ソースではなく証明項（lean4export の形式など）を受け取り、ソースをエラボレートせずに独立したカーネル（lean4checker・nanoda・lean4lean など）で検査し、主張の一致と公理（`Lean.ofReduceBool` を含む非標準の公理は拒否）を確かめる形にする。ソースのまま受けるなら、コマンドの許可リスト（自前の `elab`・`#eval`・`run_cmd`・`initialize`・`@[extern]`・`@[implemented_by]`・`unsafe` を禁止、import は served のモジュールのみ）にできるが、エラボレータは拡張できる設計なので抜け道を言い切れず、OS の隔離を重ねる必要がある。どちらの場合も簡約の重さは形式的には防げないので、時間とメモリの上限は別に要る。
  エラボレーションが残る場面: `check`（目標・誤り・候補を返すにはエラボレートが要る）と、証明項を作る提出者側。本人の利用ではローカルで実行してよい。共有の段階では、エラボレートは提出者の環境か隔離した作業環境で行い、登録の判定はカーネルの検査だけに頼る。

### 段階 1 の範囲

- **Q-S1-1** 重複が既知の対照コーパスを加える。候補: miniF2F の複数の Lean 4 版、ProofNet、PutnamBench、Compfiles、Lean Workbook。
  目的は、正規化器が既知の重複を本当に検出できるかを確かめること。重複が少なかったときに「重複がない」のか「検出できていない」のかを区別するため。
- **Q-S1-2** 「コーパスの主張のうち、Mathlib に既にあるものの割合」を指標に加えるか（Mathlib の定理の型にも同じ正規化をかけて照合する）。
- **Q-S1-3** ライセンスの確認（不変条件 8）。主対象 2 件と対照 4 件は確認済み（下の「解決済み」）。
  残り: Reservoir の取り込み候補パッケージと Lean Workbook。
- **Q-S1-4** 取り込み対象にする Reservoir パッケージの選び方。

### 先行調査（ADR 0024）

- **Q-PRIOR-1** 先行調査の対象と取り方。候補: formal-conjectures の `formal_proof`（取り込み済み）、plby/lean-proofs（Apache-2.0）、lefttosolve2/open-math-agents、GuillaumeBAUD-coder/open-math-agents（ライセンスなし）、ChironTheCentaur/rh-lab-*、Mathlib の開いた PR、Palomar の公開の提出。決めること: (1) 取り込む（索引にする）か、`gh search code` を問い合わせ時に呼ぶか、(2) ライセンスのないリポジトリは、リンクと主張の名前だけを持ち、証明の本文は持たない（不変条件 8）か、(3) 主張との照合の仕方（formal-conjectures の名前が一致するもの、型の正規化キー、言葉）。
  - 2026-12-03 に最小版を決めた（ADR 0027）: (1) 問題番号で並ぶリポジトリは索引、それ以外は問い合わせ時のコード検索（キャッシュ付き）、(2) リンクと名前だけ、(3) 名前で照合。残り: Mathlib の開いた PR、Palomar の公開の提出、名前の違う証明（型・言葉での照合）

### 外部への報告

- **Q-EXT-1** lean4export の重複除去が `Expr.eqv` を使い、束縛子の名前と種類（implicit など）を失うバグ。
  既に issue #58（2026-10-24）と修正 PR #59（2026-10-28）がある（いずれも未マージ）。
  PR #59 は `visitedExprs` だけを直していて、`noMDataExprs` の取り違えが残ることを確認し、2026-11-27 に PR #59 へ再現例と 3 行の追加修正をコメントした
  （https://github.com/leanprover/lean4export/pull/59#issuecomment-7211921352）。
  2026-11-27 に作者が `ad0cfd0` で `noMDataExprs` も `Expr.equal` で区別するよう直し、私たちの例を回帰テストに加えた
  （https://github.com/leanprover/lean4export/pull/59#issuecomment-7221275399）。
  2026-11-29 に確認: ビルドとテストが通り、修正を外すとテストが失敗する。v4.36.0 でビルドし直して `Mathlib.Data.Nat.Prime.Basic`（1,343 万行）を書き出すと、
  私たちのパッチ版と出力が完全に一致した。確認結果の返信を下書きした（投稿はユーザー）。
  マージされたら、`spike/adr0003/lean4export-aquifer.patch` のうちこの部分を外す。
  `--omit-proofs` と `--all-constants` は、上流に提案するか未定。
- **Q-EXT-2** Lean 本体の書き出し器 `leanexport`（v4.35.0-rc1 から同梱。v4.36.0 で確認）。2026-11-27 調査:
  - 中身は lean4export の取り込み（`src/lean/LeanExport/`、形式 3.1.0）。`visitedExprs` と `noMDataExprs` が `HashMap Expr _` のままで、**同じバグがある**。
    内部名の除外（`isInternal`）も同じで、`--omit-proofs` 相当の機能はない。したがって現時点では、v4.35 以降のコーパスにもパッチ版の lean4export を使う
  - 本体側にも issue leanprover/lean4#16672（2026-11-22、未解決）がある。ただし 2 つの宣言の間の取り違えだけを扱い、
    1 つの式の中での取り違え（`noMDataExprs` 側）には触れていない。lean4export の PR #59 がマージされても本体側は直らない
  - v4.36.0 には `lean4lean`、`nanoda_bin`、`leanchecker-paranoid` など独立した検査器も同梱されている。docs/spec.md §6 の「独立したカーネルでの再検査」に使える（段階 3 で検討）

### 参照情報の確認

- **Q-REF-1** docs/spec.md §12 の出典を確かめる: arXiv 2606.14000（忠実性の監査、18〜42%）、arXiv 2602.17016（M2F）、
  formal-conjectures の件数（2,615 件・うち未解決 1,029 件、2026-05 時点）。
- **Q-REF-2** §9 では Loogle と `exact?` を「同じ DiscrTree 方式」としているが、Loogle の実装（名前による索引と、候補を絞った後の照合）を確認し、流用できる部分を特定する。

## 解決済み

- **Q-LIB-1** 外部公開証明からの図書館（初期 DB）拡充 → **案 A＋B の 2 層構成**を採用しパイロット実装完了（[ADR 0033](decisions/0033-external-library-two-layer-bootstrap.md)、2026-12-19）。第 1 層: `ingest/external_catalog_sync.py` が Apache-2.0 の 6 ソース（`PrimeNumberTheoremAnd`・`pfr`・`LeanAPAP`・`LeanCamCombi`・`carleson`・`PaperLib` 6 分野）から `axiom`/`@[megatheorem*]`/`sorry` 除外で 21,731 件（うち Mathlib 単独 5,124 件）を非コンパイル索引化し、`server/aquifer_mcp/catalog.py` が `search(source="catalog[:Topic]")` と `search(query=...)` 補助欄 `external_catalog`（検証済み `results` と完全分離）で 20〜35 ms 検索を提供。第 2 層: `dogfood/Memo/AnalyticNT.lean`（19 定理）と `dogfood/Memo/AdditiveComb.lean`（24 定理）を `verify L1` で収録。Palomar メタデータや `TauCeti` への拡張はふりかえりで判断。
- **Q-NL-1** 言葉の検索の語彙のずれ → Mathlib の型の文字の索引（docstring のない定理も、型を記号と名前の列にして隣り合う 2 語とともに索引に入れる）と融合の直し。埋め込みは見送り、残るずれの例がまた集まったら考える。ADR 0023。集めた例: (1) Cauchy–Schwarz の言い方（名前の語釈で対処）、(2) 式の形 "f (i + 1) - f i"、(3) totient の積の公式（docstring はあったが融合で押し出されていた）
- **Q-ID-1** 公開 ID の方式 → A（mathlib_commit を含め、Mathlib の定数は名前で参照）。ADR 0007。

- **Q-ID-5** 公開 ID に L1 を含めるか → 含めない。ID は L0、L1 は派生の索引（ADR 0005 §5、2026-11-27）。

- **Q-S1-3（一部）** formal-conjectures・ReasBook・PutnamBench（Lean 4 部分）・Compfiles は Apache-2.0、
  miniF2F-lean4・ProofNet-lean4 は MIT で、いずれも取り込める。詳細と各コーパスの Lean / Mathlib の版は `docs/corpora.md`（2026-11-27 調査）。
