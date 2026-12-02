# 0026. Work の節を subagent に任せ、親は計画・組み立て・記録を持つ

- 状態: Accepted（2026-12-03）
- 関連: [ADR 0025](0025-loop-segments-cost-metrics.md)（区間）、[dogfood/README.md](../../dogfood/README.md) ルール 5a、[skills/aquifer-prove](../../skills/aquifer-prove/SKILL.md)
- 担当: Claude（ADR 0025 で提案し、ユーザーが「subagent は使って OK」と了承）

## 背景

ADR 0025 の区間で 1 区間のコンテキストは抑えられるが、`/clear` はユーザーの手作業で、1 問あたり 3〜5 回になる。コンテキストを使っているのは補題を埋める作業（Lean のコードを書く出力、`check` の結果、Mathlib の `grep`）で、計画と組み立てに要るのはその結果（通ったか、詰まったか、friction）だけ。

## 決定

1. 親のセッションは Plan（先行調査・骨組み）、組み立て、Finish（`verify`・メモ・記録・候補の振り分け）を持つ
2. Work の節（`sorry` の補題のまとまり 1 つ）は、新しい subagent（`general-purpose`。親の文脈を引き継ぐ `fork` は使わない）に任せる。渡すもの: 作業ファイルの場所、埋める補題の名前、方針（作業ファイルの冒頭のコメント）、使ってよいメモの分野、スキルの Work と Stuck の手順、守ること（目標と他の補題の主張を変えない。主張を変えるなら理由を返す。`sorry` を増やさない。新しい補題は docstring 付きで足してよい）。返させるもの（短く）: 埋めた補題・残った補題と詰まった理由、足した補題、friction（費用付き）、`## 数字` のキーの数
3. subagent は 1 つずつ順に動かす（同じ作業ファイルを編集するため）。親は結果ごとに `check` し、記録に節を足して in progress でコミットする
4. `/clear` の区切りは、親の区間（Plan の後、Finish の後）だけにする。目安は 1 問あたり 1〜2 回
5. subagent が詰まって返したら、親が方針を見直す（スキルの Stuck の 3）。同じ節を同じ指示で 2 回は任せない

## 結果

- 良い点: 親のコンテキストは節ごとの短い報告だけ増える。`/clear` の手作業が減る
- 確認: `general-purpose` の subagent から Aquifer の MCP（`search(name=)`）を呼べた（2026-12-03。ツールの読み込みと 1 回の呼び出しで約 3.9 万トークン。これが 1 回あたりの固定費の目安）
- 悪い点: subagent は毎回まっさらから始めるので、作業ファイルの冒頭とスキルを読む分の費用がかかる。friction は subagent の自己申告になり、親が直接見ない。`metrics.py` のセッションの数字は親だけを数える
- 判定（次のふりかえり）: 1 問あたりの `/clear` の回数（`clears`）が 2 以下か。親のセッションの `max` が 15 万以下か。subagent の報告の friction が、従来の記録と同じくらいの細かさで残っているか
