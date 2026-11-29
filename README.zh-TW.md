# Math

[English](README.md) · 繁體中文

[![Research checks](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

數學研究的長期工作區。每個本機研究題目有一個資料夾，可從裡面的 README 找到手稿、證明、實驗結果和重跑指令。

## 研究

| 題目 | 成果與驗證 |
|---|---|
| [用編輯區間更新多關鍵詞搜尋](research/revision-search/README.zh-TW.md) | 第一順位。已有編輯紀錄時，對 SQLite 與 CPython 六個檔案做精確重疊計數，48 個樣式比最快的完整掃描快 24.1–42.5 倍。 [論文](research/revision-search/paper.pdf) · [Lean 4 證明](research/revision-search/RevisionSearch.lean) |
| [有臨時封路時的精確最短路](research/road-routing/README.zh-TW.md) | 第二順位。對三張原始路網比較使用相同地標的雙向 ALT。在每輪改動 32 條道路的工作量上快 2.92–3.62 倍。 [論文](research/road-routing/paper.pdf) · [Lean 4 證明](research/road-routing/RoadRouting.lean) |
| [用固定切點加速 SQL 等值連接計數](research/window-joins/README.zh-TW.md) | 第三順位。Divvy 真實紀錄上的共用切點查詢，含建表相較最快原生基準快 1.76–6.19 倍，另有 DuckDB 逐項核對。 [論文](research/window-joins/paper.pdf) · [Lean 4 證明](research/window-joins/WindowJoins.lean) |
| [長環平面圖的精確計數](research/graph-counting/README.zh-TW.md) | 一次查詢依然成立，即使要求平面二分長環圖刪除任一頂點後仍連通。緊湊版保留 $N/g$ 的線性界。 [新論文](research/graph-counting/biconnected-counting.pdf) · [原延伸](research/graph-counting/one-query.pdf) |
| [長路徑上的選擇性拉普拉斯求解](research/path-solve/README.zh-TW.md) | 分岔區塊也能用固定外部網路精確求解。IBM PG2 每輪改 768 條邊，比同區塊 CHOLMOD 更新快 6.07 倍。另有圖論定理判定影響空間的通用最小維度。 [新論文](research/path-solve/branching-patches.pdf) · [原延伸](research/path-solve/corridor-scenarios.pdf) |
| [數獨候選數、環長與第二解](research/sudoku-girth/README.zh-TW.md) | [最短環與第二解](research/sudoku-girth/paper/sudoku-girth.pdf) · [候選壓縮與 #SAT](research/sudoku-girth/paper/candidate-excess.pdf) · [候選數緊界與全域支援](research/sudoku-girth/paper/sharp-girth.pdf)。另收錄 [Lean 4 證明](research/sudoku-girth/formal/README.zh-TW.md) 與 [重跑方法](research/sudoku-girth/research/followups.md)。 |

長環圖計數與選擇性求解都從沒有岔路的路徑切入。一個把邊拉長來控制環長，另一個先壓縮路徑，再算回查詢點。

前三題依開工前的成功機會排序。文字版本的候選區間可直接用編輯位置界定。路由可壓縮的比例能先從道路度數看出來。等值連接的收益還取決於查詢切點是否重用，以及強基準的前處理成本。

接續研究時，從對應題目的 README 和實際驗證命令開始。 [研究工作約定](AGENTS.md)

## 驗證與編譯

文字搜尋、道路路由、等值連接、數獨與四篇延伸論文沿用 **Chia Chuan Hsu（許嘉銓）、GPT-6.2 Sol** 的署名。數獨三篇與原始提交歷史收在 `research/sudoku-girth`。GitHub Actions 會建置八個 Lean 函式庫、查核公理依賴，並重跑原生對照測試和四份數獨驗證報告。工作流程也會重編並上傳十篇論文的 PDF。

從根目錄執行。Lean 由 Elan 根據 `lean-toolchain` 選用。原生測試需 C++20 與 Python 3，編譯論文需 XeLaTeX、TikZ 與 `Noto Serif CJK TC` 或 macOS 的 `Songti TC`。

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
bash scripts/check-native.sh
bash scripts/check-sudoku.sh
bash scripts/build-papers.sh "$(mktemp -d)"
```

各題 README 提供公開資料上的完整重跑指令。小型原生驗證可以在無資料集下載的環境執行。Ubuntu 的論文字型套件與安裝指令見 [GitHub Actions 設定](.github/workflows/research.yml)。
