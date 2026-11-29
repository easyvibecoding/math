# Lean 4 形式化驗證

[English](README.md) · 繁體中文

這份資料以 Lean 4.19.0 和 Mathlib v4.19.0 核對論文中的解之間的對應、局部支援論證及定量不等式。下表列出各定理的驗證範圍。其餘數學推導見論文。

## 重跑驗證

請先備妥 `elan`，再從 Math Repo 的根目錄執行。共用工具鏈選用 Lean 4.19.0，[根目錄的 Lake manifest](../../../lake-manifest.json) 固定 Mathlib 及其相依項目的版本。

```sh
lake exe cache get
lake build SudokuGirth
lake env lean research/sudoku-girth/formal/Audit.lean
lake env lean research/sudoku-girth/formal/FollowupsAudit.lean
```

部分 macOS 版本若無法啟動原生快取執行檔，可在 Lake 取出相依項目後，用 Lean 直譯器下載快取。

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build cache
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

兩份查核會列出指定定理所依賴的公理。Math 的工作流程也逐一查核 Sudoku 函式庫中的安全宣告，只接受標準的 `propext`、`Quot.sound` 和 `Classical.choice`。證明使用 Lean 核驗的有限判定與標準策略。

## 定理一覽

| 論文步驟 | Lean 定理或定義 | 驗證範圍 |
| --- | --- | --- |
| OR 與指定的參考解 | `or_gate`, `alternativeModelsEquiv` | OR 輔助變數的唯一性，以及帶守衛的測例中，第二解和原始模型之間的等價。 |
| 子句與變數的連接 | `clause_signature`, `hub_choices`, `VariableCycles.networkEquiv` | 對任一變數環紀錄，證明雙份網路之間的等價。紀錄提供保持變數的排列，每個變數恰有一個軌道，每個軌道恰有一個代表。 |
| 交錯路徑與閉合固定點 | `alternatingEquiv`, `odd_path_same_ends`, `previous_pin_valid`, `previous_pin_injective` | 給定起始顏色後路徑配色唯一，奇數長路徑的端點顏色相同，前一個固定點的索引有效且為單射。 |
| 拉長自由環 | `Subdivision.free_subdivision_girth` | 明確構造的細分圖中，每條拉長的邊各有一個具名線段。保留的原始邊必須形成匹配，各線段具名的兩個端點必須不同。 |
| 從二分圖預著色轉為數獨 | `GraphFrame.nativeCompletionEquiv`, `GraphFrame.native_available_iff`, `box_column_blank_scope` | 繪入框架的圖之合法著色與原生數獨填法等價。也核對線索直接定義的候選集合，以及參與的宮與直行的空格範圍。框架提供固定補集匹配的覆蓋與單射條件。 |
| 候選支援 | `UnitNetwork.girth_candidate_support` | 由所選交集圖的無環性，證明指定候選可擴充到任一更小的有限區域集合。前提包括每區域的支援條件，以及任一對相異範圍至多共用一個空格。 |
| 兩候選計數 | `occurrences_exactly_two`, `binary_count`, `binary_count_infeasible`, `branchEquiv` | 核對關聯次數、相反選擇圖的每個分量有兩種選法，以及按分支將解分成互不重疊的集合。 |
| 固定冪次下界與解析上界 | `subdivision_budget`, `branching_from_moore` | 核對多項式細分長度的自然數冪次不等式，以及由偶數環長的 Moore 不等式推導度數為三之頂點數上界的實數不等式。 |

論文證明完整預著色歸約的組裝、以 Hall 定理分解其補集、由明確大小推出執行時間，以及用 SAT 和計數 SAT 完成最後的複雜度分類。上表對應其中已由 Lean 核驗的引理。`branching_from_moore` 以前人 Alon、Hoory 和 Linial 證明的偶數環長 Moore 界不等式為前提。另有 Python 驗證器用實際構造的測例核對。

## 延伸論文

`SudokuGirth.Followups` 核對恰選一個的約束中各項出現次數、由數獨計數得到的 `12κ` 個長約束出現次數上界，以及一對匹配端點的相容性和顏色唯一性。上方的延伸查核指令會列出這五項宣告所依賴的公理。完整計數歸約、代數圖構造和執行時間界限見各篇論文。 [延伸論文與重跑指引](../research/followups.md)
