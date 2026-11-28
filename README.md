# Math

數學研究的長期工作區。每個本機研究題目有一個資料夾，可從裡面的 README 找到手稿、證明、實驗結果和重跑指令。

## 研究

| 題目 | 成果與驗證 |
|---|---|
| [長環平面圖的精確計數](research/graph-counting/README.md) | 研究獨立集、匹配與最大匹配的精確計數。手稿給出演算法與歸約。Python 重跑小圖與構件檢查，Lean 4 核對餘數與互質引理。 [手稿](research/graph-counting/planar-counting.pdf) |
| [長路徑上的選擇性拉普拉斯求解](research/path-solve/README.md) | 手稿推導快取與回復公式。程式核對 392 次查詢，並在四張原始路網比較強基準，最大為 11,548,845 個節點。 [手稿](research/path-solve/note.pdf) |
| [數獨候選數、環長與第二解](https://github.com/easyvibecoding/sudoku-girth) | 獨立研究 Repo，收錄三篇手稿、Lean 4 驗證範圍和可重現實驗。 |

長環圖計數與選擇性求解都從沒有岔路的路徑切入。一個把邊拉長來控制環長，另一個先壓縮路徑，再算回查詢點。

接續研究時，從對應題目的 README 和實際驗證命令開始。 [研究工作約定](AGENTS.md)
