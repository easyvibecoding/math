# 從配對改動重建前饋電路的聯合響應

[English](README.md) · 繁體中文

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · 2026 年 11 月 30 日

一個權重單獨改了，輸出完全沒變。和其他權重一起改，它的影響才出現。要做多少次實驗，才能預測一組從沒試過的聯合改動？

在一個固定仿射電路的例子中，**100 項改動有 30 項單獨測不到效果**。用隨機選取的改動幅度，**5,483 次精確測量**就能重建全部響應，單次最多改 32 項。這個例子所屬的帶正負係數圖族，如果只能做開關查詢，最壞可能要量 **超過 10 億次**。

[沉默改動論文 PDF](silent-queries.pdf) · [Lean 4](SilentQueries.lean) · [Transformer 實測](#公開-transformer-實驗)

## 數學結果

- 在固定仿射前饋圖中，一組獨立邊改動的精確交互作用，是依拓樸順序串起來的傳遞量乘積。最短路長度決定最少可觀測改動數，也決定有限改動預算下的輸出張成空間。
- 若知道拓樸順序，而且每個單項改動都會改變輸出，單項與兩兩配對的測量已能精確重建任意多項、任意幅度的改動。總共 $n$ 項改動、其中至多 $h$ 項單獨無效時，最壞情況需要同時改 $\min(n,h+2)$ 項。
- 固定注意力頭的輸入後，鍵與值的聯合效應等於「路由改變」乘上「內容改變」。同時改兩個值的二階項，在頭內為零。同時改一個鍵與兩個值的三階項，在頭內也為零。後續非線性層能產生這兩種效應。

Lean 核驗遞迴中的鏈乘積、配對重建、在可觀測改動處拆鏈，以及單項效應為零的反例。它也核驗注意力乘積、以位置數表示的秩上界、頭內三階項為零，以及輸出效應的分解。論文另推導仿射電路模型，證明最短路、張成空間、最差測量階數、更緊的秩上界與曲率界。[配對重建論文 PDF](paper.pdf) · [Lean 4](NeuralInterventions.lean)

傳遞量的有序乘積可由古典靈敏度分析推出。Crochiere 與 Oppenheim 的式（27）列出單支路靈敏度，式（33）給出無遞迴時的單支路有限改動精確式。本研究的可識別性問題只給定純量輸出，探討哪些未知聯合響應可以重建。[1975 年原文第 587–588 頁](https://dsp-group.mit.edu/wp-content/uploads/2024/11/RCrochiere0475.pdf#page=7)

## 沉默改動與測量次數

在係數可正可負的圖上，有 $h$ 項沉默改動時，開關查詢最壞可能要量 $2^h$ 次。知道改動的拓樸順序、也允許不同幅度時，隨機方法用 $O(n^2)$ 次精確的純量測量就能以高機率重建，單次最多同時改 $\min(n,h+2)$ 項。若響應係數皆非負，只用開或關也能確定性地在 $O(n^2)$ 次內重建。[精確驗證數據](silent-query-verification.json)

Lean 驗證給定探測情境後的重建公式，以及確定性演算法根據先前答案選擇下一次開關查詢時的下界。探測情境的存在、搜尋方法和隨機查詢次數界由論文證明。

相關的稀疏電導研究問的是，同一個精確模型最少要保留幾個內部變數，才能回答所有允許的改動。[稀疏電導論文](../path-solve/sparse-edits.pdf)

```bash
lake build SilentQueries
python3 -B research/neural-circuits/verify_silent_queries.py \
  | diff -u research/neural-circuits/silent-query-verification.json -
```

## 公開 Transformer 實驗

交互作用會不會離開注意力頭後才出現？我們用 OpenAI 公開的 64 節點引號電路遮罩定位第 10 層、第 82 頭，索引從 0 開始。在全部 32 筆公開提示上逐組修改模型權重，比對頭內推導出的交互作用與最終的輸出效應。輸出讀值取原任務的兩個結尾 token `")` 與 `')` 的 logit 差。[OpenAI 論文與任務定義](https://cdn.openai.com/pdf/41df8f28-d4ef-43e9-aed2-823f9393e470/circuit-sparsity-paper.pdf) · [公開模型](https://github.com/openai/circuit_sparsity/tree/dbf1fe0d27b76c19e10d2a715f28c2e5da535e08) · [原任務 token 的測量資料](quote-closing-results.json)

| 結果 | 實測 |
|---|---|
| 鍵與值配對 | 25%、50%、100% 三種移除強度共 1,440 次。完全歸零時，線性預測誤差是實測 RMS 的 4.46%。 |
| 鍵與值配對的探索性篩選 | 以 0.01 logit 為門檻，保留 373 次，涵蓋實測達門檻 360 次中的 355 次。360 次的符號全對。 |
| 值與值配對 | 96 次對照。頭內交互作用為零，最終交互作用最高達 0.21309 logit。 |
| 一鍵加兩值 | 480 次測試。頭內三階項皆為零，最終仍有 18 次超過 0.01 logit，最大幅度 0.05178。 |

用裸引號 token 量測同一組改動時，值配對與三階項最大幅度也分別達到 0.19848 與 0.04646 logit。實測涵蓋一個電路，篩選是在同一批用於探索的公開提示上評估。[裸引號測量資料](quote-results.json)

## 共享權重與留出測試

一個權重即使只同時控制兩條邊，也可能要把所有權重一起改，才看得到某項聯合效應。若有 $m$ 個依序排列、各含 $r$ 個通道的內部改動，前後各有 $r-1$ 個可分別啟用的探測改動，且單項探測矩陣可逆，$r^2(1+m+\binom m2)$ 次純量測量就能精確重建，單次最多改四項。測量總數達到最壞情況下界，且確實有需要四項聯合測量的例子。[延伸論文](shared-edits.pdf) · [Lean 4](SharedInterventions.lean)

非線性實驗每筆提示只用原始輸出、單項與配對共 16 次評估做預測，再逐組改權重核對剩下的 16 種組合。測試涵蓋兩個公開模型，補引號模型另做了跨兩層的改動。用新生成提示校準區間，另以未參與校準的生成提示與公開樣本量覆蓋率。[補引號實測](joint-quote-results.json) · [數括號實測](joint-bracket-results.json) · [跨層實測](joint-cross-layer-results.json)

在數括號模型的八筆事後選取提示上，固定注意力頭後的 top‑k 啟用集合，配對預測 RMS 誤差由 0.28942 降到 0.03092 logit。只固定注意力頭的啟用集合時，誤差為 0.29197 logit。[啟用集合重播實測](frozen-topk-results.json)

## 重現

用專案指定的 Lean 版本在 Repo 根目錄執行下列指令。精確算術程式比對小型帶正負號的計算圖，包含 16,128 次鏈差分與 6,392 次不同改動幅度的重建。GitHub Actions 同時檢查證明依賴並重編 PDF。[環境安裝](../../README.zh-TW.md)

```bash
lake build NeuralInterventions
python3 -B research/neural-circuits/verify_neural_interventions.py \
  | diff -u research/neural-circuits/verification.json -
```

完整模型實驗可在 Ubuntu 24.04、WSL 2 或 Apple Silicon macOS 的 Python 3.12 重跑。公開權重約 642 MB。已發布的數據使用 arm64 macOS 的 CPU、PyTorch 2.7.1、四個執行緒，每批四筆。重跑後可將每個讀值及強度的 `summary` 和記錄數據對照，浮點尾數可能隨平台而異。[下載與執行指令](README.md#reproduce) · [原任務 token 的測量資料](quote-closing-results.json) · [裸引號測量資料](quote-results.json)

延伸研究的 Lean 4 核驗涵蓋矩陣遞迴重建、四階項不可由三階量測看見、矩陣擾動等式、有限配對近似的三階餘項，以及硬遮罩跳變反例。自適應測量下界、誤差上界及統計保證由手稿證明。完整實驗與驗證可按英文重跑指令執行。[共享權重研究的重現指令](README.md#reproduce-the-shared-weight-study)

## Zenodo DOI

- Pairwise Recovery of Joint Edits in Feedforward Circuits · [10.5281/zenodo.24682432](https://doi.org/10.5281/zenodo.24682432)
- Joint Weight Edits with Shared Parameters: Exact Recovery and Nonlinear Error · [10.5281/zenodo.24682444](https://doi.org/10.5281/zenodo.24682444)
- Learning Silent Edits with Bounded-Support Queries · [10.5281/zenodo.24682485](https://doi.org/10.5281/zenodo.24682485)
