# 用固定切點加速 SQL 等值連接計數

[English](README.md) · 繁體中文

本輪第三題。給一段出發紀錄和另一段到達紀錄，問兩邊同站的配對有幾筆。資料固定、儀表板只在有限的時間切點取窗時，可以先建立一份精確索引。之後可換任何一組已知切點來問，計算成本不再依賴窗內的紀錄筆數。

[英文論文 PDF](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4 證明](WindowJoins.lean)

Lean 從逐筆配對計數推到分箱頻次相乘、二維前綴表與四角查詢，並證明兩側視窗的單筆加入規則。C++ 的陣列實作由巢狀迴圈和 DuckDB 另外核對。

## 計數公式與複雜度

將兩邊分別按查詢切點切成互斥的小區間。令 $a_{ik}$ 是左邊第 $i$ 個區間內、鍵 $k$ 的筆數，$b_{jk}$ 是右邊第 $j$ 個區間內的筆數。第 $(i,j)$ 格的等值連接總數是

$$
C_{ij}=\sum_k a_{ik}b_{jk}.
$$

每個配對恰好落在一格。將 $C$ 建立二維前綴和，原本的兩個長窗就能用矩形四角的加減回答。若同一鍵在兩邊分別出現於 $s_k$、$t_k$ 個小區間，稀疏建表訪問 $\sum_k s_kt_k$ 組區間配對，前綴和另需格數的時間和空間。格數少時程式改用連續的密集計數陣列。查詢透過二分找四個切點後，查表做四角加減。切點有預先編好的索引時，查表本身是常數時間。

比較的另外兩個索引以外方法也利用重用。滾動視窗方案在左邊插入一個鍵時，把右邊同鍵的筆數加到當前答案，刪除則扣除，反之亦同。任意區間方案先把區間問題改寫成四個前綴問題，按照左端分塊和右端掃描順序處理重複的前綴角點。移動端點時以同樣的筆數增量更新。這讓實驗能比較不同重用型態。

## 比較方式

使用 2024 年 9 月的 Divvy 公開資料，共 821,276 筆乘車紀錄。出發和到達分別依時間排序，去掉該側無站點或無時間的紀錄，保留 632,126 筆出發和 628,326 筆到達。工作量使用真實記錄和可重現的合成查詢區間。測只使用站點、以及站點加當地時鐘小時兩種等值鍵。 [Divvy 系統資料](https://divvybikes.com/system-data)

用移動視窗、重新排列的前綴角點，以及最多約 32 MiB 的原生區塊前綴索引比較。網格的二維前綴表預算為 16 MiB。冷計時包括建立網格與回答整批查詢，重用計時使用已建好、可回答各種切點組合的網格。另用 DuckDB 的分組後相乘 SQL 核對每個情境的 24 筆樣本。這個 SQL 直接計算等值連接的精確配對數，並用 prepared statement 重用查詢計畫。 [DuckDB prepared statements](https://duckdb.org/docs/current/sql/query_syntax/prepared_statements)

## 實測

共用切點的實驗每側設定 13 個可能的切點，建立的二維前綴表有 169 格。下列時間是整批查詢，基準欄取原生移動視窗、角點排序和已建好的區塊前綴索引中最快者。

| 查詢數與鍵 | 最快比較基準 | 建表加查詢 | 已建表的查詢 |
|---|---:|---:|---:|
| 768，站點 | 0.969 毫秒 | 0.549 毫秒 | 0.0131 毫秒 |
| 768，站點＋時鐘小時 | 8.171 毫秒 | 1.320 毫秒 | 0.0133 毫秒 |
| 2,048，站點 | 2.621 毫秒 | 0.591 毫秒 | 0.0339 毫秒 |
| 2,048，站點＋時鐘小時 | 5.701 毫秒 | 1.361 毫秒 | 0.0349 毫秒 |

含建表快 1.76–6.19 倍。已建表的批次快約 74–614 倍。重用索引只保留切點與 1,352 位元組的前綴表，便可查既定切點間的新組合。滾動時間窗使用移動視窗較快，任意切點的實驗則由區塊前綴索引最快。在 16 MiB 的網格預算下，後兩組工作量的切點數超過可建立的表格大小。

兩份實驗合計和 DuckDB 逐一核對 192 個樣本。原生程式在實測前另用巢狀迴圈核對 2,660 個小型查詢，其中包括用舊索引回答新的切點組合。

[Divvy 主實驗](divvy-results.json) · [共用切點重跑](divvy-repeat.json)

等值連接的分組與增量維護已有廣泛研究。本題利用查詢切點重用，量化建表及索引重用在什麼工作量下有優勢。 [F-IVM](https://doi.org/10.1007/s00778-023-00817-w)

## 重跑

從本資料夾執行。使用 C++20 編譯器與[實驗用 Python 環境](../../README.zh-TW.md)。加上 `--duckdb` 會重跑獨立的 SQL 核對。

```sh
join_build="$(mktemp -d)"
"${CXX:-c++}" -std=c++20 -O3 join.cpp -o "$join_build/join"
"$join_build/join"
curl -fL https://divvy-tripdata.s3.amazonaws.com/202409-divvy-tripdata.zip \
  -o "$join_build/divvy-202409.zip"
python3.12 -B benchmark.py --binary "$join_build/join" --zip "$join_build/divvy-202409.zip" \
  --work-dir "$join_build/work" --duckdb
python3.12 -B benchmark.py --binary "$join_build/join" --zip "$join_build/divvy-202409.zip" \
  --work-dir "$join_build/work" --duckdb --scenarios shared_cutoffs --queries 2048 --seed 18891
```

## Zenodo DOI

- An Exact Cutoff Index for Windowed Equijoin Counts · [10.5281/zenodo.24682685](https://doi.org/10.5281/zenodo.24682685)
