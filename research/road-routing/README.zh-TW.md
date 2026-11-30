# 有臨時封路時的精確最短路

[English](README.md) · 繁體中文

本輪第二題。在固定路網上反覆查路，每輪可以封閉少數道路或增加幾條道路的成本。把無岔路的長段先壓縮，查詢時只處理變動點和端點的位置。算法會回傳精確距離，也能判定路線不通。

[英文論文 PDF](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4 證明](RoadRouting.lean)

Lean 證明道路刪除與加價後的長段成本、縮圖的最短距離與可達性、ALT 重加權，以及雙向搜尋的鬆弛與終止條件。C++ 的圖形輸入、事件排序和優先佇列由原生測試另外核對。

## 路徑等價與搜尋正確性

保留度數不等於二的點，並為每個單純環分量保留一個點。其他點按各長段串成路徑。前處理保存每個原始邊在長段裡的位置。查詢時把內部起點及終點插入相應的長段，按位置排序受影響的邊和端點。一段的有效成本是原長度與暫時增加成本的總和。遇到封路時，該段的連接不加入查詢圖。

連得通的路線沿每個中間長段走到下一個保留點，或走到查詢指定的端點。原圖路線可投影成成本不增加的縮圖走法。縮圖上的每一條邊能展開成同成本、實際可通過的原圖路徑。因此兩邊的最短距離及不可達性相同。每輪恢復前一輪的修改，只對當輪被點到的邊和長段更新狀態。

前處理找長段需 $O(n+m)$。若一次查詢調整 $k$ 條道路，從乾淨狀態建立查詢圖的額外成本是 $O((k+2)\log(k+2))$，與受影響長段的長度無關。若需清除上一輪，另付上一輪變更數的線性成本。再以雙向 ALT 解縮圖。地標距離取自未調整的原圖。加價與封路會讓這些原有下界保持有效，在壓縮後的邊上也能由逐邊三角不等式得到相同的可行勢函數。

以 $h(v,t)$ 表示最大的地標距離差。每條可通過的縮圖邊都有 $|h(u,t)-h(v,t)|\le w(u,v)$，起點也成立。使用 $P(v)=h(v,t)-h(v,s)$ 後，有向重加權成本 $2w(u,v)+P(v)-P(u)$ 皆非負。整條路的勢差會消去到只剩 $P(t)-P(s)$，所以可在此權重上跑雙向 Dijkstra 後換回原距離。

## 比較方式

原圖的雙向 Dijkstra 與雙向 ALT 使用同一份 C++ 搜尋核心。縮圖的 ALT 沿用原圖的四個地標、相同的勢函數、堆積和終止規則。已重用的地標前處理與長段額外前處理分開記錄。正式測試先用 1,680 次小圖查詢和 Bellman–Ford 型逐輪鬆弛核對，再逐一核對三張原始路網上的距離。

原始資料使用盧森堡、比利時和荷蘭的道路拓撲，每條原始邊給單位成本。每張圖各測 96 組端點、每種方法跑三輪，報查詢中位數及第 90 百分位。兩種工作量分別是固定路網和每輪 32 條局部變更。變更組包含起點附近的一條封路，另外抽樣封路與加價。 [DIMACS10 道路圖](https://sites.cc.gatech.edu/dimacs10/archive/streets.shtml)

## 實測

表中延遲為第一個種子的查詢中位數，加速範圍包含兩個種子。每輪有 32 條變更，最快的原圖基準皆為雙向 ALT。

| 原始路網 | 原圖頂點 | 保留頂點 | 原圖 ALT → 縮圖 ALT | 兩輪加速 |
|---|---:|---:|---:|---:|
| 盧森堡 | 114,599 | 16,905 | 0.250 → 0.071 毫秒 | 3.50–3.62 倍 |
| 比利時 | 1,441,295 | 292,366 | 3.917 → 1.104 毫秒 | 3.55–3.62 倍 |
| 荷蘭 | 2,216,688 | 641,810 | 2.081 → 0.714 毫秒 | 2.92–3.11 倍 |

按各輪的額外縮圖前處理與查詢中位數差估算，約 11–43 次查詢可攤回縮圖成本。兩輪共核對 1,152 次工作量中的查詢，含固定圖與稀疏變更兩組。

- [盧森堡](luxembourg_osm-results.json) · [第二種子](luxembourg_osm-repeat.json)
- [比利時](belgium_osm-results.json) · [第二種子](belgium_osm-repeat.json)
- [荷蘭](netherlands_osm-results.json) · [第二種子](netherlands_osm-repeat.json)

雙向 ALT 沿用 Goldberg 與 Harrelson 的地標勢函數。長段壓縮與更一般的道路捷徑前處理已有研究。本題聚焦在常換起訖點、獨立稀疏道路變更，以及已壓縮長段內的調整成本。 [ALT](https://www.microsoft.com/en-us/research/publication/computing-the-shortest-path-a-search-meets-graph-theory/) · [Customizable Contraction Hierarchies](https://arxiv.org/abs/1402.0402)

## 重跑

從本資料夾執行。將三份公開網路圖快取在同一資料夾。使用 C++20 編譯器，並啟用 Python 3.12 的[實驗環境](../../README.zh-TW.md)轉換資料。

```sh
route_build="$(mktemp -d)"
mkdir -p "$route_build/data"
for dataset in luxembourg_osm belgium_osm netherlands_osm; do
  curl -fL "https://nrvis.com/download/data/misc/$dataset.zip" \
    -o "$route_build/data/$dataset.zip"
done
"${CXX:-c++}" -std=c++20 -O3 route.cpp -o "$route_build/route"
"$route_build/route"
python3.12 -B prepare.py "$route_build/data" "$route_build/roads"
for dataset in luxembourg_osm belgium_osm netherlands_osm; do
  "$route_build/route" "$route_build/roads/$dataset.bin" 96 5719
done
```

將種子 `5719` 改為 `8713` 可重跑第二組端點與道路變更。

## Zenodo DOI

- Exact Road Routing Under Sparse Closures and Tolls · [10.5281/zenodo.24682646](https://doi.org/10.5281/zenodo.24682646)
