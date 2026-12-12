# 一張能區分適應列表著色與單一衝突著色的邊臨界平面圖

[English](README.md) · 繁體中文 · [預印本](paper.pdf) · [LaTeX 手稿](paper.tex) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119650)

**一張 18 個頂點、38 條邊的簡單平面圖，回答了 [Casselgren 與 Eriksson 的第 4.4 題](https://arxiv.org/pdf/2509.13913v1#page=10)。** 它的分離列表著色數、適應列表著色數和單一衝突著色數依序是 **(3, 3, 4)**。任刪一條邊就變成 **(3, 3, 3)**。在任何真子圖上，任意三色禁對配置都有解。本文未判定是否還有更小的平面例子。

圖 1 畫出兩種帶根的圖。第一種取兩份，第二種取一份，只把三個根合併。每份都能擋下一個根的選項。改用適應列表著色後，較大那份一定能延伸任何根色。原因是一條長度為二的路徑只能禁止兩端取某一對不同的顏色，但其他邊若要讓整份無解，卻會迫使這兩色相同。

## 驗證範圍

[論文](paper.pdf) 直接證明定理 1，包含平面嵌入、引理 3 的分類，以及刪邊後對任意禁對的結論。[Lean 4.19.0](PlanarGap.lean) 在命名空間 `PlanarGap` 中核對以下未刪邊的命題。

| 宣告 | 範圍 |
| --- | --- |
| `compact` | 指定的 38 個禁對擋住所有三色選擇。 |
| `conflict_upper` | 四色的禁對任取，根先選定任何顏色都能延伸。 |
| `separation_lower` | 指定的 18 張列表各有兩個不同顏色，相鄰列表交集至多一色，且無法選出相鄰點異色的著色。 |
| `separation_upper` | 相鄰列表交集至多一色，每張列表至少三色時，能選出相鄰點異色的著色。兩表不相交時用任一預設顏色當邊標記。 |
| `adaptable_lower` | 沿用上面的二色列表，指定邊標記後也不存在適應列表著色。 |
| `adaptable_upper` | 顏色集合與邊標記任取，每張列表至少三色時，必有適應列表著色。 |
| `reduced_extension`、`seven_extension` | 縮減後的適應列表限制有解，且較大那份圖能延伸任意根色。 |

`Three` 表示可以避開任意兩個指定的顏色。`three_of_distinct` 證明列表中有三個不同顏色就符合這項條件。Lean 回報兩個列表著色下界都不依賴公理，單一衝突著色的上下界只依賴 `propext`，兩個列表著色上界依賴 `propext`、`Classical.choice` 和 `Quot.sound`。

[edges.txt](edges.txt) 每行的 `u v a b` 表示禁止頂點 u 選 a 且頂點 v 選 b。根編號為 0。兩份 F 各用 1–5 和 6–10，順序都是 w、a、b、c、d。H 用 11–17，順序為 x、p、b、c、z、u、v。

[驗算程式](check.py) 將逐邊資料與手稿的內邊表格和 Lean 編碼比對，核對刪點順序，再算出每個根值在每份圖上的延伸數。對指定的禁對，每條邊都能成為唯一違規的邊。引理 2 和 4 進一步證明，刪掉任一條邊後，即使重新指定所有禁對仍有解。程式也枚舉縮減後的 300,125 種配置，允許任一位置沒有禁對。無解的 48 種剛好是式 (1) 的所有重新命名方式。計數見[原始輸出](output.txt)。

## 重跑

在 Ubuntu 24.04 或 macOS 使用專案指定的 Lake 工具鏈、保留斷言的 Python 3.10 以上版本及 XeLaTeX。Windows 使用 WSL 2 的 Ubuntu。從專案根目錄執行以下指令。

```sh
lake build PlanarGap
bash scripts/build-papers.sh /tmp/planar-gap-papers research/planar-conflict-gap/paper.tex
cd research/planar-conflict-gap
python3 -B check.py | diff -u output.txt -
```

本次環境為 Apple M2、macOS 27.2.1 和 Python 3.15.2。枚舉只用標準函式庫，沒有隨機步驟。研究源自 vibe-research 的 `conflict-gap-lift`。C010、C015 提供較大的帶根圖及其刪邊論證，C019 給出 18 點構造。驗證所需資料都在本目錄。
