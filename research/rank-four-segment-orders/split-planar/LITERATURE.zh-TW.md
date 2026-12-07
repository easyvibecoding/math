# 秩四線段辨識的文獻核對

2026 年 12 月 6 日，台灣時間。目標版本為秩至多四、每點最多出現在兩條超邊，允許互異線段重疊和交叉，標記點與超邊的隸屬關係要精確。本次未找到等價的一般複雜度分類。

| 來源／版本 | 實際定理與限制 |
| --- | --- |
| Dobler、Kobourov、Mondal、Nöllenburg，arXiv v4（2026-07-26）、DMTCS 28(3)（2026-08-19） | §2 固定 strict、crossing-free、line／segment 三個軸。§4.2 定理 4 是非嚴格線段、秩五、點度數二的 $\exists\mathbb R$ 困難性。定理 6 是點度數二、秩三的禁止子結構判定。§5.2 定理 12 另要求所有超邊節點同在入射圖嵌入的外面，處理無交叉的嚴格版本。§7 仍列本題。 [v4 §7](https://arxiv.org/html/2411.13985v4#S7) · [期刊正式頁](https://dmtcs.episciences.org/en/articles/15876) |
| Cornelsen、Förster、Gupta、Kobourov、Zink，*Hypergraphs as Metro Maps*，arXiv v1（2025-11-27）、SOFSEM 2026（2026-02-13） | §1 引用 Dobler 的 SOFSEM 2025 版並討論指定點序。定理 3.1 的 NP-complete 問題附帶給定的樹支撐和折彎門檻。定理 3.8、0.C.1 對給定仙人掌支撐處理零折彎，§4 對固定平面嵌入及正交網格最小化折彎。這裡的 degree-four 指支撐圖度數。 [原文 §1、§3、§4](https://arxiv.org/html/2511.22508v1) · [會議版](https://link.springer.com/chapter/10.1007/978-3-032-17801-5_38) |
| Schaefer、Cardinal、Miltzow，`∃ℝ` Compendium，arXiv v1（2024-07-25），Springer（2026） | 公開預印的 CG34 定義為線性超圖的直線段表示，並說明度數至多二時這個線性版本總可實現。本題允許超邊共用多點，這正是區塊順序限制的來源。 [預印本 CG34](https://arxiv.org/html/2407.18006v1) · [正式版](https://doi.org/10.1007/978-3-032-10503-5_5) |
| Chalopin、Gonçalves，STOC 2009，以及 Gonçalves，arXiv:2511.20368 v1 | 平面圖以線段的相交來表示鄰接。後者在給定平面三著色時用三種斜率。兩個定理的輸入皆未指定每條線上的兩個接點區塊。 [STOC 書目](https://doi.org/10.1145/1536414.1536500) · [三斜率定理 1](https://arxiv.org/html/2511.20368v1) |
| Gonçalves，*A Planar Linear Hypergraph Whose Edges Cannot be Represented as Straight Line Segments*（2009） | 研究線性超圖與線段接觸，平面線性超圖反例用到屬於三條超邊的點。本題每點度數至多二，且可有未標記的線段交會。 [作者論文列表](https://www.lirmm.fr/~goncalves/pmwiki/) · [Dobler v4 §1、§6](https://arxiv.org/html/2411.13985v4) |
| Bertschinger 等，*The Complexity of Recognizing Geometric Hypergraphs* 期刊版，以及 Firman、Spoerhase，DMTCS 27(2) | 前者對半空間、球、橢球等幾何範圍做辨識。後者用固定方向、較高維的仿射子空間作點覆蓋，超邊對應點。本題在平面由有限直線段表示超邊。 [期刊版](https://igt.centre-mersenne.org/articles/10.5802/igt.9/) · [子空間覆蓋原文](https://dmtcs.episciences.org/articles/11676/download) |
| 此 repo 的兩份相關稿件，均 v2 | 第一份給區塊分離的等價化約、次立方圖可行與 $K_5$ 反例。第二份給五線九接點尖銳反例、至多六線的切分圖平面定理。既有四／六線接合研究只檢查特定構件。 [交點順序化約](https://doi.org/10.5281/zenodo.24766918) · [五／六線結果](https://doi.org/10.5281/zenodo.24854212) |

## 與路徑支撐論文的接合點

把每個指定交點當成支撐圖的一個點。在每條支撐線上先選一個允許的接點順序，再把連續接點連起來，就得到由路徑組成的圖。載體是簡圖，所以兩條路徑至多共用一個點。這正好解釋了 zero-bend 的關聯，也區分出接點順序仍待選擇的步驟。

對連通、至少一條邊的 $n$ 頂點、$m$ 邊載體，路徑支撐圖有 $m$ 個點、$2m-n$ 條邊，因此獨立環數為 $m-n+1$。仙人掌的簡單環各至少有三條邊，且沿割點接合，每個環至少新增兩個點。若這個路徑支撐是仙人掌，便有 $m-n+1\le (m-1)/2$，即 $m\le2n-3$。四正則載體有 $m=2n$，落在這個仙人掌定理的適用範圍之外。 [Cornelsen 等，定理 0.C.1](https://arxiv.org/html/2511.22508v1)

## 查重紀錄

- 用原篇名、arXiv ID、期刊 DOI 與 Dobler／Kobourov／Mondal／Nöllenburg 搜尋，也交叉查 `max-degree-2 rank-4`、`non-strict segment representation`、`block separated segment`、`line-order`、`split incidence` 等變體。arXiv 最新為 v4。OpenAlex 的期刊／預印合併紀錄讀回 0 筆引用，SOFSEM 會議紀錄讀回三筆，分別為同主題期刊版、Compendium 與 Cornelsen 等的路徑支撐論文。Semantic Scholar 的 arXiv 引用查詢也命中 Cornelsen 等，原文實際引用 SOFSEM 版。 [期刊引用索引](https://openalex.org/W4404652599) · [會議引用索引](https://api.openalex.org/works?filter=cites%3AW4407189050) · [引用段落](https://arxiv.org/html/2511.22508v1#S1)
- Hexagon 網域的原題名搜尋找到本 repo 已發表的 CG-Open16 引文，其定理是三維正交表示。對 OpenReview 用站域與公開搜尋端點交叉查，候選是三維重建、圖像鄰域超圖與超平面入射等不同命題。Zenodo 公開標題查詢的兩筆相符項目為上表的自家 v2。 [Hexagon 引用實例](https://hexagonmath.org/2612.00273v1) · [OpenReview 候選實例](https://openreview.net/forum?id=gclG2DvxAT) · [Zenodo 兩筆之一](https://zenodo.org/records/24766918)
- MathFell 公開 JSON 讀到 1,015 筆，逐筆搜作者、文章 ID、DOI、區塊順序及切分平面性等詞，無直接命中。此項只用於發現可能文獻。 [公開索引](https://mathfell.com/claims.json)
