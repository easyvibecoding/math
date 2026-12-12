# 完全二分圖的列覆蓋與適應列表著色

[English](README.md) · 繁體中文 · [預印本](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean](RowCovers.lean) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119666)

Chia Chuan Hsu · 2026 年 12 月 12 日 · 第 1 版

**完全二分圖 $K_{4,n}$ 第一次能讓三色適應列表著色無解，恰好需要 19 個右側頂點。** 每條邊都有指定顏色。只有兩端選色都和邊色相同，這條邊才會發生衝突。論文第 3 頁列出 19 個右側頂點的完整構造，左側 81 種選法都會讓至少一個右側頂點無色可選。

從 $n=4$ 開始，普通與適應列表著色數在 $n\le18$ 時都是 3，在 $19\le n\le255$ 時都是 4，從 $n=256$ 起都是 5。這更正了 [Casselgren 與 Eriksson 的 arXiv:2509.13913v1 第 3.3 推論](https://arxiv.org/pdf/2509.13913v1#page=8)中 $n=19,20$ 的普通與適應列表數值。[Hoffman、Johnson 與 Wantland 第 252 頁](https://ajc.maths.uq.edu.au/pdf/13/ocr-ajc-v13-p247.pdf#page=6)已記載 $n=19$ 時的普通列表數值。

## 證明範圍

* **定理 1** 證明左側有 $q+1$ 個頂點、每張列表有 $q\ge2$ 色時，兩個模型最早出現無解的右側頂點數都是 $q^q-(q-1)^q$。證明替星狀相交的列表指定邊色，再分星形、三角形兩種情況，重新證明普通列表的既有下界。
* **定理 3、4** 考慮左側有 $q+r$ 個頂點的情況。令 $A_r(q)$、$N_r(q)$ 分別表示適應列表和單衝突著色首次可能無解的右側頂點數。當 $q\to\infty$ 且 $1\le r=o(\sqrt q)$ 時，得到 $A_r(q)\le(1+o(1))(1-e^{-1})^r q^q$ 及 $N_r(q)\sim 2^{-r}q^q$。前者只給出上界。後者用成對的座標線覆蓋有限網格，允許多個十字共用中心。
* **相關結果** 在 $q=3,r=1$ 時，一般十字構造需要 18 列。[另一篇的 17 列證書](../k4n-single-conflict/README.zh-TW.md)達到單衝突模型的最小值。本篇的 19 列適應構造中，有相鄰列表共用兩色。[分離列表問題](../separated-list-thresholds/README.zh-TW.md)另有門檻。

## 驗證方式

[RowCovers.lean](RowCovers.lean) 核對 19 個右側頂點的三色列表反例。在 `RowCovers` 命名空間中，`list_sizes` 與 `cover` 核對列表大小及全部左側選法，`not_adaptable_19` 與 `not_choosable_19` 分別否定兩個模型的普遍保證。另有 `adaptable_threshold` 和 `choosable_threshold`，對所有自然數 $n$ 證明 $K_{4,n}$ 的兩種三色列表保證都恰好在 $n\le18$ 時成立。一般 $q$ 與漸近結果採書面證明。

[reproduce.py](reproduce.py) 逐邊檢查全部 81 種左側選法，並把列參數與 Lean 建構式比對。[原始輸出](output.txt)中有 75 種選法被擋一次，6 種被擋兩次。程式另檢查 4 組星形乘積，以及 6 組小型質數域十字覆蓋的所有陪集。檢查過程未使用隨機輸入，驗證範圍限於列出的有限構造。

請從儲存庫根目錄執行下列命令。Ubuntu 24.04 和 macOS 使用相同入口，需要 Lake 指定的 Lean 4.19.0、Python 3.10 以上與 XeLaTeX。Windows 可使用 WSL 2 的 Ubuntu。

```
lake build RowCovers
bash scripts/build-papers.sh /tmp/rowcovers-papers research/bipartite-row-covers/paper.tex
cd research/bipartite-row-covers
python3 -B reproduce.py | diff -u output.txt -
```

本次使用 Apple M2、macOS 27.2.1 與 Python 3.15.2 重跑。OpenAI Codex（GPT-6）協助推導、查閱文獻、證明、程式、撰稿與審閱。
