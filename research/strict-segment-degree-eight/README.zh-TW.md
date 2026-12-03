# 最大度 8 的嚴格線段表示

[English](README.md) · 繁體中文 · [Zenodo v2](https://doi.org/10.5281/zenodo.24766820)

每條超邊畫成一條線段，指定的頂點必須且只能落在包含它們的線段上。任兩條線段最多共一點，交點可以是未標記的點。即使每條超邊都恰有三個頂點、每個頂點最多屬於八條超邊，判定是否存在這種表示仍是 \(\exists\mathbb R\)-complete。 [論文 PDF](paper.pdf) · [TeX 原始碼](paper.tex)

歸約保留 Dobler 等人用來固定交點順序的線段，改用一串輔助點對迫使交點共線。正式版 Theorem 5 寫最大度 16，前一句寫 12。六條直線的精確測例中，原歸約的最大度為 16，新構造為 8。 [正式版第 10 頁](https://dmtcs.episciences.org/en/articles/15876/download#page=10)

| 六線測例 | 頂點 | 超邊 | 最大度 |
| --- | ---: | ---: | ---: |
| 原論文的連續三元組 | 123 | 168 | 16 |
| 輔助點對 | 543 | 648 | 8 |
| 輔助點對，每條超邊恰有三點 | 567 | 648 | 8 |

## 重跑

在此目錄用 Python 3 重算有理交點、傳遞錨點的共線條件，再逐頂點計算度數。

```sh
python3 -B strict_segment_degree.py | diff -u expected.json -
```

在已備有 Lean 4.19.0 和固定 Mathlib 依賴的 `math` 專案執行第二條檢查。`$ARTIFACT` 指向此目錄的絕對路徑。

```sh
lake env lean -DwarningAsError=true "$ARTIFACT/StrictSegmentDegree.lean"
```

Lean 核對 Pappus 八條超邊的關聯表、兩種度數界、假設錨點三點共線下的輔助點對傳遞，以及兩條平行基線的六個插值恆等式。有限避讓與完整複雜度歸約由書面證明處理。 [Lean 原始碼](StrictSegmentDegree.lean)

執行兩次 `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` 可重建 PDF。
