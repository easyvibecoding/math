# 寬度三 ReLU 的零點計數

[English](README.md) · 繁體中文 · [Zenodo v2](https://doi.org/10.5281/zenodo.24766957) · [整合論文](../narrow-relu-verification/README.zh-TW.md)

在**整個**輸入區間 [0,1] 上，精確計算單輸入、隱藏寬度至多三的 ReLU 網路有幾個孤立零點，是 #P-complete。所有權重與偏置，連同仿射輸出，都只需 `{-1, 0, 1, 2}`。歸約產生的每個零點都孤立，並與 Subset Sum 的索引子集合解一一對應。可解時網路輸出能達到零，無解時在整個區間恆輸出一。

折疊函數的兩條反向分支都留在 [1/3,2/3]。從終點 1/2 反向讀取，反向每選一步就決定一個位元，每串位元恰有一個起點。第三格暫存加總，二進位倍增可用固定係數裝入任意大小的權重與目標。

[論文 PDF](paper.pdf) · [TeX 原稿](paper.tex) · [Lean 4](WidthThreeFixedAlphabet.lean) · [精確重播資料](verification.json)

同一網路也能連到連續機率。若 $n$ 項中有 $S$ 個子集合命中目標，均勻選取輸入後，輸出至多 $1/2$ 的機率恰為 $S/(8\cdot4^n)$。比較這個機率是否超過輸入提供的有理門檻，是 PP-hard。

AFTD 先前已有整段區間的寬度三判定歸約。Bournez 等人證明的是離散輸入的計數困難，原文將延伸到實數區間列為開放問題。這裡計的是孤立實零點，亦涵蓋已知零集合有限的輸入模型。零點集合的測度與指定編碼上的多數判定各有獨立定義。[Bournez 等人，2026](https://arxiv.org/html/2610.06092v1#S6) · [AFTD OP-75](https://rainwangphy.github.io/aftd-platform/blog/2026-11-16-op-75/)

## 重跑

在這個目錄執行下列指令。精確區間切分重播 82 個案例的次水平集測度，找出全部 105 個零點，並確認 29 個無解網路全域恆等於一。正負案例各有一例使用 501 位元的權重。

```sh
python3 -B fixed_alphabet.py | diff -u verification.json -
python3 -B fixed_alphabet.py --emit 1 1 1
xelatex -halt-on-error paper.tex
xelatex -halt-on-error paper.tex
```

在已下載 Mathlib 快取的 Lean 4.19 專案中，執行 `lake env lean -DwarningAsError=true /path/to/WidthThreeFixedAlphabet.lean`。Lean 核驗寬度三的逐層語義、固定係數集合、唯一字串對應、無解時輸出恆一及次水平區間互斥。來源歸約、區間長度與多項式位元成本見論文。Python 對生成後的矩陣陣列做獨立的有限精確重播。
