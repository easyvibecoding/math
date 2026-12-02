# 三維複數投影的強滿足性

[English](README.md) · [論文](paper.pdf) · [Lean 4](QutritSatisfiability.lean) · [精確重跑結果](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24746047)

只用一個三能階量子系統的相容測試，能否編碼一般實數多項式的可行性？在 $\mathbb C^3$ 的投影偏布林代數中，判斷一個公式能否在每步運算都有定義的情況下求值為恆等投影 $I$，是 $\exists\mathbb R$ 完全。困難度歸約只使用 $\neg p\vee\neg q$ 和 $p\vee q\vee r$ 兩種子句。

一組含 117 個變數的正交基底約束，能強制指定投影為秩一。證明在同一個正交補空間內追蹤四步，利用每步的秩都不下降。在正規化射影座標中，Hermitian 正交邊給出的 $\bar y z=-1$，與一般乘法給出的 $yz=-1$ 合用，強制 $y$ 為實數。

## 驗證

Lean 4 核對了約束端點的子空間交集為零、四步秩上界、秩一強制，以及 Hermitian 標量等式。論文給出見證如何延伸、射影算術如何構造，以及完整的複雜度證明。獨立審查核對了歸約的兩個方向。Python 使用整數和有理數精確算術，重跑一個只驗秩會誤收的例子、49 組有理複數加法與乘法，以及允許複數平方根時能繞過範圍限制的兩個實數輸入。

從 repo 根目錄執行。需 Lean 4.19.0 與 Python 3.10 以上。

```sh
lake build QutritSatisfiability
python3 -B research/qutrit-satisfiability/check.py | diff -u research/qutrit-satisfiability/results.json -
```

編譯器接受帶有變數數量和明列子句的 JSON，變數從 0 開始編號。以下算例的實數解為 $x_0=1$、$x_1=2$。

```json
{"variables":2,"clauses":[["one",0],["add",0,0,1],["inv",0,0]]}
```

將上例存為 `instance.json` 後，可輸出對應的投影公式。

```sh
python3 -B research/qutrit-satisfiability/compile.py instance.json > formula.json
```

`negative_pairs` 中每組是 $\neg p\vee\neg q$，`positive_triples` 中每組是 $p\vee q\vee r$。整份公式將這些子句合取。重跑程式核對輸出結構和小型算例。
