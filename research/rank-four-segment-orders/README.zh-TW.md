# 秩四線段表示的交點順序化約

[English](README.md) · 繁體中文 · [論文](paper.pdf) · [TeX](paper.tex) · [Zenodo v1](https://doi.org/10.5281/zenodo.24766464)

每條超邊最多四點、每點最多屬於兩條超邊時，強迫共線的線段會排成路徑，而且每端最多有兩個對外接點。判定可以化成最大度數四的圖上，能否在同一條線上把兩組接點分開。

化約後的圖若最大度數至多三，一定能實現。度數四已有反例。在 \(K_5\) 上把五環的兩條邊分成一組、其補圖五環的兩條邊分成另一組，會要求兩個分離的凸五邊形共享五條支撐線，但分離的凸多邊形至多共享四條。完整枚舉 \(K_5\) 的 243 種配對，其中 147 種可實現，96 種不可。一般秩四問題的複雜度仍開放。 [Dobler 等人，第 7 節](https://dmtcs.episciences.org/en/articles/15876/download#page=21)

## 重跑

從此目錄執行：

~~~sh
set -o pipefail
python3 -B five_lines.py | diff -u five-lines.json -
python3 -B verify_subcubic.py | diff -u subcubic.json -
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

第一項枚舉相鄰交換順序並重播有理直線，另有 15 個刪除條件後的陽性對照。第二項檢查 \(K_4\) 全部 256 種限制、三角柱和梯形圖的精確實現，並拒絕竄改的標記。

在 Repo 根目錄以 Lean 4.19.0 執行 `lake env lean -DwarningAsError=true research/rank-four-segment-orders/CommonSupports.lean`。Lean 核對兩個在水平方向上分離的集合至多共有四條支撐線。共線路徑化約、一般位置擾動及最大度數三的實現是手寫證明。
