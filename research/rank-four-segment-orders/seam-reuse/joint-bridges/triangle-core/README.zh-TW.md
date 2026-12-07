# 三角形新核心與秩四接縫的換圖檢查

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇標記線補接](../marker-blockers/README.zh-TW.md) · [四環補接與上方接點條件](../four-cycle/README.zh-TW.md)

在保留 `PR`、`QS` 的舊超圖加上新三角形 \(U,V,T\)。\(E,F,G,H\) 各借出一個空位，兩個接到 \(U\)，其餘各接到 \(V,T\)。新增支撐線的度數是 \(4,3,3\)，保留舊線時三條都能留過度二剝除。

**384 種分組都有精確有理實現。** 六種外接分配各有 27 種全部拆分的分組。加入新線可不拆分後，零、一、二、三條不拆分分別有 162、162、54、6 種。全部保留原來的 60 個點，包含私有點，也保留兩條接縫的完整次序和 \(x(RW)=-1/100,\ y(SW)=-1/20\)。全拆例有 73 點、38 線段。

覆蓋時只用整張圖上三條新線的改名。程式檢查整張無分組圖的候選對稱，其他對稱皆與舊分組相衝突。

對一份舊有理圖，\(h=40x+40y-1\) 把 \(O=Y\cap Z\) 與 60 個真點、六個參照點分在兩側。用 \((-x/h,-y/h)\) 換圖，兩軸相對 \(O\) 的符號一起翻轉，兩條完整次序及所有隸屬關係保留。前後都不符合左側正區域。在共用的正區域見證裡，三個真標記的凸包包含 \(O\)，所以這種分離換圖不可行。

這些圖都含舊 \(K_{3,3}\) 細分，屬於 split-planar 範圍之外。這次完整核對指定四個外接點與一個三角形的接法。一般辨識仍待解。 [Dobler 等人第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從本目錄用 Python 3.12 標準函式庫執行。

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[三角形證書](triangle-certificates.json) 收錄 63 組 \(U,V,T\) 的整數直線係數。[結果](results.json) 保存分組覆蓋、兩份原超圖的頂點與線段對照、換圖後的隸屬表，以及凸組合證書。尋找候選時在四個允許區間抽取有理接點和斜率，種子為 2026120681。重跑只用固定的整數係數。在 arm64 macOS、Python 3.12.8 驗證。

從 Repo 根目錄重跑 Lean 4.19.0 和 PDF 編譯。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/triangle-core/TriangleChart.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/triangle-core/paper.tex
~~~

[Lean](TriangleChart.lean) 核對計數及換圖的純量不等式。原超圖的完整隸屬關係由有理數重跑逐一檢查。
