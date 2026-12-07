# 兩個新接點如何聯合約束秩四接縫

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇接縫](../README.zh-TW.md) · [標記線補接的完整反例](marker-blockers/README.zh-TW.md)

在原十六條支撐線加上 `PR` 和 `QS`。四條相接的支撐線各用一個空位。全部舊接點和舊分組都保留，\(R\) 仍有 \(RY,RW,RS\)。

每張圖可各自取 \(Y:x=0,\ Z:y=0\)。若兩個共享次序滿足 \(y(PY)>y(RY)>0,\ x(QZ)>x(SZ)>0\)，且左側兩點滿足 \(0<x(PX)<x(QX)\)、\(0<y(QX)<y(PX)\)，同加兩個接點就強制

\[
0<-x(RS)<-x(PQ),\qquad x(RW)<0,\qquad y(SW)<0 .
\]

兩個距離各有由斜率表示的精確比值。這個推論允許兩條中心線自由移動，左側座標的不等式是定理明列的前提。

| 新增的接點 | 有理見證 |
| --- | --- |
| 只加 `PR` | 兩條接縫的目標次序都成立，左右中心接點也都在原正側 |
| 只加 `QS` | 同樣保留兩條目標次序和左右中心的正側 |
| 同加 `PR`、`QS` | 保留接縫次序和左側前提，右側 \(x(RW)=-1/100,\ y(SW)=-1/20\)，兩個距離是 \(2/25<9/20\) |
| 同加兩者的獨立見證 | 保留接縫次序，左中心採另一種位置 |

兩個單加例各有 59 點、32 線段，兩個合加例各有 60 點、32 線段。兩個接點合用確實排除所述正側區域。只靠原超圖固定這個區域，或把迫使換側的關係串成歸約，仍是未解的步驟。 [Dobler 等人第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從本目錄以 Python 3.12 標準函式庫執行。

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[結果](results.json) 保存支撐線、有理點、線段端點和完整隸屬表。程式另核對固定各單加例的支撐線時，補上另一個接點會破壞一組分隔。實際重跑環境為 arm64 macOS、Python 3.12.8。

從 Repo 根目錄核對 Lean 4.19.0 和重編 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/paper.tex
~~~

[Lean](JointBridges.lean) 核對從仿射等式和分組推出斜率、比值和換側的論證。手稿交代幾何條件，四份原超圖見證用有理數程式逐點檢查。

原生子代理以明確覆寫 `gpt-6.2-astra` 啟動一次，ID 為 `/root/astra_rank_four_joint_seam`，已完成。它提出換側引理與一份獨立見證。後續推導補上共同軸的比值比較、兩個單加對照，以及保留左側前提的合加見證。
