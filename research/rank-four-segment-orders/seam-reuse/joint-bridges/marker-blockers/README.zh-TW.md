# 直接補接點封不住秩四接縫的右側換邊

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇雙接點構造](../README.zh-TW.md) · [三角形新核心與換圖](../triangle-core/README.zh-TW.md)

加上 `PR`、`QS` 後，八條核心支撐線的接點已滿。其餘八條標記線各只剩一個空位，所以直接新增的接點只能形成配對。**326 種允許的配對都有有理實現。** 程式逐一核對 71 種無法再補的配對，其餘情況可刪去多出的接點得到。所有見證同時保留兩條接縫的完整次序、左側的正側條件，以及 \(x(RW)<0,\ y(SW)<0\)。

針對四條跨接點 `AC、BD、EG、FH` 的阻擋提案，已有 **64 點、32 線段**的原超圖見證，且 \(x(RW)=-1/100,\ y(SW)=-1/20\)。任意新增支撐線若能在保留十六條舊線時逐條以度數至多二剝除，也可反向接回並保留這個換邊。

沿兩組各自定向後，原分組必定給出 \(r<p,\ s<q\)。正側條件和四個組內次序各有精確反例。新的 Lean 引理放寬了兩個左側中心接點的前提。原支撐圖已含 \(K_{3,3}\) 細分，這批圖都在 split-planar 範圍之外。仍缺的是能留在剝除後核心的接法、改動舊關聯的歸約，或其他處理一般辨識問題的方法。 [Dobler 等人第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從本目錄使用 Python 3.12 標準函式庫。

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[配對證書](marker-certificates.json) 保存 71 組標記線係數。[前提反例](guard-certificates.json) 保存各條件的獨立有理對照。[結果](results.json) 含四接點例的完整點座標、線段端點、隸屬表、配對覆蓋和非平面路徑。在 arm64 macOS、Python 3.12.8 核對。

從 Repo 根目錄核對 Lean 4.19.0 並重編 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/marker-blockers/MarkerCoverage.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/marker-blockers/paper.tex
~~~

[Lean 換側引理](../JointBridges.lean) 核對放寬前提後的仿射論證。[Lean 配對枚舉](MarkerCoverage.lean) 核對計數。原超圖的線段隸屬關係以有理數重跑，刪點與剝除後接回的推廣寫在論文裡。
