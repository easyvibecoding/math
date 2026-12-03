# 十三條必須使用無理座標的射線

[English](README.md) · 繁體中文 · [論文 PDF](paper.pdf) · [Lean 4](PerlesOrthogonality.lean) · [含全域下界的 Zenodo v2](https://doi.org/10.5281/zenodo.24766618)

這張 **13 個頂點、22 條邊**的圖可以用相異的實三維射線忠實實現。只要求圖上的邊正交時，也已經無法以有理座標實現。它至少需要 **4 次實數域擴張**，而且 \(r^4+r^2-1=0\) 的正根生成的數域便足以實現。任刪一點或一條邊，都有忠實的整數座標見證。若只要求指定邊正交，每張真子圖均有有理解。

在二分圖中，這種「有實解而無有理解」的最小規模**恰為 18 點**。上界來自 Perles 的點線排列，下界把 Solymosi 已證的八點有理化定理套到較小的二分部。這個最小值同時適用於邊正交與忠實正交。

13 點構造以一個正定內積把 Perles 排列中的五對點與法向量合併。從合併圖的解可以恢復點與線各自互異的排列，原來的黃金比例方程仍受強制。後續的核心枚舉與延伸定理證明，兩種正交實現定義的全域最小值皆為 13。 [全域下界與重跑](minimum/README.zh-TW.md)

[Solymosi 定理 2](https://arxiv.org/html/2408.09370v1#S2) · [Pak 例 12.3](https://www.math.ucla.edu/~pak/geompol8.pdf#page=112) · [先前的立方格點結果](https://doi.org/10.5281/zenodo.24682260)

## 重跑

在安裝 Lean 4.19.0 與 Mathlib 的 [math 固定版本](https://github.com/easyvibecoding/math/tree/64466c1e5d3bc6b9d5997f00244e57dc8492f707) 根目錄，執行 `lake env lean -DwarningAsError=true <絕對路徑>/PerlesOrthogonality.lean`。在本成果目錄執行 `python3 -B verify.py | diff -u verification.json -`，核對 13 組刪點、22 組刪邊見證和兩張圖的精確座標。可執行 [replay.sh](replay.sh) 一次重跑。

Lean 核驗 Perles 方程，兩圖的實數忠實可實現性、有理數邊正交不可實現性與圖的大小。四次數域下界與二分圖類的全域下界採論文證明，後者引用 Solymosi 的定理。選做的 `merge_screen.py` 只檢查同一 Perles 排列的點線合併策略，涵蓋兩個實數根。
