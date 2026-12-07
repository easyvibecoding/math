# 秩四線段的三角形消去

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前一輪的遠端弦](../remote-chords/README.zh-TW.md)

在最大度數四的標記載體中，若一個三角形至少有兩個頂點的度數不超過三，就可以先刪掉整個三角形。約化圖的任何泛位置畫法都能補回。原先保留的支撐線和指定接點都固定，補回時可以重選線段重疊處的私有點。對所有合法區塊分組都成立，包含三角形第三條支撐線為四度，以及兩條三度線共用同一條遠端支撐線的情形。保留畫法若是有理數座標，就能有理地補回並還原原本的點與線段隸屬。

做法是用兩個遠端接點連成一條線，再檢查第三條支撐線上兩個舊接點的方向符號。和前一輪要求同時穿過三條指定半線的構造相比，這次能讓一個幾何交會點落在半線外。精確對照中，三條半線確實無法同時穿過，兩種原分組卻都能畫成 45 點、24 線段。

重播驗過六份有理畫法及其約化圖，包含不共用、共用一條、共用兩條遠端支撐線時的兩種次序。獨立用點積判準讀回 9,378 對點與線段。Lean 4 核對不等高的純量弦判準、座標恆等式與指定例的符號，完整幾何分支和回到原超圖的論證在正文。

這個定理可以縮小一般辨識的剩餘實例。刪到只剩不能套用規則的核心時，仍需其他方法判定。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從 Math Repo 根目錄執行。

~~~sh
dir=research/rank-four-segment-orders/cubic-triangles
python3 -B "$dir/replay.py" > /tmp/rank-four-cubic-triangles.json
cmp "$dir/results.json" /tmp/rank-four-cubic-triangles.json
lake env lean -DwarningAsError=true "$dir/CubicTriangles.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[有理座標與完整隸屬](results.json) · [Lean 4 證明](CubicTriangles.lean)
