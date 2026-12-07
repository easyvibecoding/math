# 只靠秩四超圖強制組內順序

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇雙接點接縫](../nine-line-cuts/joint-ports/README.zh-TW.md) · [接縫重用與比值反例](../seam-reuse/README.zh-TW.md)

五條支撐線、七個指定接點，就能強制第一組裡 \(p_1\) 排在 \(p_2\) 前面。先把目標支撐線的方向選成 \(\{p_1,p_2\}\) 在 \(\{p_3,p_4\}\) 前。三角形證明適用於原超圖的所有合法畫法，支撐線和點可以自由移動。第二組的兩種次序都有精確有理見證，每例含 16 點、9 條線段。

若參與比較的任一接點，其另一條支撐線至多有兩個接點，那條線可以重新插入，讓兩種組內順序都成立。這給出上述五線七接點的下界。將此構件直接疊在前篇的接縫上會讓到達支撐線 \(R\) 有五個接點。若要保留 \(RW\)、\(RS\) 兩個舊接點，獨立強制順序的構件至少得重用其中一個。

## 重跑

從此目錄以 Python 3.12 執行。

~~~sh
set -o pipefail
python3 -B witnesses.py | diff -u results.json -
~~~

[結果](results.json) 收錄原超圖的隸屬表、有理點和線段端點，以及放寬任一三角形分組後可以翻轉第一組的三個見證。也收錄前篇接縫的接點數。使用 arm64 macOS 和 Python 3.12.8 驗證，只用標準函式庫。

從 Repo 根目錄核對 [Lean 4 證明](WithinBlock.lean) 及編譯 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/in-block-orders/WithinBlock.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/in-block-orders/paper.tex
~~~

Lean 核對三角形的仿射推論、重疊區間的獨有點順序，以及開區間內能選在比較點的兩側。原超圖的幾何證明和接點下界寫在論文裡。一般辨識複雜度仍待解。
