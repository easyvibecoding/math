# 秩四線段的雙接點聯合順序

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇區間接回](../README.zh-TW.md)

[後續只靠隸屬關係強制組內順序](../../in-block-orders/README.zh-TW.md)

兩個私有三角形共用兩條支撐線時，把兩個接點的位置保留成同一個關係，就能精確判定兩條共享線上的順序能否同時滿足。在固定底圖下，判定只需有理數的一次或二次式。可行時可生成有理線段，檢查原本全部點線段關聯。

16 線的確切例證中，兩條共享線的順序各自可滿足，但固定其餘完整標記次序時，兩者不能同時成立。只要求原本的分組時，同一個固定底圖有完整見證。每份原超圖見證有 58 點、32 線段。

一條路徑每次只共用一條支撐線時，每個接縫最多攜帶兩個有理門檻。可以任意延長的環族則能強迫數值沿整環嚴格下降，因而無法閉合。反轉任一接縫的順序後，同一固定底圖可作出精確線段見證。這些結論限於所述固定底圖與指定順序。一般複雜度仍待解。

## 重跑

從此目錄以 Python 3.12 執行。

~~~sh
set -o pipefail
python3 -B marked_fixture.py | diff -u fixture.json -
python3 -B replay.py | diff -u results.json -
~~~

[固定雙接點例證](fixture.json) 收錄完整座標與關聯。[重跑結果](results.json) 收錄 35 線的實際路徑、至 64 個區間構件的精確有理見證、通用反推的分母成長、環族反轉一處後的精確檢查。使用 arm64 macOS 和 Python 3.12.8 驗證，只用標準函式庫。

從 Repo 根目錄核對 [Lean 4 證明](JointPorts.lean) 和 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/joint-ports/JointPorts.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/nine-line-cuts/joint-ports/paper.tex
~~~

Lean 核對比較式、門檻傳遞、比值不等式和整環不可能嚴格下降的引理。分式區間消去及幾何構造寫在論文裡，Python 重跑精確座標與原超圖關聯。
