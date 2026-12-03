# 平面正交障礙的誤差下界與環長奇偶性

[English](README.md) · 繁體中文 · [Zenodo v2](https://doi.org/10.5281/zenodo.24766945)

[論文 PDF](paper.pdf) · [TeX 原稿](paper.tex) · [Lean 4](OrthogonalCycleStability.lean) · [有理數檢查器](verify.py)

固定平面雙環圖 \(D_m\) 的最小射線分離度 \(\delta\)。即使所有邊都允許偏離正交，至少有一條邊的內積絕對值達到 \(\delta^3/2500\)。外圈三角形與輻條保持精確正交時，下界提高為 \(\delta^3/4\)。每個固定偶環長都有達到三次方量級的構造。每個固定奇環長的最佳量級是線性，下界可取 \(\delta/(10000m^3)\)。

Lean 4 核驗實三維的兩個三次方下界，包含所有邊都可擾動時的局部修正。複數情形、奇環的線性下界與各環長的構造由論文證明。檢查器用有理數重播 18 個見證，並拒絕改動後偏離精確正交的指定邊。

## 重跑

從專案根目錄執行。需要 Lean 4.19.0、Python 3 與 XeLaTeX。

~~~sh
lake build OrthogonalCycleStability
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-cycle-stability/verify.py | diff -u research/orthogonal-cycle-stability/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~
