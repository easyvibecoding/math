# 秩四線段的單邊回插

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [遠端弦與四線消去](../remote-chords/README.zh-TW.md)

## A. 固定輸入與轉接比較

用精確多項式記錄每個點與線段的指定、禁止隸屬，以及點和線段的互異性。專用對照同時包含重疊、未標記交叉和單點線段。五線負控制沿用 `K₅` 刪去 `12` 的原始分組，每條支撐線仍由兩條線段實作，保留私有重疊點。加上從原隸屬推出的正規化不等式，求解器回 `unsat`。已有的幾何證明和 Lean 引理獨立證明無解。正控制只換第 5 線的分組，精確有理解逐項通過。 [五線障礙](../../value-ranked-extensions-2026-12-03/segments/README.zh-TW.md)

新異側輸入把右訊號由 `(3/4,1)` 移到兩條平行基準線之外的 `(-1/4,-1)`。兩個有向面積為 `−1/2,+5/2`。舊轉接公式會使一條載線和輔助線平行。另選中間幾何後，取得 41 點、20 線段的有理延伸，原 12 個點和 6 條線段的兩端都固定。820 個點段配對通過檢查。兩輪中，三個自由求解都達 6.5 秒實際上限，現成有理模型查核為 `sat`。這個案例已證可延伸，任意固定輸入仍待判定。 [前篇比較構件](../seam-reuse/joint-bridges/side-comparison/README.zh-TW.md) · [座標與隸屬](comparison-audit.json) · [求解紀錄](solver-runs.json)

## B. 相鄰三度支撐線

兩條相鄰三度支撐線 `P,Q` 同接 `X`，各自另接 `Y,Z`。只要 `QZ` 的容許區間包含 `XZ`，就只把 `Q` 往 `X` 靠。`PY` 可以在離 `XY` 很遠的區間。此充分條件涵蓋所有局部單點區塊，只用原來的分組。若 `XZ` 有標記且跟 `QZ` 同組，或 `Z` 沒有分組限制，就得到整體辨識的等價刪除規則。

改造後的稜柱族可任意大，同時有三度和四度支撐線，並且三連通、沒有把兩個非單點部分分開的至多三接點切割。滿足上述標記條件的每個分組都可畫。十二線對照中的 `Y` 容許區間是 `b>1/2`，舊角點為 `0`。以同一個保留載體驗了九種局部選法，每份回插都是 44 點、24 條線段。文中也給出另一個遠端恰碰區間端點時的精確符號條件。 [九份精確畫法](insertion-results.json) · [前篇區間判定](../nine-line-cuts/README.zh-TW.md)

Lean 4 核對半線選點、交點恆等式、極端點與符號條件。任意底圖的幾何構造、刪除等價和稜柱族證明在正文。一般秩四辨識複雜度仍待解。 [Lean](OneSidedInsertion.lean) · [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從 Repo 根目錄執行。精確重播只需 Python 3.12 以上。求解器另用 arm64 macOS 上的 Python 3.15 與 Z3 4.15.4。 [固定的 Z3 套件](https://pypi.org/project/z3-solver/4.15.4.0/)

```sh
dir=research/rank-four-segment-orders/one-sided-insertion
python3 -B "$dir/audit_comparison.py" > /tmp/rank4-comparison-audit.json
cmp "$dir/comparison-audit.json" /tmp/rank4-comparison-audit.json
python3 -B "$dir/replay.py" > /tmp/rank4-insertion.json
cmp "$dir/insertion-results.json" /tmp/rank4-insertion.json
# 使用已可匯入 z3-solver==4.15.4.0 的環境
python3 -B "$dir/audit_comparison.py" --solve --timeout-ms 5000 --wall-ms 6500
lake env lean -DwarningAsError=true "$dir/OneSidedInsertion.lean"
lake env lean -DwarningAsError=true research/value-ranked-extensions-2026-12-03/segments/FiveLineObstruction.lean
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```
