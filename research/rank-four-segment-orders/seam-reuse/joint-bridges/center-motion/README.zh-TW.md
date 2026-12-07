# 秩四線段的中心聯動與不連通實現空間

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇四環補接](../four-cycle/README.zh-TW.md) · [同側與異側構件接合](../side-transmission/README.zh-TW.md)

兩份舊見證的原超圖隸屬完全相同，兩軸、`Z` 的兩條線段及九個點的座標也相同，但 `y(QX)` 一正一負。即使讓外圍支撐線一起移動，也沒有保持原隸屬的連續路徑能把兩份見證接起來。原因是 `Q、S、Z` 和 `G、H、Z` 的兩個接觸三角形分別使 `QX`、`GH` 永遠離開支撐線 `Z`。兩點在 `Z` 的同側或異側沿路不變，整張圖的仿射反射也不影響這個關係。沿用前輪的覆蓋證書，這給出 256 種四環分法各自的實現空間不連通。

另一方面，四個新端口各自作單點區塊的實例，有一條連續路徑可以跨過中央高低次序。同步移動 `P、Q、R、S、X`，以其餘支撐線固定作為本次構造條件。`t=20/21` 時兩個中央接點恰在同一高度 `5/7`，之後 `PX` 比 `QX` 低。兩個上方接點仍為正，`x(PX)<x(QX)`、`y(QX)>0` 也都保持。`RW` 從 `x=-1/100` 移到 `x=-23/4500`。全段保留原 76 點、40 線段的隸屬和各線原有的完整點次序。

固定舊 `A、B、P、Q` 時，單動 `X` 到水平會碰到互相矛盾的高度界。固定 `RW` 的旋轉也會得到 `x(PR)=-9/460`，破壞 `P` 上的分組。這條路徑保留外圍 `A、B`，並讓 `P、Q` 和 `X` 一起移動。

## 本機重跑

在 Repo 根目錄執行。

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/center-motion
python3 -B "$dir/replay.py" > /tmp/rank-four-center-motion-results.json
cmp "$dir/results.json" /tmp/rank-four-center-motion-results.json
lake env lean -DwarningAsError=true "$dir/CenterMotion.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[重跑輸出](results.json)附等號點及新終點的完整有理座標和線段表。Bernstein 有理係數證書涵蓋 `[0,1]` 內每個實數參數，包括全部 2,888 項禁止隸屬。256 種不連通結論沿用前輪完整覆蓋，本輪只重核兩份舊代表例。[Lean](CenterMotion.lean) 核對接觸三角形、同側不變量、固定鄰線的障礙與高度公式。越界路徑只證此一指定分法，構件的切分關聯圖非平面。[Dobler 等人的一般辨識問題](https://arxiv.org/html/2411.13985v4#S7) 仍未解。本機核對環境是 macOS arm64、Python 3.12.8 和 Lean 4.19.0。
