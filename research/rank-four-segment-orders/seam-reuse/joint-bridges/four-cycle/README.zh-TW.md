# 秩四線段的四環補接與上方接點條件

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇三角形補接](../triangle-core/README.zh-TW.md) · [中心聯動與不連通實現空間](../center-motion/README.zh-TW.md)

保留 `PR、QS`，把舊線 `E、G、F、H` 依序接到新四環 `I、J、K、L`。新線各有三個指定接點，舊端口各加到四個。每條新線有三種單點拆分，也可以不拆。五種舊底圖各驗過全部 256 種有標號分法，共 1,280 份有理實現。若有 `k` 條新線不拆，原超圖有 `76−2k` 點、`40−k` 條線段，秩為四，每點恰屬兩條線段。重跑程式逐一核對每個點和每條線段的指定隸屬關係。

| 舊底圖 | 各種四環分法共有的結果 |
| --- | --- |
| 左側正區域，中央接點順序成立 | `x(PQ) < x(RS) < 0`，右側兩個座標都為負，四環擋不住換側。 |
| 只有 `Y` 上的下方接點為負 | 上述換側結論仍成立。 |
| 只有 `Z` 上的下方接點為負 | 上述換側結論仍成立。 |
| `y(QX) < 0` | 兩軸的完整標記次序相同，仍可畫出 `y(SW) > 0`。 |
| 中央條件採較弱版，且 `y(RY) < 0` | 兩個上方接點為正，仍可畫出 `x(RS) > 0` 與 `x(RW) > 0`。兩種放寬不能同時使用。 |

[Lean 條件定理](../JointBridges.lean) 證明，只要兩個上方接點為正、中央接點順序成立，就可以省去對兩個下方接點的正號要求。隸屬分組保證真接點彼此的順序。比較接點與未標記交點的正負仍需要額外前提。[固定接點旋轉的 Lean 核對](FourCycle.lean) 和精確重跑也驗出，兩個旋轉都可能讓某個接點落到分組的錯側。本批構件的切分關聯圖非平面。[Dobler 等人的一般辨識問題](https://arxiv.org/html/2411.13985v4#S7) 仍未解。

## 本機重跑

在 Repo 根目錄，使用 Python 3 和 Repo 指定的 Lean 工具鏈。

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/four-cycle
python3 -B "$dir/replay.py" > /tmp/rank-four-cycle-results.json
cmp "$dir/results.json" /tmp/rank-four-cycle-results.json
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
lake env lean -DwarningAsError=true "$dir/FourCycle.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[有理支撐線係數](cycle-certificates.json)、[新增底圖](weak-center-base.json)及[原始輸出](results.json)可重建全部 1,280 份見證。輸出逐點列出五份全拆分、一份新線皆不拆的代表性實例。Lean 涵蓋分法計數、條件式仿射定理、合併兩種放寬的反例和旋轉算式。原超圖的點線段隸屬由有理數程式檢查。
