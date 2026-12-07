# 秩四線段的同側／異側構件接合

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇接觸三角形與連續變形](../center-motion/README.zh-TW.md) · [換基準線傳遞](../reference-transfer/README.zh-TW.md)

異側構件在每一份合法畫法中都強制 `U、V` 分居 `Z` 兩側。同側構件把 `W` 加進 `A` 上含 `U` 的原線段，把 `D` 加進 `Z` 上含 `CZ` 的原線段。六條對應超邊依標記合併。每份異側構件的畫法都可以直接添這兩點，保留原來的點與線段。接合後共 17 點、8 條線段，秩為四、點度至多二，且 `U、W` 必在同一側。

還可以問能否新增一條 `{D,V,W}` 線段。把基準三角形規範成 `Z:y=0`、`A:x+y=1`、`C:x=0`，令 `TZ=(a,0)`、`CT=(0,b)`。保持舊接點與支撐線、允許重選重疊點時，恰在 `0<b<a<1` 的分支可接。新錨點須滿足 `x(V)+y(V)<x(D)<a`，再避開有限個碰撞位置。另一個分支 `1<a<b` 仍可做第一次接合。

封環時只在 `B` 新增兩條線段。兩條共享一對私有點，獨有的區塊分別為 `{D}` 與 `{V,W}`。因此 `V、W` 必須同側，與前面兩條傳遞規則矛盾。封環後有 19 點、10 條線段，秩為四，各點度都為二，所有合法畫法都被排除。這個封環例經重新標號就是既有的五線障礙，切分關聯圖含 `K₃,₃` 細分。基準線已用滿四個接點，[秩四、點度二的一般辨識問題](https://arxiv.org/html/2411.13985v4#S7) 仍未解。

## 本機重跑

在 Repo 根目錄執行。

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/side-transmission
python3 -B "$dir/replay.py" > /tmp/rank-four-side-transmission.json
cmp "$dir/results.json" /tmp/rank-four-side-transmission.json
lake env lean -DwarningAsError=true "$dir/SideTransmission.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[精確證書](results.json)包含兩個開放分支、同側構件、小分支的共線接合，以及兩個同側構件接合的有理畫法。封環後分別移除三個指定隸屬之一，也各有一份有理畫法。也附封環超圖隸屬表和切分圖證書。[Lean](SideTransmission.lean) 核對異側推論、兩個截距分支、共線接合條件與封環矛盾。從任意合法線段畫法到這些座標條件的推導在正文。
