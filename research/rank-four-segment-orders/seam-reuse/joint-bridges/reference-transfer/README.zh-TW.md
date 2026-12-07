# 秩四線段的換基準線傳遞

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇同側／異側接合](../side-transmission/README.zh-TW.md) · [分開基準線的側別比較與成環](../side-comparison/README.zh-TW.md)

舊開放構件只有 `D、V、W` 各剩一個隸屬名額，`Z` 的四個接點已滿。可直接用 `D、W` 加一條新基準線並保留舊圖。舊小截距分支的兩份有理畫法，卻讓 `V、AZ` 相對新線一次同側、一次異側。舊大截距分支則一律同側。`AZ` 已用滿點度，無法作為第二個自由訊號。若刪除舊接縫 `U` 騰出位置，同側與異側都變得可行，原來強制的關係即告消失。

## 可重複的單路端口

兩條基準線各自朝「樞紐區塊到載線接點區塊」定向。載線的兩個基準線接點在同一區塊，兩個訊號在另一區塊。對任何合法畫法，沿載線交接前後的有向半側符號相同。任一合法輸入都能延伸，保留舊標記座標，必要時可縮短輸入端口自己的兩條線段至其原始點集的凸包。每次增加 8 點、4 條線段，輸出仍有同型端口。從舊 `DW` 起連接兩次，重查了最高至 35 點、18 條線段的隸屬，兩次都保留原線段端點。

## 雙路與共用基準線

兩路從一條共用基準線出發，經各自的中間基準線，再進入一條新的共用基準線。對所有合法畫法，原本同側的輸出仍同側，原本異側的仍異側。兩種模式各有兩層、34 點、16 條線段的有理見證。出端若保留兩條各自定向的基準線，可以重複延伸；兩種模式也各核對了兩輪分線接合。合併成同一條基準線時，四個接點已滿，這個共用接口無法原樣再接。

另外有一個精確反例：兩個可用的輸入端口落在平行線上，兩個訊號都在中間。固定原圖時，兩路無法進入同一條新基準線，即使可自由挑選新的重疊點。[Dobler 等人的一般辨識問題](https://arxiv.org/html/2411.13985v4#S7) 仍未解。

## 本機重跑

在 Repo 根目錄執行。

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/reference-transfer
python3 -B "$dir/replay.py" > /tmp/rank-four-reference-transfer.json
cmp "$dir/results.json" /tmp/rank-four-reference-transfer.json
lake env lean -DwarningAsError=true "$dir/ReferenceTransfer.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[精確結果](results.json)列出每個接點、私有重疊點、線段端點與完整隸屬，並記錄前後有向面積及所有可接端口。[Lean](ReferenceTransfer.lean) 核對符號傳遞、兩路組合、舊端口計算及平行端口的匯合障礙。幾何延伸和所有畫法的適用條件見正文。
