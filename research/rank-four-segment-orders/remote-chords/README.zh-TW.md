# 秩四線段的遠端弦與四線消去

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇單邊回插](../one-sided-insertion/README.zh-TW.md)

## 固定底圖

兩條新線在共用線 `X` 上的接點是 `a,d`。連起遠端 `PY,QZ` 的弦交 `X` 於 `r`。知道 `r` 和兩線交點的高度後，就能用同一個位移控制 `a,d`。只需檢查原本分組，容許共用線的兩個區塊反向。每組區塊方向至多 24 組二變數嚴格線性系統。重播和前篇區間求解器比對了 1,920 組有理案例與 36 組刻意選出的臨界案例。

十二線反例讓兩個遠端都越過原三角形的角點。兩條新線若都把共同接點指定為單點區塊，固定畫法便無法回插。原隸屬與分組都保留時，只移動 `W`，使 `XW` 從 `1/2` 到 `−2`，就得到同一超圖的有理畫法。在該凍結背景下，若 `XW` 留在下方區塊，修復的確切門檻是 `XW<−1`。

## 可自由重建底圖

若四條支撐線的鄰接表是 `P:{X,Y,Q}`、`Q:{X,Z,P}`、`X:{P,Q,Z,W}`、`W:{X,C,F}`，就能一次刪除並重建 `P,Q,X,W`。先在 `Y,Z` 的容許半線上選遠點畫出 `X`。`WC,WF` 會落在 `X` 同一側，所以即使 `WX` 必須是單點區塊，`W` 也接得上。再用單邊回插補回 `P,Q`。這個規則涵蓋前一輪改造稜柱族的全部分組。十二線精確例同時驗了 `P,Q` 的共用線接點都為單點、`WX` 為單點，以及 `C,F` 的容許區間都避開未標記的舊交點。

若 `W` 保留且兩端都能接，只需刪三條線。若 `W` 指定只能接一端，三條半線的線性測試可以精確判定固定底圖上的這條路。已留下一個三條支撐線互異、不平行、不共點的失敗例。[後續三角形消去](../cubic-triangles/README.zh-TW.md) 繞過這項限制，對任意保留畫法都能補回三角形。一般秩四、點度二辨識仍待解。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從 Math Repo 根目錄執行。Python 3.12 以上即可重播。Lean 4.19.0 核對弦恆等式、固定底圖障礙與遠移後的同側符號。原超圖的刪除等價和幾何重建證明見 PDF。

```sh
dir=research/rank-four-segment-orders/remote-chords
python3 -B "$dir/replay.py" > /tmp/rank-four-remote-chords.json
cmp "$dir/results.json" /tmp/rank-four-remote-chords.json
lake env lean -DwarningAsError=true "$dir/RemoteChords.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[精確資料](results.json) · [Lean 4 證明](RemoteChords.lean)
