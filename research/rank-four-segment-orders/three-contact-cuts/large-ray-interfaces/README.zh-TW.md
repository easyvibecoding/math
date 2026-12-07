# 固定接收端的六接點接合障礙

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [接點切割](../README.zh-TW.md)

將六條接收線及每條線的兩個舊接點固定。加入三條構成三角形的支撐線，每條分別接兩條接收線。六個接點一起無法實現，任刪一個便有同一接收端的有理接合。斜率與截距的證明涵蓋三條新線的所有選擇。接收端也能移動時，原超圖有一份精確有理實現。

精確射線若能用在源端原點與所有源點上同號的射影分母配對，重新選源點到原點的距離後，單一仿射映射就能完成配對，也保留同射線的相對順序。交會若是橫截的，夠遠的平移可把這個配對移植到實際接收線。給定有理方向及嚴格距離順序，精確射線的判定只需六個實數未知量，可在多項式時間判定。

[精確重播](results.json) 核對六個刪除、全可移動的對照與 10,530 項點與線段隸屬。[Lean 4](LargeRayInterfaces.lean) 核對射線重參數化、方向錐矛盾、斜率與交點高度的純量推導。手稿證明完整的固定接收端命題。原始一般辨識問題仍未分類。 [Dobler 等人第 7 節](https://arxiv.org/html/2411.13985v4#S7)

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/large-ray-interfaces
python3 -B "$dir/replay.py" > /tmp/rank-four-large-ray-interfaces.json
cmp "$dir/results.json" /tmp/rank-four-large-ray-interfaces.json
lake env lean -DwarningAsError=true "$dir/LargeRayInterfaces.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~
