# 四接點切割與重複接收線

[English](README.md) · 繁體中文 · [本機 PDF](paper.pdf) · [TeX](paper.tex) · [前一份四接點接合結果](../README.zh-TW.md)

四個跨切割接點現在允許同一條接收線接兩個點。若兩點分處相反遠端，原點在接點凸包的閉包內。即使舊點位於凸包外，仍可在正分母的共同仿射圖中接合。

切割兩側各用三條接收線，接點數為 \(2,1,1\)。若兩側的重複線都可讓兩點一起選遠端，或兩側各有一個單接點可獨立換端，可實現性就由兩側各自決定。對邊若是四接點匹配，重複側只須有一個可獨立換端的單接點。

精確正例將舊點位於接點凸包外的邊界配置接合。負對照在兩側舊畫法固定時，兩邊可能的點類型完全不交；改動舊畫法後，同一原超圖有有理實現。兩份實現共核對 528 個點段隸屬。

## 重跑

從 Math Repo 根目錄執行：

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/repeated-rays
python3 -B "$dir/replay.py" > /tmp/rank-four-repeated-rays.json
cmp "$dir/results.json" /tmp/rank-four-repeated-rays.json
lake env lean -DwarningAsError=true "$dir/RepeatedRays.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[精確結果](results.json) 保存類型檢查與正負對照。[Lean 4](RepeatedRays.lean) 核對換端後的類型聯集和原點分母。射線分類與接合是書面證明。一般辨識複雜度仍開放。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)
