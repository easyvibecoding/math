# 秩四線段次序中的兩條重訪線

[English](README.md) · [論文](paper.pdf) · [精確對照](results.json) · [獨立審閱](REVIEW.md)

四正則載體的兩個區塊環若各有一條在自身環內出現兩次的支撐線，至少五條共用支撐線時一律有有理畫法。恰四條共用線的四個標準標號配置中，一個可畫，三個有精確的 Grassmann–Plücker 符號反駁。

證明先縮去能補回的支撐線；在無法再縮時，將配置拆成四線部件、兩點短路和它們對應的三角形中點。根據這些點的比較座標，在其間的開區間放置四線部件。這項分類無須假設最小割。

重跑核對至多九條共用線的 120 個終端配置、22 個五共用線基底及六共用線緊接構件的四個端點分組。正例共核對 47,944 組點段關聯。Lean 驗證四線部件的六項比較與兩種外端調整；終端分解及幾何還原使用書面證明。

從 Repo 根目錄執行

~~~sh
dir=research/rank-four-segment-orders/laman-directions/single-private-pair
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/SinglePrivatePair.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
