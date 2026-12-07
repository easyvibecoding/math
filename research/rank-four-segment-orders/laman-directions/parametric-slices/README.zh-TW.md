# 秩四接點次序的有限層級與參數切片

[English](README.md) · [論文](paper.pdf) · [精確結果](results.json) · [獨立審閱](REVIEW.md)

只看每條支撐線的兩個區塊，九個固定數值就足以排列所有接點。要由直線交會實現，條件更強。五點完全圖和八面體圖各有一個附有理畫法的分組，即使允許逼近，也不能只用四個相異水平座標。若事先指定固定維度的有理仿射參數族，可用逐步加入秩障礙的方法，判斷族內是否有候選通過幾何條件與嚴格分組。

精確重跑核對 1,020 組靜態分組、兩個反例的全部 900 個相容四層指派。另有唯一可行參數為無理數的例子，以及同一個全序內 256 種雙端分層取值都漏掉一種行列式符號的反例。Lean 核對射影正規化、線性列變換和二次式。一般參數演算法的證明在正文。

## 重跑

存檔結果使用 macOS arm64、Python 3.15.2 與 Lean 4.19.0。在 Repo 根目錄執行下列命令。

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/parametric-slices
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/ParametricSlices.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
