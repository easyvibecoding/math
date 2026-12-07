# 秩四線段次序的剛性核分解

[English](README.md) · [論文](paper.pdf) · [精確結果](results.json) · [獨立審閱](REVIEW.md)

把有共用支撐線的 Laman 迴路合在一起，直到得到互不相交的核。整張載體能畫，當且僅當每個核的誘導分組能畫。核能用多項式時間找出，給定各核的有理畫法後，合併所需的時間和位元也都是多項式。\((2,2)\) 稀疏時，每個核只含一個 Laman 迴路。

精確重跑涵蓋分開的迴路、相互重疊的稠密核，以及原始端口側別無法合併的四正則商圖。有理剪切只改變一個端口的側別，足以接回該測例。五個對照最大 36 條支撐線，核對 15,756 組實際點段關聯。Lean 核對接點預算、權重不等式及剪切恆等式，完整分解證明見正文。

[剛性迴路構造](../circuit-construction/README.zh-TW.md)證明所有單一迴路群集的合法分組皆可實現。

## 重跑

存檔結果使用 macOS arm64、Python 3.15.2 與 Lean 4.19.0。在 Repo 根目錄執行下列命令。

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/rigidity-clusters
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/RigidityClusters.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
