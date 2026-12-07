# 秩四線段次序的區塊閉跡分離

[English](README.md) · [論文](paper.pdf) · [獨立審閱](REVIEW.md) · [兩環對照](results.json) · [多環對照](many-cycles-results.json) · [雙私有側對照](two-private-results.json)

每條支撐線都有兩組各兩個接點時，只要區塊出現圖至少有三個環，且每個兩側各至少兩條支撐線的割都有至少六個接點，就一定能畫成有理座標的忠實非嚴格線段表示。區塊環可以重訪同一條支撐線。對恰有兩條三度線的載體，對應條件是每個這類割至少五個接點、至少兩個閉區塊環。

依區塊環的交互關係，可分兩組佈置或合用三條方向方程的線性相依。星形交互會用到加權子路徑判準、可逆縮減和四重邊的有理構造。同一六割條件下，若兩環各有至少兩條只在自身出現的支撐線，就一定能畫。只要其中一環至少有兩條私有線且通過次序判準，也足以畫出來。稿內保留跨兩接點割的三環反例，以及一側只有一條私有線的高割反例。

三支重跑程式共檢查 24 個有理畫法中的 63,284 組點段關聯，另核對兩個陰例。Lean 核對距離恆等式、區間與加權跨越不等式、末端次序、兩條參照線的插值和五割奇偶性。無界圖論、秩提升與幾何擾動使用書面證明。一般辨識問題仍未分類。

## 重跑

存檔使用 macOS arm64、Python 3.15.2、Lean 4.19.0。由 Repo 根目錄執行下列命令。

~~~sh
dir=research/rank-four-segment-orders/laman-directions/two-closed-separation
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/two-closed.json"
cmp "$dir/results.json" "$out/two-closed.json"
python3 -B "$dir/many_cycles_replay.py" > "$out/many-closed.json"
cmp "$dir/many-cycles-results.json" "$out/many-closed.json"
python3 -B "$dir/two_private_replay.py" > "$out/two-private.json"
cmp "$dir/two-private-results.json" "$out/two-private.json"
lake env lean -DwarningAsError=true "$dir/TwoClosed.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

[Dobler 等人原問題，第 7 節](https://arxiv.org/html/2411.13985v4#S7)
