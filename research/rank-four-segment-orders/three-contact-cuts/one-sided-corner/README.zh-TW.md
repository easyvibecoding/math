# 四接點割的單側虛擬交點

[English](README.md) · [論文](paper.pdf) · [獨立審閱](REVIEW.md) · [精確對照](results.json)

若割上的四個接點在兩側各自落在四條不同支撐線，那麼只要一側能按原分組補出一個虛擬交點，另一側有合法的限制畫法，就能接回。射影變換用同號分母保留舊線段上的次序，把兩個新接點放到虛擬角附近，另外兩個放在選定的接收位置。符合兩個待接分組的既有交點也可以使用。

組合上的一種充分條件是：一側有兩條區塊路徑，兩個不同路徑的待接端點之間沒有舊接點，另一側的限制是 \((2,2)\) 稀疏。一般辨識仍待解。

重跑在四個有理畫法中核對 11,088 組點段關聯。兩個例子的來源側是完整 \(K_4\)，沒有可新增的支撐線配對，仍能用單側補角接合。Lean 核對移動錨點的等式，以及點和線段上的正分母不等式。接合使用書面證明。

從 Repo 根目錄執行

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/one-sided-corner
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/OneSidedCorner.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
