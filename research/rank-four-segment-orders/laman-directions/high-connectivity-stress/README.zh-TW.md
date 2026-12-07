# 四正則線段次序的短區塊環

[English](README.md) · [論文](paper.pdf) · [精確結果](results.json) · [獨立審閱](REVIEW.md)

如果將支撐線分成兩組、每組至少兩條時，一定有六個以上的接點跨組，那麼夠短的區塊環足以保證整張圖有有理畫法。誘導環的長度小於支撐線總數的一半時可直接套用。對無三角形載體，門檻提高至三分之二，環上的弦也可以是一個匹配。更一般的定理使用縮點後沒有自環的條件。

縮點後的補圖連通、沒有自環且保留至少一條環外支撐線時，定理 4 給出指定環的接點可以綁到同一橫座標的充要判準。恰有兩類例外，即翻轉不一致的雙邊環，及兩端分組相異的四重邊。最小的五支撐線四重邊例子即使放開綁定也無法畫。在無三角形門檻上另有可畫的無界家族，可反覆成對插入並保留所有舊支撐線。

重跑在正例中共核對 63,096 組實際點段關聯，包含同時有直連與間接連接的對照。Lean 核對座標恆等式、直連接點的次序傳遞，以及秩與割界所需的算式。

## 重跑

存檔結果使用 macOS arm64、Python 3.15.2 與 Lean 4.19.0。在 Repo 根目錄執行下列命令。

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/high-connectivity-stress
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/HighConnectivityStress.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
