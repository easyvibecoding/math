# 實質割至少六個接點時的秩四線段辨識

[English](README.md) · [論文](paper.pdf) · [精確結果](results.json) · [獨立複審](REVIEW.md)

在連通、簡單、四正則載體中，若每個兩岸各至少兩條支撐線的割都有至少六個接點，任意分組配置都可在多項式時間內辨識。可行配置具有有理座標畫法。有任一條自由支撐線時必定可行。

證明處理兩條區塊閉跡中，一條是雙邊環或四重邊例外、另一條是單純環或僅有一條私有支撐線的情形。加權位移測試若全數失敗，就能找出交替條帶，再套用環平方分類、可逆消去或有限有理底例。另證恰有兩條三度支撐線、實質割至少五且有自由支撐線時必可實現。

五份有理畫法共核對 2,696 組點段隸屬與不隸屬。另針對七條支撐線的反例重播行列式符號證書，並核對自由支撐線重配對的兩種情形。Lean 驗證雙接點橋接公式與嚴格次序。辨識定理使用書面證明；一般複雜度及全部輸出座標的位元長度上界仍待研究。

~~~sh
dir=research/rank-four-segment-orders/laman-directions/low-private-trail
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/LowPrivateTrail.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~
