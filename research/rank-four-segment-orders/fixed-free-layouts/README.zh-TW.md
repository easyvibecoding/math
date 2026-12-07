# 固定自由支撐線的延伸

[English](README.md) · [論文](paper.pdf) · [原稿](paper.tex)

定理 1 處理有非平凡分組的支撐線只會單獨出現或兩兩相鄰的載體。先在兩個開半平面的交集選共同接點，再獨立微調通過它的兩條線。任一組一般位置的自由支撐線都能延伸，原有自由線及它們彼此的接點都固定。

定理 2 給出多項式時間檢查。移除自由線後，讓每個分組分量聚在一個中心，中心仍要落在實際接到的自由線上。每條待補線的兩個中心要不同，指定交會也要橫截。五線對照中兩條極限線重合，聚集判定失敗，仍能用定理 1 接回。

命題 3 給出任意大的三連通二分可畫族。一組有三條分組線和四條自由線，三條分組線各要求四點的不同配對。對每張一般位置的合法畫法，每個射影面至少漏掉每一組中的一條支撐線，加入無窮遠線後也成立。因此，找到一個幾乎接觸全部支撐線的面，只能當成部分情況的畫法。 [Goodman 等人](https://doi.org/10.1007/BF01212978)

程式用有理數核對 26,096 對點段關聯。Lean 核對射線相交的純量條件與三種配對的交錯計算。一般辨識複雜度仍待分類。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

定理 4 用固定外線上的符號判準接回具有分支的私有線，即使兩組區塊釘在同一個外線交點也可處理。每條私有線的兩端必須屬於不同區塊群。若兩條私有線有指定交點，它們的另一端也不能共用同一區塊群。每條外線至多有四條有向限制，彼此耦合只會形成路徑或環。重跑核對七份畫法的 4,095 對點段關聯，其中一份是判準沒通過但確實可畫的對照。

定理 5 給出一個完整的多項式時間可解類別。先暫時移除外線，再依指定交點連接各支撐線的兩個區塊。如果每條受約束的線的兩個區塊都落在不同分量，唯一障礙是獨立成分量、且兩個環的分組已指定的奇數循環平方圖。外線可有四個接點。有解時任意一般位置的外線畫法都能延伸。Lean 核對 545 個局部整數證書與交點公式。重跑也核對 28 與 32 條私有線，把三個或四個接點接回同一條無分組限制的外線。

定理 6 放寬到任意多條折返線，只要每條折返線都只有三個接點，就仍然有同一個完整分類。兩條折返線在同一條區塊路徑上交錯，以及兩條不同路徑共用同一線束，都包含在內。11 份有理畫法共核對 10,158 對點段關聯，也包括先刪除雙色區塊、再把兩個接點接回同一折返線的案例。Lean 核對交點公式。

定理 7 在指定接點次序下判定是否能把畫法任意靠近預設交點。對一個四接點折返例，證書給出投影偏移至少 2/11，但同一張超圖另有合法的有理畫法。Lean 核對了該下界的線性關係。

定理 8 完整刻畫一條共用基準線上的四個回接點何時能保留指定次序。定理 9 將單一四接點折返環的剩餘情形縮到兩條近端路徑、一條遠端的生成路徑或環，以及折返線。這一部分和外界最多只用兩個真接點相接。重跑對照 4,765 個遠端圖，另逐一核對 2,462 對點段關聯。

推論 10 完整判定定理 9 的單一四接點折返環。遠端是生成環或生成路徑都已有分類，包含藍路端點原先只能有限縮短的相鄰情形。 [共用細分稿](../shared-subdivision/paper.pdf)

定理 11 處理私有區塊路徑上的單一四接點折返，包含兩個外側參照點在極限重合的情形。推論 12 完整判定至多只有一條折返線的載體，線數不限。重跑以五份有理畫法核對 1,991 對點段關聯。

定理 13 處理同一區塊環中彼此交錯的兩條四接點折返線。兩端接到不同遠端分量時，可在兩條折返線的交點附近同時排好次序。所有接點共用一個遠端分量時，改把兩個切點分開，並用對角兩段的連通性精確判定這種接法。命題 14 用截距符號排除兩個單線段族，涵蓋其所有原始畫法。另有一份有理畫法通過原始隸屬，卻無法用上述局部接法實現。重播核對九份畫法、3,249 對點段關聯與 320 種純量次序。[DoubleFoldSigns.lean](DoubleFoldSigns.lean) 核對外插與截距符號沿遠端邊傳遞。

## 重跑

由 repo 根目錄執行。

~~~sh
dir=research/rank-four-segment-orders/fixed-free-layouts
python3 -B "$dir/replay.py" > /tmp/rank-four-fixed-free.json
cmp "$dir/results.json" /tmp/rank-four-fixed-free.json
python3 -B "$dir/receiver-directions.py" > /tmp/rank-four-receiver-directions.json
cmp "$dir/receiver-directions-results.json" /tmp/rank-four-receiver-directions.json
python3 -B "$dir/corner-certificates.py"
python3 -B "$dir/corner-certificates.py" --lean-data > /tmp/rank-four-corner-data.lean
sed -n '/^private def packedCertificates /p' "$dir/CornerCertificates.lean" | cmp /tmp/rank-four-corner-data.lean -
python3 -B "$dir/unfolded-fixed-free.py" > /tmp/rank-four-unfolded.json
cmp "$dir/unfolded-fixed-free-results.json" /tmp/rank-four-unfolded.json
python3 -B "$dir/collinear-ports-replay.py" > /tmp/rank-four-collinear-ports.json
cmp "$dir/collinear-ports-results.json" /tmp/rank-four-collinear-ports.json
python3 -B "$dir/cubic-folds-replay.py" > /tmp/rank-four-cubic-folds.json
cmp "$dir/cubic-folds-results.json" /tmp/rank-four-cubic-folds.json
python3 -B "$dir/one-fold-replay.py" > /tmp/rank-four-one-fold.json
cmp "$dir/one-fold-results.json" /tmp/rank-four-one-fold.json
python3 -B "$dir/signed-localization.py" > /tmp/rank-four-signed-localization.json
cmp "$dir/signed-localization-results.json" /tmp/rank-four-signed-localization.json
python3 -B "$dir/common-guide-core.py" > /tmp/rank-four-common-guide-core.json
cmp "$dir/common-guide-core-results.json" /tmp/rank-four-common-guide-core.json
python3 -B "$dir/quartic-cycle-fold-replay.py" > /tmp/rank-four-quartic-cycle-fold.json
cmp "$dir/quartic-cycle-fold-results.json" /tmp/rank-four-quartic-cycle-fold.json
python3 -B "$dir/quartic-path-fold-replay.py" > /tmp/rank-four-quartic-path-fold.json
cmp "$dir/quartic-path-fold-results.json" /tmp/rank-four-quartic-path-fold.json
python3 -B "$dir/alternating-folds-replay.py" > /tmp/rank-four-alternating-folds.json
cmp "$dir/alternating-folds-results.json" /tmp/rank-four-alternating-folds.json
lake env lean -DwarningAsError=true "$dir/DoubleFoldSigns.lean"
lake env lean -DwarningAsError=true "$dir/SignedLocalization.lean"
lake env lean -DwarningAsError=true "$dir/CornerCertificates.lean"
lake env lean -DwarningAsError=true "$dir/FixedFreeLayouts.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

程式可呼叫 `insert_matching(profile, background)` 或 `insert_transverse(profile, free)`。分組資料依支撐線列出各區塊的鄰線，固定線以 \(ax+by+c=0\) 的三個係數提供。
