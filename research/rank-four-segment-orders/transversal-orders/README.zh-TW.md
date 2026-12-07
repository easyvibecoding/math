# 秩四線段的穿越線次序

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex)

**可以從任一合法舊圖複製「哪個接點在中間」。** 三角形的三條邊各有一個在外側的接點，三點共線。只靠隸屬關係，新增的穿越線可強制其中間接點與原線同一編號。構造保留全部舊點和線段端點，結果為 15 點、8 段，秩四、點度二。三角形的八種外側方向中，恰好排除兩種沿環一致的方向。

若事先固定兩條平行線及其接點，還必須比較對應間距。`(0,1,3)` 配 `(0,2,7)` 可以接，配 `(0,2,5/2)` 即使相對次序相同也不能接。直接讓兩個複製構件共用中間線時，全圖秩四、點度二會迫使兩條外側線也合併。只放寬秩五即可保留兩條外線，重播附有這個邊界例。

**五線構件把原本的奇偶比較推到「四種配對只排除一種」，且兩條被比較的線各留一個接點。** 固定其中一種分組時，兩邊的三種中間標記共有九種配對，恰好排除 \((D,C)\)。兩邊各指定單點區塊後留下 \((C,C),(C,D),(D,D)\)，每側的單點區塊仍有一個空位。可行表允許選座標。稿件另有一份固定軸只剩一種配對的精確算例。

嘗試直接識別兩個五線構件時，限制度數四且保有兩條相異外端，會使兩端都用滿四點，這有一般的度數證明。把共用基準線拆成只共享一點的兩段則能留出介面，但九種配對全部恢復。

另一個六線構件在 36 種潛在聯合次序中恰有 31 種可畫。在五種指定分組下，兩個各有兩個可能值的次序選擇恰好排除一組配對。從兩條輸出線各刪一個舊接點並放開分組，九種刪法的九種中間標記配對全都能畫。這排除了直接刪點釋出接縫的接法。仍缺可以反覆接合並保留限制的低秩構件，一般辨識問題未解。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

再把兩組標記配對接到同一對基準線上，可完整判定四條自由線的中間標記。**81 種組合中恰有 53 種可畫。** 若一組內恰有一條線把某基準線的接點放在中間，這組的兩個接點就夾住兩基準線的交點。分組隔開的兩組不能同時夾住同一個交點。反向構造給出全部 53 份有理布局。

把外接點與原組內交點放同組時，可把每份構件的接收半線統一朝上。平移及剪切就能讓不同構件之間所有選定配對在合法半線上相交，涵蓋任意有限網路與奇環。這是可選新畫法的接合定理，固定原線段端點時沒有這項延伸保證。 另有四線構件強制四條接收半線沿閉合四邊形，因而不存在共同前進方向。兩份這類構件即使各固定哪對相對邊交叉，所有 24 種配對仍有有理畫法。

## 重跑

在 Repo 根目錄執行。使用 Python 標準函式庫、C++17 及 Lean 4.19.0，已在 arm64 macOS 重播。

~~~sh
dir=research/rank-four-segment-orders/transversal-orders
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/sweep.cpp" -o /tmp/rank-four-transversal-sweep
python3 -B "$dir/replay.py" --sweep /tmp/rank-four-transversal-sweep > /tmp/rank-four-transversal-orders.json
cmp "$dir/results.json" /tmp/rank-four-transversal-orders.json
python3 -B "$dir/paired-axes-replay.py" > /tmp/rank-four-paired-axes.json
cmp "$dir/paired-axes-results.json" /tmp/rank-four-paired-axes.json
python3 -B "$dir/receiver-rays-replay.py" > /tmp/rank-four-receiver-rays.json
cmp "$dir/receiver-rays-results.json" /tmp/rank-four-receiver-rays.json
lake env lean -DwarningAsError=true "$dir/TransversalOrders.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[結果與重播數據](results.json)含六種順序、一個第一個候選位置被舊線段擋住的對照、固定平行線正反控制，、五線配對表、209 種識別核對，以及 81 份刪點見證的索引。[有理線資料](witnesses.json)按論文的 \((s,m,t,n)\) 編碼排列，每列八個整數由程式除以八後產生六條支撐線。程式重建並逐對核對指定與禁止隸屬。掃描窮舉 720 個起始順序、10,044,724 個前綴與 2,109,648 條通過四行分組的完整掃描。[Lean 4](TransversalOrders.lean)核對外側比較、中間點凸組合、平行線併點判準及直接接合的秩與度數引理。幾何延伸與掃描覆蓋性是書面證明。
