# 分開基準線的秩四側別比較

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [前篇換基準線傳遞](../reference-transfer/README.zh-TW.md) · [單邊回插與固定輸入驗證](../../../one-sided-insertion/README.zh-TW.md)

兩條原基準線各自由標記的樞紐區塊朝接點區塊定向。兩個接觸三角形只共用一條新設的輔助基準線，原基準線仍分開。輔助線將兩個樞紐放同組時，強制兩個有向側別相同。把一個樞紐與另一路的接點放同組時，則強制側別相反。結論涵蓋任何合法畫法，無須指定座標、平行或平面性。每次直接比較加 13 點、6 條線段。

## 固定舊圖能否接入

上輪平行圖的兩個訊號都在中間，有向面積為 `−1/2,+1/2`，應接受異側。直接異側構件卻接不上任何同向平行的輸入線。對這張原圖，若固定所有舊點，兩種直接接法都會被載線的區塊分隔擋住。正對照把右訊號及其舊線段搬至 `x = 5/4`，使兩個有向符號相同。

每路先加一級轉接，平行異側原圖和同側對照就都可接入。已用有理算術核對這兩張原圖以及各自傾斜右基準線的版本。延伸時保留輸入的 12 個舊點與 6 條舊線段的端點，只有新建的中間線段可在下次接入時延長。對兩份原圖附近的一整個開鄰域也有延伸證明。任意固定輸入能否接合仍待證。

## 沿環接合

同一端口的兩個比較構件共用整條基準線的兩個超邊、私有重疊點及一個訊號點。各構件各提供一個樞紐和一個接點。接好後每個超邊四點，每點屬兩個超邊。若環上異側比較的數量是奇數，任何畫法都矛盾。反過來，只要異側數為偶數，就能同時選擇整張圖的有理座標。論文的構造涵蓋路徑與兩個比較構件形成的雙邊環。已知帶符號圖時，可在多項式時間內構造有理畫法，每個座標用對數位元長度。程式驗了兩種雙邊環，以及零次和兩次異側的三端口環。一次異側的三端口環給出 48 點、24 條線段的精確障礙。

這個構造的判定等價於檢查帶符號圖的環奇偶性。一般秩四、點度二的辨識複雜度仍未分類。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 可連續接合的轉向端口

定理 5 用兩條相交的分組支撐線表示轉向。對任一非退化輸入，只需在兩條舊線各添一點，就能保持舊標記並把轉向符號送到同型端口。命題 6 可在轉向端口與原本的側別端口之間轉換。重跑程式驗了兩種符號與連續接合，也包含原本可畫、但因支撐線重合而不能接入的對照。

定理 7 證明三角形上的側別端口同號。四線以上的環則能獨立選每個端口的符號。命題 8 補上以共邊相連的三角形聯集至多兩個端口，以及六線環加一條弦的三端口精確核驗。

定理 9 讓兩個三角框共用三條外接線。若三條線的方向約定一致，或三條同時反向，兩框的定向乘積由外接線配對的排列奇偶性決定。若只反向一條或兩條，兩種乘積都有有理畫法。命題 10 證明同向接法裡，刪掉任一指定接點就可畫出原先排除的定向。

定理 12 涵蓋任意規模的三角框網路。每條外接線最多由兩框共用時，所有接法都有有理畫法。兩框共用全部三線、且只反向其中一條或兩條時，無法把所有外接線集中通過同一個區塊分隔點。這個特例有其他精確畫法。同一方向構造也給出每變數至多出現兩次的帶號三元 NAE 公式之單步互補路徑判準。

定理 14 對單框的核心改分組做出完整分類。27 種都能畫，有 16 種允許三條外接線共用區塊分隔點，其中 13 種可以用三條平衡方向。

定理 15 證明 \(\mathrm{MMM}\) 分組會強制三段外接標記的閉線段兩兩不相交。給定兩段不相交，且接合直線避開另外兩個端點，就能保持兩段固定完成構件。給定三段時，兩兩不相交仍可能無法完成，重跑程式有三條非平行支撐線的精確反例。

命題 16 固定三條外接線的平衡方向與其中兩條支撐線及各一個分隔點。27 種分組中有 25 種可接入任意這類輸入。\(\mathrm{MMM}\) 和 \(\mathrm{TMT}\) 無法讓兩條線的交點同時落在各自區塊的分隔間隔。後者需要平衡方向，程式也驗了非平衡方向可以相交的精確對照。

定理 17 用剝除再回插構造改分組的整個網路，涵蓋林，以及部分有環的接法。重跑包括同一連通塊有兩個環的例子。程序停住的核心仍不在定理範圍。[單框見證](altered-frame-witnesses.json)含 11 種循環分組類。[雙線見證](two-ear-altered-witnesses.json)驗 25 個可接入的分組。Lean 核對平衡 \(\mathrm{TMT}\) 排除所用的純量不等式。

## 重跑

在 Repo 根目錄執行。重播已在 arm64 macOS 以 Python 3 與 Lean 4.19.0 驗證。

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/side-comparison
python3 -B "$dir/replay.py" > /tmp/rank-four-side-comparison.json
cmp "$dir/results.json" /tmp/rank-four-side-comparison.json
python3 -B "$dir/turn-replay.py" > /tmp/rank-four-turn-ports.json
cmp "$dir/turn-results.json" /tmp/rank-four-turn-ports.json
python3 -B "$dir/ear-frame-replay.py" > /tmp/rank-four-ear-frames.json
cmp "$dir/ear-frame-results.json" /tmp/rank-four-ear-frames.json
python3 -B "$dir/frame-network-replay.py" > /tmp/rank-four-frame-networks.json
cmp "$dir/frame-network-results.json" /tmp/rank-four-frame-networks.json
python3 -B "$dir/split-frame-pole-replay.py" > /tmp/rank-four-split-frame-pole.json
cmp "$dir/split-frame-pole-results.json" /tmp/rank-four-split-frame-pole.json
python3 -B "$dir/noncrossing-frame-replay.py" > /tmp/rank-four-noncrossing-frame.json
cmp "$dir/noncrossing-frame-results.json" /tmp/rank-four-noncrossing-frame.json
python3 -B "$dir/altered-frame-replay.py" > /tmp/rank-four-altered-frames.json
cmp "$dir/altered-frame-results.json" /tmp/rank-four-altered-frames.json
lake env lean -DwarningAsError=true "$dir/SideComparison.lean"
lake env lean -DwarningAsError=true "$dir/TurnPorts.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[精確結果](results.json)包含完整的點座標、線段端點、隸屬與符號表。[Lean](SideComparison.lean)核對閉區間的區塊分隔、符號比較、兩項直接接合障礙及環奇偶。不加額外座標假設的幾何推導和任意長度環的有理構造見論文。

[轉向證據](turn-results.json)及[弦見證](turn-chord-witnesses.json)另存。[Lean](TurnPorts.lean)核對行列式、面積與接點容量，原超圖的幾何等價在正文證明。
