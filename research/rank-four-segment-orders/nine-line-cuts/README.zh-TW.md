# 秩四線段的精確三角形接回規則

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [單邊回插與固定輸入驗證](../one-sided-insertion/README.zh-TW.md)

[後續的雙接點聯合順序與環障礙](joint-ports/README.zh-TW.md)

兩個私有三角形共用一條標記路徑的九線載體，全部 19,683 種接點分組都有有理座標實現。程式對 9,963 個對稱類逐一轉回原超圖，每例檢查 34 點與 18 線段的指定關聯，允許線段交叉與重疊。

固定其他支撐線後，只需檢查至多 96 組二變數嚴格線性不等式，就能判定兩條相鄰的度數三支撐線能否接回。交點區間可以遠離舊角點。論文構造一族任意大的三連通載體，重跑程式核對了 8、10、14、20 條支撐線的例子。

兩側各自可接回時，仍須核對共享線上的接點順序。這輪給出間距為 \(59/630\) 的確切衝突，固定五線時無解。讓底圖改動後，同一份標記有完整有理線段表示。若接合須同時傳遞兩個接點，分別記住各自區間可能漏掉兩者的依賴。一般辨識複雜度仍待解。

定理 5 把固定底圖下的精確接回推到任意兩條最多四接點的支撐線，涵蓋舊線同時比較兩個新接點，也允許兩條新線的交點不標記。方法以兩線共交點切開可行線方程的錐，把判定化成二變數嚴格線性不等式。六線對照在原底圖有獨立符號證明排除，移動舊線後可用有理座標接回。重播核對 2,432 對實際點段關聯。[QuarticSections.lean](QuarticSections.lean) 核對截錐、交點方向與反例的最後一道不等式。

定理 6 說明一點回傳可沿由單線或雙線節點組成的樹，用有限個多邊形精確判定。重播實作單線傳遞，兩棵樹共通過 4,911 對點段核對，包含兩層的分支。葉端有兩個合法輸出，但中點不可接。命題 7 給出雙接點的精確曲線邊界，並證明各接點取倒數可把整個相鄰三度線關係化成線性。一般位置下，共用極點需要共用同一接收線，該線的四個接點至多容許兩組構件。

定理 8 用雙線性多項式的符號精確描述兩個指定接點的可行性，五線原超圖有一組指定接點無解而鄰近值可行。命題 9 用三段邊界證明固定窗口的兩個倒數極點由關係本身決定。兩個構件若在共用接收線上要求不同極點，便沒有一套共同的射影座標讓兩者維持多邊形。這個極點結果以固定窗口為前提。新重播核對 620 對點段關聯。

定理 10 給出固定底圖的多項式時間判定，涵蓋雙線構件形成的森林，以及各分割接收線定向已知、各環至多共用一點的仙人掌圖。構件的共同接收線不再供其他構件使用。各接縫直接比較接收線上的位置；沿定向環傳遞單調分式，再檢查首尾能否留出嚴格間隔。重播接回四段、七段鏈與一個已知分隔點的四段環，核對 10,225 對點段關聯。[ThresholdPaths.lean](ThresholdPaths.lean) 核對嚴格門檻的逐段合成，以及兩條約束同方向時的消去。圖類判定與位元成本由正文證明。

## 重跑

從本目錄以 Python 3.12 執行。

~~~sh
set -o pipefail
python3 -B build_nine.py | diff -u certificates.json -
python3 -B replay_nine.py | diff -u results.json -
python3 -B controls.py | diff -u control-results.json -
python3 -B two_wings.py | diff -u two-wing-results.json -
python3 -B growth.py | diff -u growth-results.json -
python3 -B adjacent-quartics.py | diff -u adjacent-quartics-results.json -
python3 -B tree-returns.py | diff -u tree-returns-results.json -
python3 -B pinned-ports.py | diff -u pinned-ports-results.json -
python3 -B patch-networks.py | diff -u patch-network-results.json -
python3 -B replay_nine.py --witness 222110110
~~~

最後一行會列出底圖可移動時的所有線、點及線段。[舊角點對照與兩個接點不能獨立選的例子](control-results.json) · [兩側接合與完整線段見證](two-wing-results.json) · [放大構造](growth-results.json)。在 arm64 macOS 以 Python 3.12.8 重跑，程式只用標準函式庫。

從 Repo 根目錄核對 [Lean 4 證明](ChordWindows.lean) 及編譯 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/ChordWindows.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/QuarticSections.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/ThresholdPaths.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/nine-line-cuts/paper.tex
~~~

原有的 Lean 證明核對交點恆等式、有限嚴格上下界的消去、分隔點存在、三角形內的次序及五線障礙的不等式。幾何接合與擾動寫在論文，九線的完整有限覆蓋由 Python 精確驗證。
