# 線段分組次序的共用仿射圖

[English](README.md) · [論文](paper.pdf)

定理 1 對固定有理射影畫法判定有沒有一條公用的無窮遠線，能讓每條線上的兩個區塊保持分隔。避開一段禁止弧等價於端點取定方向後符號相同。命題 2 把剩餘的符號條件寫成布林子句，每條至多涵蓋四個弧分量。

命題 3 給出一張只含互不相交路徑的禁止弧圖。長路徑上三個同向代表向量相加為零，足以排除所有仿射圖。同一張抽象載體換一組幾何配置就能畫出 31 個點及 18 條線段，已逐一核對 558 對點段關聯。

定理 4、5 直接從抽象載體的指定接點與分組推出模二條件，矛盾證書涵蓋所有畫法。加入三項行列式的符號條件後，至多八條支撐線時可以完整判定。六線八面體載體的 729 種分組裡，595 種有理可畫，116 種被模二矛盾排除，另外 18 種由三項條件排除。正例由 31 份有理見證重建，並與 292,864 個掃掠次序核對。

定理 6 對唯一不可拉直的九擬直線型別核對九種無窮遠線，使用 366 套可拉直的符號修復及 111 份有理畫法，逐一檢查 55,200 對點段關聯。另一種布林編碼的九份 LRAT 證書均由 Lean 核對。命題 7 的分組有直線畫法，但有兩套不可拉直的符號表，只能互相翻轉。

Lean 核對禁止弧符號、零和矛盾、行列式比較恆等式和三項多項式恆等式。Python 重播有限證書與枚舉，正文證明幾何化約及八線的完備性。原題的一般辨識複雜度仍待分類。

用 `parity-replay.py --carrier path.json` 可檢查單一載體。JSON 陣列依支撐線編號，元素為零到兩個區塊的鄰線編號。指定接點須雙向登記，總度數至多四，拆成兩塊時每塊一到兩點。通過檢查且至多八線回報 `realizable`，較大載體回報 `sign_compatible`，排除時附證書。



## 旋轉投影

定理 8 要求投影轉半圈時，每條支撐線恰翻轉一次。翻到一條線時，它的接點投影同值，其他各線仍須滿足原分組的嚴格次序。這個測試對五條完整支撐線的 243 種分法、八面體的 729 種分法都與既有完整分類一致，也排除了 18 個通過模二檢查的八面體反例。任何載體都有一個靜態投影次序，足以排除反例的是整段翻轉的限制。

有一個六線載體，在某個起始狀態及翻轉次序下通過旋轉投影測試。加入未標記交點後，這組方向會造成嚴格大小循環。它換一組方向可以畫。命題 9 給出擬直線交換次序的完整判準。找到擬直線排程後，仍須另證能用直線畫。

[重跑程式](projection-flip-replay.py) 支援 `--profile path.json`。加上 `--slope-order 0 2 1 3 4 5` 可指定起始次序做擬直線判定。[Lean](ProjectionFlips.lean) 核對標量等式和不等式。旋轉投影與擬直線排程的幾何推導見正文。

## 兩條平行切片

定理 10 把兩份高度次序和斜率次序的可行性，縮到三份比較共同涉及的標號。縮小前須先保留各比較圖的傳遞關係。推論 11 證明雙切片障礙至少需要六個共同標號，所以每條探針只容許四個接點時，兩條探針無法單靠這個機制編碼不可拉直性。稿中另有六標號的單位配對矛盾，以及指定配對族在三、四、五條探針下的精確排除。前提仍是平行切片和指定斜率次序，尚待由原超圖隸屬強制。

## 三角柱的斜率不等式

定理 12 給出指定斜率次序及分組方向時，三角柱有直線畫法的充要乘積不等式。命題 13 進一步證明，固定共用的三條線後，能否回插等價於比較兩個斜率間距。把兩座三角柱接合，有一組方向仍有完整擬直線排程，直線畫法卻會要求同一對斜率間距互相嚴格大於。

原九線載體換次序後有有理畫法。六種直接配對補接也都有有理畫法，並且都無法保留原先的擬直線排程。[重跑](prism-direction-replay.py) 核對上述對照及斜率跨越精確閾值的算例。[Lean](ProjectionFlips.lean) 核對消元後的乘積與間距推論。

命題 14 枚舉 Ringel 保留構件的兩接點交叉替換。144 種中有 88 種可保留任一原擬直線表的交會次序。指定有理舊圖可插入 87 種，其中 53 種在這 88 種內。開放重畫後，144 種全部有有理證書。[重跑程式](ringel-crossed-replay.py) 核對 93,312 組點與線段。

## 重跑

在 repo 根目錄執行。

```bash
dir=research/rank-four-segment-orders/projective-chart
python3 -B "$dir/replay.py" > /tmp/rank-four-projective-chart.json
cmp "$dir/results.json" /tmp/rank-four-projective-chart.json
python3 -B "$dir/parity-replay.py" > /tmp/rank-four-parity.json
cmp "$dir/parity-results.json" /tmp/rank-four-parity.json
python3 -B "$dir/projection-flip-replay.py" > /tmp/rank-four-projection-flips.json
cmp "$dir/projection-flip-results.json" /tmp/rank-four-projection-flips.json
python3 -B "$dir/two-slices-replay.py" > /tmp/rank-four-two-slices.json
cmp "$dir/two-slices-results.json" /tmp/rank-four-two-slices.json
python3 -B "$dir/prism-direction-replay.py" > /tmp/rank-four-prism-directions.json
cmp "$dir/prism-direction-results.json" /tmp/rank-four-prism-directions.json
python3 -B "$dir/ringel-crossed-replay.py" > /tmp/rank-four-ringel-crossed.json
cmp "$dir/ringel-crossed-results.json" /tmp/rank-four-ringel-crossed.json
run_dir=$(mktemp -d)
python3 -B "$dir/ringel-eight-replay.py" --dimacs-dir "$run_dir" > "$run_dir/eight.json"
cmp "$dir/ringel-eight-results.json" "$run_dir/eight.json"
for i in 0 1 2 3 4 5 6 7 8; do
  gzip -dc "$dir/ringel-proof/chart-$i.lrat.gz" > "$run_dir/chart-$i.lrat"
  lake env lean --run research/real-ks-ten-bases/evidence/CheckLRAT.lean     "$run_dir/chart-$i.cnf" "$run_dir/chart-$i.lrat"
done
lake env lean -DwarningAsError=true "$dir/ChartSigns.lean"
lake env lean -DwarningAsError=true "$dir/ParitySigns.lean"
lake env lean -DwarningAsError=true "$dir/ProjectionFlips.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```
