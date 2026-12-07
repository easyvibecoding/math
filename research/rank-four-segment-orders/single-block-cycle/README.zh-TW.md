# 單一區塊環的秩四線段次序

[English](README.md) · [論文](paper.pdf) · [原稿](paper.tex)

命題 1 用有標記三角形的局部定向規則，改寫原有行列式模二方程。定理 2 證明只要所有區塊形成一個環，模二方程一定相容。若只保留至少兩處跨區塊的三角形邊後，區塊圖全由路徑構成，也可套用。這些情形仍可能受三項符號或直線幾何條件限制。

定理 3 給出圓周上的充分距離條件，使每條線的兩組接點各落在弦中點的一側。命題 4 給出模數配對，對每個 \(h\ge2\) 都構造 \(h(2h+1)\) 條支撐線的單環可畫例。

七線反例用有理三角函數包絡驗證正多邊形的兩組接點交錯。同一個環換成有理非正多邊形就能畫出。程式逐一核對該例及 10、21、36 線三個模數例的 15,088 對點段關聯。Lean 核對局部定向、弦中點不等式及模數恆等式。

定理 8 給出多項式時間的有理構造，涵蓋所有單一區塊環，以及所有區塊圖由路徑組成的情形。把區塊排在圓周上，將最短的弦移成切線，逐條證明指定交點落在正確的半線。命題 9 只切開已有分組的支撐線；如果所得圖連通，或每個含邊的分量都有奇度頂點，也能補齊自由線後作圖。多個閉合分量與秩四原題的一般複雜度仍待處理。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

定理 5 完整驗證至多九條四正則單環支撐線，涵蓋 156,544 種標號分組及 26,314 個有理代表。度數向量遞迴獨立核對載體種類是否列全。定理 6 處理任意規模，每個支撐線的兩組鄰線都已有指定接點時，只會出現完全五圖、八面體圖與循環平方圖，全部可畫。

定理 7 證明循環平方圖上的所有單環分組皆可畫，線數不限。兩種縮短能保留單環，作出較小的畫法後也能按原分組接回。重跑程式核對 16,176 對點段關聯，並跟 4,064 個二元分組的直接區塊環計數對帳。

命題 10 與定理 11 證明，區塊路徑或環若只透過至多兩條共用線連外，可以先刪除，之後接回任意既定的一般位置畫法。原來的共用接點與保留的支撐線都可固定。命題 12 給出三條共用線的精確障礙。兩個區塊環各自可畫，同時接回時卻要求同一交點落在相反側。Lean 核對接回的局部公式與符號矛盾。

定理 13 給出同一張畫法，使多組互不重疊的兩線介面可獨立取四種狀態。推論 14 因此涵蓋區塊分量形成森林、任兩相鄰分量最多共用兩線的情形，即使共用兩線之間已有指定接點也成立。定理 15 只須每個分量最多兩條共用線接到自己的私有線，就可把全圖化約到共用線上的限制，也適用於部分循環相連的分量。

定理 16 處理區塊分量沿環相接，且相鄰分量共用一或兩條線。每段即使有四條共用線接到私有線，在定理所列的私有線條件下仍有有理畫法。重跑涵蓋五、九、二十一段，以及同束有指定接點、格點回插和兩個虛接點回插。

定理 17 把接合圖推廣到每個分量至多三個鄰居。三個方向可對齊，各共用線的兩端偏移可分別指定，即使接合圖不平面也成立。命題 18 完整刻畫五個中心的交比相容性，說明四個方向不能逐點任意指定；此限制針對集中構造。

推論 19 放寬到可有四個鄰居，只要這些分量兩兩不相鄰。用指定交比決定每個中心可落的圓錐曲線，再避開已知的直線。兩個相鄰中心若另有同樣三個鄰居，且要求同一個交比，指定方向便可能互斥。

定理 20 涵蓋高互動分量形成森林且符合文中度數條件的情形。內部節點可微調尚未指定的方向；有四個鄰居的葉端則從圓錐曲線選點。重跑也涵蓋共用三個外鄰的相鄰分量，以及一個有五個鄰居的分支分量。

定理 21 進一步涵蓋高互動分量各自只有一個環的情形，也處理部分帶支樹的環。環上若共用同一對低度鄰居，所選方向比值必須相乘等於一。重跑含可閉合的有理解及不可能相乘為一的指定區間。

定理 22 涵蓋可有多個環的接合網路。先定高互動分量，再放指定的低互動分量。每個後放的分量最多接收兩個高互動鄰居的方向區間；每個高互動分量在後放集合之外至多有三個鄰居。

定理 23 證明，只要每段私有線的限制能縮到兩兩相接或孤立，接合圖不必限制成森林或單環。重跑處理五個分量兩兩相接、每段有八條共用線，且沒有可移動低度中心的案例。

命題 24 與定理 25 保持外線固定，處理同區塊私有環，以及端點半平面有交集的混合區塊私有樹。路徑逐段都可接回。重跑包括十二線私有環，也包含五個分量兩兩相接、每段都有混合私有路徑的案例。

定理 26 保持任意一般位置的外線畫法固定，只要受分組約束的私有線彼此相接至多兩條，就能把所有私有線接回。私有環上逐處控制兩個外接點的次序。兩條轉接線共用外線時，用不同的斜率尺度分開接點。28 份有理畫法核對了 8,176 對點段關聯。Lean 核對參數差和次序判準。

定理 27 完整判定兩份固定有理畫法能否沿三條共用線做射影接合，允許換仿射圖。各線可以分別接回，三個比例的乘積仍可能封鎖共同接合。定理 28 回到原超圖，證明兩條穿越線的外側邊不同，並確定交點九種配法恰有六種可行。命題 29、30 給出直接疊合與釋出角點的界線。取消一個角點標記且兩穿越線不互相標記時，全部 1,024 種分組都有一條穿越線避開整個三角形的畫法。29 份有理座標證書通過 140,800 次點段核對。[TriangleInterface.lean](TriangleInterface.lean) 核對乘積的純量引理。

定理 31 證明，穿越線在三角形三邊的外側射線恰有六種可能，三個方向不能全同。兩份構件能共用兩條邊和一條穿越線，仍符合秩四、點度二。兩條收尾線的方向形成一個嚴格蘊涵，連同兩個可變截距的符號恰有八種聯合狀態。命題 32 證明，這種完整標記構件若直接共用支撐線，連通疊合至多有五條線。重播核對 1,728 對點段關聯，Lean 核對外側判準與純量蘊涵。

定理 33 完整分類至少七條支撐線的循環平方圖。只有完全沒有同側分組、而且近遠分組數為奇數時無解。推論 34 證明每個此類障礙去掉任一標記點後都可畫，包括兩段共用的私有標記。七線證書核對 189 個可行類與 72 個刪點類。[CycleSquareClassification.lean](CycleSquareClassification.lean) 核對奇偶論證及 44 條局部多項式不等式。重跑可輸入由 N（近遠）、S（同側）、X（第三種配對）、F（自由）組成的字串，另可指定 `--delete U V` 或 `--open V`。

## 重跑

由 repo 根目錄執行。

~~~sh
dir=research/rank-four-segment-orders/single-block-cycle
python3 -B "$dir/replay.py" > /tmp/rank-four-single-cycle.json
cmp "$dir/results.json" /tmp/rank-four-single-cycle.json
python3 -B "$dir/quartic-catalogue.py" > /tmp/rank-four-quartic-catalogue.json
cmp "$dir/quartic-results.json" /tmp/rank-four-quartic-catalogue.json
python3 -B "$dir/square-lifting-replay.py" > /tmp/rank-four-square-lifting.json
cmp "$dir/square-lifting-results.json" /tmp/rank-four-square-lifting.json
python3 -B "$dir/circular-offset-replay.py" > /tmp/rank-four-circular-offsets.json
cmp "$dir/circular-offset-results.json" /tmp/rank-four-circular-offsets.json
python3 -B "$dir/two-line-return.py" > /tmp/rank-four-two-line-return.json
cmp "$dir/two-line-return-results.json" /tmp/rank-four-two-line-return.json
python3 -B "$dir/component-interfaces-replay.py" > /tmp/rank-four-component-interfaces.json
cmp "$dir/component-interfaces-results.json" /tmp/rank-four-component-interfaces.json
python3 -B "$dir/cyclic-interfaces-replay.py" > /tmp/rank-four-cyclic-interfaces.json
cmp "$dir/cyclic-interfaces-results.json" /tmp/rank-four-cyclic-interfaces.json
python3 -B "$dir/three-directions-replay.py" > /tmp/rank-four-three-directions.json
cmp "$dir/three-directions-results.json" /tmp/rank-four-three-directions.json
python3 -B "$dir/private-cycles-replay.py" > /tmp/rank-four-private-cycles.json
cmp "$dir/private-cycles-results.json" /tmp/rank-four-private-cycles.json
lake env lean -DwarningAsError=true "$dir/CyclicBlockSigns.lean"
lake env lean -DwarningAsError=true "$dir/CircularOffsets.lean"
python3 -B "$dir/triangle-interfaces-replay.py" > /tmp/rank-four-triangle-interfaces.json
cmp "$dir/triangle-interfaces-results.json" /tmp/rank-four-triangle-interfaces.json
python3 -B "$dir/exterior-rays-replay.py" > /tmp/rank-four-exterior-rays.json
cmp "$dir/exterior-ray-results.json" /tmp/rank-four-exterior-rays.json
python3 -B "$dir/cycle-square-classification.py" > /tmp/rank-four-square-classification.json
cmp "$dir/cycle-square-results.json" /tmp/rank-four-square-classification.json
lake env lean -DwarningAsError=true "$dir/CycleSquareClassification.lean"
lake env lean -DwarningAsError=true "$dir/TriangleInterface.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~
