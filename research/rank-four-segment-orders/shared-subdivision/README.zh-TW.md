# 奇環平方的雙接點細分

[English](README.md) · [論文](paper.pdf)

定理 2 分類了以下改動。從環的平方圖挑兩條同類且端點互異的接點邊，用一條新支撐線分成兩個區塊，各自接回一對端點。偶環全部可畫。五環的兩種接點都不可畫，較長奇環只有「兩個遠接點的中心相鄰」不可畫。證明追蹤每個留下的遠接點如何翻轉一個符號，而新支撐線迫使兩端符號相同。其餘情形均有有理座標構造。

定理 3 給出多項式時間判定。適用範圍是恰有一條支撐線的兩區塊落入同一個區塊分量，各區塊恰有兩個接點，而且兩組鄰線各自尚無指定接點。引理 1 說明如何先去掉該線，補上兩個暫時接點，再把原線插回去。插回時，其餘支撐線及保留的真接點完全固定。整套結果使用允許線段重疊與交叉的原模型。

書面證明處理從原超圖轉換、平滑回插、正向構造和判定歸約。Lean 核對六組七線基底次序，並在仿射座標條件下證明奇環矛盾，包含行列式與奇偶步驟。Python 重播核對 24 個有理正例、六筆奇環分類、固定舊線的回插及判定範圍對照，逐一核對 48,096 對點與線段。C++ 另枚舉交叉次序，核對四個有限反例與一個正控制。

命題 5 給出同一個載體的兩種有理底圖，一種能接回，另一種由截距符號證明完全不能接回。定理 6 證明固定底圖時，只需四條鄰線的有界符號資料就能決定能否接回。完整與局部的精確掃描在四個對照的判定一致。

定理 8 完整分類「兩條紅路徑、一條藍環且兩對鄰線都已有指定接點」的整類，唯一障礙是已知的五線圖。證明先暫時改一條邊的顏色，再套用既有的保端點縮短。重播核對 721 個小型正例、四個十二線殘餘型別與有商圖重邊的長圖。Lean 核對四組殘餘次序證書。定理 7 另對簡單且無共邊的商圖給獨立證法，Lean 核對 224 組基底。

命題 9 在只有一對已有指定接點時，給出所有偶數環長度皆不可畫的一族。Lean 核對行列式符號與偶數翻轉。命題 10 則證明一個八線原圖可以畫，但它唯一允許的保端點縮短會變成上述障礙。

定理 12 完整分類同一類載體只有一對已標記的情形，偶環內外重接是唯一障礙族。重播核對 3,456 個小型型別、64 個端點殘餘型別與 9,825 個反向擴張。推論 13 把所有配對方式和已標記對數合成同一個判定。

定理 14 判定藍生成路徑可以補環的情形，唯一障礙有五線。命題 16 處理兩藍端已有紅邊且至少一對交叉配對已標記的情形，可縮至至多 138 條舊支撐線，並把殘餘圖的正證書接回原圖。重播在這個剩餘類別已核對 9,506 個小型正例。

另一份重播從 17、25、60 條舊支撐線各取 32 個測例，檢查保護縮短和回插後的兩個順位。這 96 個殘餘核心至多十二條線。

定理 17 處理自由支撐線。若只拆開已指定的線時，每條已指定線的兩組接點已分屬不同分量，唯一障礙是全部線都已指定的孤立奇環平方。命題 18 則給出可畫的六線例，其中每種自由分塊都會迫使某條已指定線重訪。

定理 19 證明兩張泛型底圖只要各端口都在不同支撐線、各有可用開窗口，就能用仿射變換接上至多三條配對邊。五線例的兩種合法配法已用十六個有理控制核對，因此這種接法不能傳遞配對限制。

**多條重訪線可以同時回插。** 把刪除範圍內的每段區塊路徑換成一個暫時交點。當兩條新線的極限位置重合，一階斜率將它們分開。共用兩個錨點時，則用區塊分量的遞迴細分決定較高階的位移。定理 20 證明在所列條件下可保留原來的舊支撐線與真實接點。三連通的九線對照同時回插三條重訪線並保留六個真實接點。若一組雙色路徑無法聚到兩錨點，仍可能直接用既有四端回插。這是正向構造，縮約無解不能當成原圖無解。

定理 21 放寬遞迴細分的限制。只要每條刪除線的兩段路徑沒有共同的保留端線，就可先移走雙色相連的構件，再用四端窗口接回。即使原先要新增的捷徑已是指定接點，仍可在保持該接點固定的情形下完成回插。此對照核對了 540 對點與線段。Lean 檢查定理 20 的部分內插與位移步驟，兩項回插定理的完整證明見正文。

定理 22 完整判定回插時是否能讓每個新接點任意接近指定的虛擬接點。推論 23 將失敗歸為兩種只需看圖就能找出的結構。精確重播核對行空間證書、需要兩階擾動的有理回插，以及一張七線圖。該七線圖在同一底圖上可畫，最小最大水平位移恰為 1/3。Lean 核對行空間給出的位移下界及三角形的斜率消去。

定理 25 處理每條保留線至多接兩條待回插路徑的情形。即使內部接點不能同時靠近虛擬接點，所有邊界接點還是可以回到原槽位。精確對照同時保留已標記的捷徑，最大座標位移為 1/8192。定理 26 證明三條路徑的首線配對形成循環時，路徑可任意長。推論 27 處理只有三條待回插線的所有三路徑核心。十份有理控制核對後兩結果，包含雙色相連群的回插。Lean 驗證區間間隔及斜率表的兩個不等式。

定理 28 處理同一保留線接四條路徑、四種首線配對互異的情形。四環與三環接葉點兩種構造涵蓋全部虛擬次序。重播產出 48 份有理畫法，另核對 2,160 組輔助點。命題 29 證明首線配對重複時，每色只用一個輔助點會讓全部高度歸零。Lean 核對環方程最後一個因子及它嚴格落在間隙內。

定理 30 進一步涵蓋部分首線配對重複的構件。移除可用四端逆次接回的群後，只要剩餘首線關係沒有雙向配對，就能完成回插。重播讓共同保留線的兩個接點回到同一區塊，保留五個先前真接點。

定理 31 證明三條同起點路徑若共用四條待回插線，各種虛擬接點間距都能接回，涵蓋重複首線配對的全部 16 型。兩個外側區段用仿射不等式，中間區段用半直線上的射影變換。Lean 核驗 64 筆證書、型別覆蓋與兩項解析不等式。Python 重播核對 64 份字面畫法與 16,128 對點段。

定理 32 在有全域兩色分隔線的條件下，把兩條不交紅路徑和一條藍生成路徑縮到至多 126 條待回插線。縮約圖若有分隔畫法，可以保持六個真實邊界接點固定地接回。精確重播把 4 線接回成 40 線，核對了 13,860 對點段。命題 33 構造任意長的固定底圖，其中每個合法的單線縮短都會讓紅捷徑落到藍側。

定理 34 完成藍路端點在紅路上相鄰、且至少一組接點已是藍邊的情形。四種保序刪除加上兩種短紅路構造，讓藍路是生成路徑時只剩定理 14 的五線障礙。Lean 檢查 26 個基礎例和四種局部回插。六份大例共核對 19,418 對點段關聯。重跑程式在固定測例的終點使用小型找序。多項式時間證明在這一步沿用舊有的非相鄰端點化約。

## 重跑

在 repo 根目錄執行。Python 使用標準函式庫，Lean 沿用既有 Lake 環境。

```bash
dir=research/rank-four-segment-orders/shared-subdivision
python3 -B "$dir/replay.py" > /tmp/rank-four-shared-subdivision.json
cmp "$dir/results.json" /tmp/rank-four-shared-subdivision.json
python3 -B "$dir/blocked-replay.py" > /tmp/rank-four-blocked-reinsertion.json
cmp "$dir/blocked-results.json" /tmp/rank-four-blocked-reinsertion.json
python3 -B "$dir/double-blocked-replay.py" > /tmp/rank-four-double-blocked.json
cmp "$dir/double-blocked-results.json" /tmp/rank-four-double-blocked.json
python3 -B "$dir/one-blocked-replay.py" > /tmp/rank-four-one-blocked.json
cmp "$dir/one-blocked-results.json" /tmp/rank-four-one-blocked.json
python3 -B "$dir/one-blocked-expansions.py" > /tmp/rank-four-inverse-expansions.json
cmp "$dir/one-blocked-expansion-results.json" /tmp/rank-four-inverse-expansions.json
python3 -B "$dir/blue-path-replay.py" > /tmp/rank-four-blue-path.json
cmp "$dir/blue-path-results.json" /tmp/rank-four-blue-path.json
python3 -B "$dir/adjacent-blue-ends.py" > /tmp/rank-four-adjacent-blue-ends.json
cmp "$dir/adjacent-blue-ends-results.json" /tmp/rank-four-adjacent-blue-ends.json
lake env lean -DwarningAsError=true "$dir/AdjacentBlueEnds.lean"
python3 -B "$dir/nonclosable-reduction-replay.py" > /tmp/rank-four-nonclosable-reduction.json
cmp "$dir/nonclosable-reduction-results.json" /tmp/rank-four-nonclosable-reduction.json
python3 -B "$dir/free-block-replay.py" > /tmp/rank-four-free-blocks.json
cmp "$dir/free-block-results.json" /tmp/rank-four-free-blocks.json
python3 -B "$dir/free-port-gluing-replay.py" > /tmp/rank-four-free-port-gluing.json
cmp "$dir/free-port-gluing-results.json" /tmp/rank-four-free-port-gluing.json
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/wiring_controls.cpp" -o /tmp/rank-four-wiring
/tmp/rank-four-wiring > /tmp/rank-four-wiring-results.txt
cmp "$dir/wiring-results.txt" /tmp/rank-four-wiring-results.txt
python3 -B "$dir/multi-smoothing-replay.py" > /tmp/rank-four-multi-smoothing.json
cmp "$dir/multi-smoothing-results.json" /tmp/rank-four-multi-smoothing.json
python3 -B "$dir/anchored-smoothing-replay.py" > /tmp/rank-four-anchored-smoothing.json
cmp "$dir/anchored-smoothing-results.json" /tmp/rank-four-anchored-smoothing.json
python3 -B "$dir/four-support-templates.py" > /tmp/rank-four-four-supports.json
cmp "$dir/four-support-results.json" /tmp/rank-four-four-supports.json
python3 -B "$dir/four-support-templates.py" --lean > /tmp/RankFourSupportReplay.lean
lake env lean -DwarningAsError=true /tmp/RankFourSupportReplay.lean
python3 -B "$dir/separated-shortening-replay.py" > /tmp/rank-four-separated-shortening.json
cmp "$dir/separated-shortening-results.json" /tmp/rank-four-separated-shortening.json
lake env lean -DwarningAsError=true "$dir/MultiSmoothing.lean"
lake env lean -DwarningAsError=true "$dir/SharedSubdivision.lean"
lake env lean -DwarningAsError=true "$dir/DoubleBlocked.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

原題的一般複雜度仍待分類。 [接續紀錄](frontier.zh-TW.md)
