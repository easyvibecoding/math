# 支撐線的兩區塊分屬不同分量時的判定

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex)

把每條受限制的支撐線拆成兩個接點區塊。在純四度載體中，沿指定接點連起區塊會得到若干循環。只要每條線的兩個區塊屬於不同循環，就能精確判定能不能把每個循環的接點畫得任意靠近各自指定的中心。

對每一對循環，將共用支撐線按兩色接點圖的連通分量反覆細分。若至少兩條線在兩色的誘導子圖中都連通，就無法把這一組畫得任意緊。測試通過即可構造有理線段實現。任兩循環至多共用三條線是直接可用的充分條件。只有兩個循環時，全域用一條直線分開兩色接點，等價於排列圖三明治問題的受限情形。 [Golumbic、Kaplan、Shamir](https://doi.org/10.1006/jagm.1995.1047)

只要每條支撐線的兩個指定區塊分屬不同分量，就能在多項式時間判定可實現性。區塊路徑或循環可以任意長，每個區塊最多兩個接點。唯一的無解連通分量是任意奇數長度的奇環平方，包含交換兩色後的同一形狀。四線、五線和六線的消去也適用於任意長的區塊環。四線構件的四個指定端口無三共線時可以回插，涵蓋凸包順序交錯和有一點在凸包內的情況。指定端口依 `ABCD` 共線時不可回插。環 `UABUCD` 與 `ACBD` 給出另一個無解的 \(K_5\)，其中 \(U\) 在同一個環出現兩次。

六支撐線對照有全域分色實現，在兩中心距離正規化後，共同投影半徑至少為 \(1/6\)。第一份重播核對 729 組連通性和 4,964 對點與線段。第二份核對 1,872 組固定四端口、三個五線型別各 672 條投影掃描、5,469 對點與線段及 7,440 個重複支撐線反例的標號次序。第三份核對 53 個六線投影型別，其中 23 個端點全異的型別各檢查 384 條掃描。23 個七環型別中，21 個可畫，核對共 8,232 對點與線段，其餘兩個由既有奇環平方證明排除。 [奇環平方證明](../two-separator/paper.pdf)

如果兩色循環都走過同一批支撐線，任意長度下唯一障礙是奇數環平方，包含交換兩色後的同一形狀。若至少一色是走過所有支撐線的路徑，兩色接點總能用一條直線分開。環加路徑可接任意兩個互異端口。兩條路徑在舊圖只有至多三個回接點時可以回插。四個端點互異時，兩條路徑能縮到至多十二線，並保持四端在兩套順序中的相對位置。補根後的結構上界為 45 點。從 14 到 45 點的 32 份不可滿足證書全數通過 Lean，排除了所有較大的終止型別。搭配小型掃描表，可在舊圖的開區間內選四個接點並回插任意長的雙路徑。

無界構造重播核對 1,757 個雙環、2,226 個環加路徑、2,996 個雙路徑型別，大型算例共 32,586 對原始點與線段。新規則把兩個例子分別從 27 線縮到 7 線、24 線縮到 6 線，再在固定端口重建。原本無法縮短的兩個例子也能用三點規則分別從 13 線縮到 7 線、16 線縮到 10 線，並在固定端口重建。有一例保留六條舊線及舊接點，接回十二條新線，核對 2,592 對點與線段。新例接回 27 條線，核對 8,712 對，並另外核對含三度支撐線的限制圖及十九線奇環平方的拒絕。C++ 整數重播核對七至九線的 16,693 個四端口型別。十至十二線共列舉 24,538,621 個型別，並核對只用單點、兩點與四點規則縮短後剩下的 365 個型別各有涵蓋 192 組掃描的順序見證。產生見證可用 Z3 4.15.4，驗證時只需要附錄的見證檔。

Lean 4 核對局部縮短規則的 284 個端點順序狀態，也涵蓋短環構件、路徑及斜率不等式、三個五線掃描型別和單點縮短的前綴條件。45 點的最後算術不等式與 32 個 CNF 的 LRAT 反證也通過 Lean。CNF 為何涵蓋真正的終止型別、幾何回插及還原原超圖見正文的書面證明。資料以精確有理數或整數在 macOS arm64 重播。四端口的負對照也顯示，掃描失敗時仍可能用射影構造接回。

一般辨識仍需處理可自由分散的圖。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

定理 23 另處理一類重訪支撐線的圖。兩條遍歷同一批支撐線的路徑若有四個互異端點，可以把四端都接到同一條固定線上。只要該線的每個區塊都是一紅一藍，兩種配對都可實現。四個接點可在該線的兩個指定開區間選取，得到一條走過每條支撐線兩次的區塊環。28 線的兩種配法各核對 6,272 對點與線段。下一個重訪案例是切去接收線後，留下的其中一條路徑還會重訪另一條支撐線。

## 重跑

~~~sh
dir=research/rank-four-segment-orders/clustered-blocks
python3 -B "$dir/replay.py" > /tmp/rank-four-clustered-blocks.json
cmp "$dir/results.json" /tmp/rank-four-clustered-blocks.json
python3 -B "$dir/six_cycle_replay.py" > /tmp/rank-four-six-cycles.json
cmp "$dir/six-cycle-results.json" /tmp/rank-four-six-cycles.json
python3 -B "$dir/seven_cycle_replay.py" > /tmp/rank-four-seven-cycles.json
cmp "$dir/seven-cycle-results.json" /tmp/rank-four-seven-cycles.json
python3 -B "$dir/closed_cycle_replay.py" > /tmp/rank-four-spanning-graphs.json
cmp "$dir/spanning-graph-results.json" /tmp/rank-four-spanning-graphs.json
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$dir/port_sweep_frontier.cpp" -o /tmp/rank-four-port-sweeps
/tmp/rank-four-port-sweeps > /tmp/rank-four-port-sweeps.txt
cmp "$dir/port-sweep-results.txt" /tmp/rank-four-port-sweeps.txt
/tmp/rank-four-port-sweeps --verify-residuals "$dir/port-residual-witnesses.txt" > /tmp/rank-four-port-residuals.txt
cmp "$dir/port-residual-results.txt" /tmp/rank-four-port-residuals.txt
/tmp/rank-four-port-sweeps --verify-crossed "$dir/port-residual-witnesses.txt" "$dir/crossed-port-witnesses.txt" > /tmp/rank-four-crossed-ports.txt
cmp "$dir/crossed-port-results.txt" /tmp/rank-four-crossed-ports.txt
python3 -B "$dir/port_kernel_replay.py" > /tmp/rank-four-port-kernel.json
cmp "$dir/port-kernel-results.json" /tmp/rank-four-port-kernel.json
lake env lean -DwarningAsError=true "$dir/ClusteredBlocks.lean"
lake env lean -DwarningAsError=true "$dir/FourPortKernel.lean"
python3 -B "$dir/terminal_certificates.py" verify > /tmp/rank-four-terminal-lrat.txt
cmp "$dir/terminal-lrat-results.txt" /tmp/rank-four-terminal-lrat.txt
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[群聚精確資料](results.json) · [固定端口與六步環證書](six-cycle-results.json) · [六線回插與七步環證書](seven-cycle-results.json) · [雙環及路徑證書](spanning-graph-results.json) · [四端口縮短與回插結果](port-kernel-results.json) · [剩餘型別的順序見證](port-residual-witnesses.txt) · [Lean 4 檔案](FourPortKernel.lean) · [LRAT 證書](terminal-proofs/) · [Lean 逐案驗證](terminal-lrat-results.txt)

[跨色接點配對證書](crossed-port-witnesses.txt)
