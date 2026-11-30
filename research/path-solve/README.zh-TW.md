# 用圖論加速反覆求解稀疏線性方程

[English](README.md) · 繁體中文

想像一個接地星形電路，100 條可調支路都連到同一個中心點。我們在中心注入電流，也只讀中心的電壓。如果每次只改一條支路，同一個仿射模型只需要 **1 個內部變數**。如果任意兩條一起改也要答對，最低就跳到 **100 個**。

[論文 PDF](sparse-edits.pdf) · [Lean 4 歸約](SparseEditHardness.lean) · [求解器效能比較](#大型網路的快速重複求解)

## 稀疏電導修改的三篇延伸研究

| 論文 | 主要結果 | 資料 |
| --- | --- | --- |
| A. 精確仿射實現 | 用投影能量刻畫單獨修改時讀不到的方向。在有 $27^n$ 條支路的一族接地星形電路上，對稱模型至少要 $9^n+1$ 維，非對稱模型至多用 $7^n+1$ 維。 | [PDF](exact-sparse-interventions.pdf) · [原稿](exact-sparse-interventions.tex) · [隱藏改動 Lean](HiddenPairRealizations.lean) · [維度差 Lean](SchlafliGap.lean) |
| B. 近似仿射實現 | 逐項校準的星形模型，其成對查詢最小維度由球面點配置決定。確定性構造將 4,096 條支路壓到 257 維，任意配對和任意非負改動幅度下，電壓相對誤差最多 $2/47$。一般共置多端口系統有隨機壓縮上界。 | [PDF](approximate-sparse-edits.pdf) · [原稿](approximate-sparse-edits.tex) · [Lean](ApproximateSparseEdits.lean) · [IBM 實測](sparse-sketch-ibm.json) |
| C. 最小維度的計算複雜度 | 一、二階可在多項式時間判定。有中心錨點且每項改動皆可單獨觀測時，三階是 NP-complete。有理秩二半正定補全也有多項式時間的符號驗證器。固定四階以上是 $\exists\mathbb R$-complete。 | [PDF](sparse-realization-complexity.pdf) · [原稿](sparse-realization-complexity.tex) · [Lean](SparseRealizationComplexity.lean) · [證書驗證器](rational_planar_gram.py) |

A 的 Lean 核對混合改動響應、由範數等式推出的雙特徵值分解、隱藏改動的秩一障礙、雙側構造，以及對稱側下界 $9^n+1$ 的張量證書。完整的投影與最小秩刻畫寫在論文。B 核對成對電壓、精確誤差區間和核空間交集界。隨機嵌入與有限體構造寫在論文。C 核對行列式消去、一維 Gram 條件、中心錨點、加倍電路的奇模態，以及利用特徵標正交性分離相位的步驟。複雜度歸約和符號證書的正確性在論文證明。[有理數驗算](sparse-extensions-verification.json)

使用專案的 Lean 與 Python 環境，從 Repo 根目錄執行。

```sh
lake build HiddenPairRealizations SchlafliGap ApproximateSparseEdits SparseRealizationComplexity
lake env lean -DwarningAsError=true research/ProofAudit.lean
python -B research/path-solve/verify_sparse_extensions.py | diff -u research/path-solve/sparse-extensions-verification.json -
```

試驗使用 IBM PG1 和 PG2 的正電阻子圖，並替每個節點加上接地電導。每張圖對兩種改動數各抽 256 組。129 維模型在這批查詢中的最大電壓誤差為 3.14%，而變化量的最大相對誤差為 42.12%。[資料集](https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpgbench.html) · [原始結果](sparse-sketch-ibm.json)

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B research/path-solve/benchmark_sparse_sketch.py /path/to/ibmpg1.spice.bz2 /path/to/ibmpg2.spice.bz2
```

## 每次只改一條或兩條邊時，模型最少需要幾個變數

如果只有指定的配對可以一起改，每個允許的配對就固定了兩個改動方向的內積。當每條支路單獨改動都能影響讀值時，使用對稱矩陣、在同一端口注入和讀取的模型，其最小維度恰好是這個半正定 Gram 矩陣補全的最小秩。即使電路只是帶有可調中心接地支路的星形，判斷四個變數夠不夠也是 $\exists\mathbb R$-complete。開頭的星形例子推廣到 $m$ 條支路時，若允許任意配對，最少需要 $m$ 個變數，這個下界也適用於非對稱仿射模型。[論文原稿](sparse-edits.tex) · [低秩補全的先行研究](https://arxiv.org/abs/1203.6602) · [雙負載量測的先行研究](https://arxiv.org/html/2403.08074#S3.SS1)

基準 Gram 圖把內積非零的改動方向連起來。每次最多增加 $k$ 條邊的電導時，能出現的電壓改變所張成的空間，恰好由圖上距離輸入敏感邊少於 $k$ 步的改動方向產生。要讓指定讀值改變，最少要改 $1+\operatorname{dist}(R,Q)$ 條邊，其中 $R$ 和 $Q$ 分別是輸入和讀值直接感受到的改動。每條邊也可固定使用一個正的改動幅度。[改動預算證明](SparseEdits.lean)

第二版納入 GPT-6.2 Astra 的獨立證明與文獻核查，記錄初版所引叉積歸約的反例，並以巢狀 Clifton 圖從有界實數算術重證三維正交圖的困難度。低秩 Gram 補全和配對耦合辨識已有先行結果，本次查核未找到同一個指定配對的精確最小維度定理。 [有界實數算術](https://arxiv.org/pdf/1704.06969#page=11) · [巢狀 Clifton 圖](https://doi.org/10.22331/q-2020-08-14-308)

CG-Open16 整合稿納入本篇的有界算術歸約，再用擬陣證明相異射影方向版本的困難性。也處理相異單位向量與任意長度等座標讀法。[三維正交嵌入](../orthogonal-embeddability/README.zh-TW.md)

Lean 4 核驗從有界實數算術到四維星形電路判定的完整歸約，包含巢狀 Clifton 圖、算術構件、雙向等價，以及建圖所需的頂點與配對清單規模。當每條支路的基準電導都是正值 1，困難度歸約也成立。對有理數接地網路，若基準矩陣正定且每項改動可單獨觀測，也核驗了與二次方程可行性的等價。論文引用 ETR-INV 的既有困難度定理，並說明執行時間的位元複雜度。有理數驗算涵蓋 192 個條數預算、84 個向下封閉的改動族與 28 個最少改動數。[困難度證明](SparseEditHardness.lean) · [正基準電導](PositiveStar.lean) · [有理數基準矩陣](PhysicalAffine.lean) · [有理數驗算](sparse-edits-verification.json)

使用專案的 Lean 與 Python 環境，從 Repo 根目錄執行下列指令。[環境安裝](../../README.zh-TW.md#重跑整個專案)

```sh
lake build SparseEditHardness PositiveStar
python -B research/path-solve/verify_sparse_edits.py \
  | diff -u research/path-solve/sparse-edits-verification.json -
```

## 大型網路的快速重複求解

固定一張路網或電路圖。每輪只在少數節點改變輸入，也只想讀少數節點的答案。這個求解器先把無岔路的長段縮成一條等效邊，每輪只解縮小後的圖，再直接算出指定的途中點。數學上求的是同一組方程的答案。

## 重跑環境

依 [專案說明](../../README.zh-TW.md) 啟用 Python 3.12 實驗環境。下列指令從本資料夾執行。效能比較使用一個數值運算執行緒。

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 OMP_DYNAMIC=FALSE VECLIB_MAXIMUM_THREADS=1
```

原生比較用 conda-forge 套件。可安裝 [Miniforge](https://github.com/conda-forge/miniforge) 取得 Mamba，也可設定 `MAMBA=micromamba` 使用 PATH 裡的 [Micromamba](https://mamba.readthedocs.io/en/stable/installation/micromamba-installation.html)。請在執行實驗的同一個終端機輸入以下指令。

```sh
native_build="$(mktemp -d)"
native_prefix="$native_build/suitesparse"
"${MAMBA:-mamba}" create -y -p "$native_prefix" --override-channels -c conda-forge \
  'libcholmod=5.3.1' 'mumps-seq=5.8.2' 'libblas=*=*openblas'
scenario_library="$(bash build-native.sh scenario "$native_prefix" "$native_build")"
review_library="$(bash build-native.sh review "$native_prefix" "$native_build")"
```

可用 `CC` 與 `CXX` 指定編譯器。若只需要 `scenario` 介面，可直接使用已安裝 CHOLMOD 5.3.1 的目錄。小型 Python 驗證在編譯原生介面前後都能執行。

## 延伸研究｜多條電阻一起變動

若一條走廊的內部沒有指定注入點或觀察點，走廊內所有電阻的改動都可併成兩端的 $2\times2$ 更新。需要查內部時，只把該次用到的位置加回求解。原型讓長走廊用樹重算受影響的片段，短而密集的片段直接掃描，並支援把導電值設為零。 [延伸論文](corridor-scenarios.pdf) · [XeLaTeX](corridor-scenarios.tex) · [求解器](corridor_scenarios.py)

IBM PG1 正電阻子圖每輪改 256 條電阻，預設方法中位數約 29.8 微秒。重用相同骨架的短走廊重掃約 29.2 微秒，CHOLMOD 預先分解後做多秩更新約 305 微秒，預先快取的逐邊 Woodbury 約 1,395 微秒。另有 100,000 節點長走廊對照。每輪改 512 條邊，預設方法比共用骨架的逐區間掃描快 5.45 倍，比逐段跳過未改區間快 1.44 倍。原始比利時路網有 1,441,295 個頂點，每輪改 512 條邊的中位數約 46.2 微秒。實驗採正接地線性模型，改動與電流為合成情境。 [主實驗 JSON](scenario-results.json) · [重跑與百萬節點實驗](scenario-repeat.json) · [IBM 原始資料](https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpgbench.html)

96 組小圖情境用有理數解完整方程式。另有一個弱接地案例，精確分辨斷路與很小的非零導電值，兩者的 binary64 加法更新同樣四捨五入為 $-1$。Lean 4 證明任意長度的走廊可壓縮成端點能量，並證明更新矩陣的秩不超過受影響的端點數。全網路接合與時間界限的證明收在 PDF。 [數值驗證](corridor-verification.json) · [驗證器](verify_corridor_scenarios.py) · [Lean 原始碼](CorridorMerge.lean)

這組指令重跑小圖驗證、比較三種走廊方法，並編譯論文。

```sh
python -B verify_corridor_scenarios.py
python -B benchmark_scenarios.py --control 100000 --trials 48 --seed 28123
xelatex -halt-on-error corridor-scenarios.tex
xelatex -halt-on-error corridor-scenarios.tex
```

完整測試使用上面編譯的 CHOLMOD 介面。路網下載後可用相鄰的 `road-routing/prepare.py` 轉成原始拓撲的二進位邊表。

```sh
scenario_data="$(mktemp -d)"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg1.spice.bz2 -o "$scenario_data/ibmpg1.spice.bz2"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg2.spice.bz2 -o "$scenario_data/ibmpg2.spice.bz2"
curl -fL https://nrvis.com/download/data/misc/luxembourg_osm.zip -o "$scenario_data/luxembourg_osm.zip"
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o "$scenario_data/belgium_osm.zip"
python ../road-routing/prepare.py "$scenario_data" "$scenario_data" --datasets luxembourg_osm belgium_osm
python -B benchmark_scenarios.py --cholmod-library "$scenario_library" \
  --trials 48 --seed 28123 --full-checks 2 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin"
python -B benchmark_scenarios.py --cholmod-library "$scenario_library" \
  --cholmod-backbone --native-reference --trials 24 --seed 28147 --full-checks 1 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/belgium_osm.bin"
```

Lean 核對從數學 Repo 根目錄執行 `lake build CorridorMerge`。

## 新結果｜同一區塊可同時改許多分岔邊

固定區塊外部的網路並先消去一次。之後可以精確重算區塊內的任意一批已登錄電阻，包括斷路，也可以在區塊內指定注入與觀察點。IBM PG2 的實驗區塊有 480 個內部頂點，其中 437 個的度數至少為三。每輪 768 條改動的查詢中位數是 165.7 微秒，同區塊 CHOLMOD 多秩更新是 1,005.4 微秒。每輪只有一條改動時，多秩更新較快。另用 1,441,295 個節點的比利時路網比較完整重算。 [新論文 PDF](branching-patches.pdf) · [原稿](branching-patches.tex) · [主實驗](patch-results.json) · [第二個種子](patch-repeat.json)

新定理給出了整個情境族共用的最小影響空間。對一般正導電值，它的維度由兩個收縮圖共用的生成森林決定，可用圖擬陣交集計算。森林與對應的邊分割分別核對下界和上界。Lean 4 核驗消去區塊外部的等價性、固定空間分解、正定情境的秩等式，以及不同單項式係數的非抵消條件。 [求解器](patch_scenarios.py) · [圖論證書程式](intervention_rank.py) · [驗證](patch-verification.json) · [Lean](PatchRank.lean)

沿用前一節的資料與 CHOLMOD 介面，資料須包含比利時路網。

```sh
python -B verify_intervention_rank.py
python -B benchmark_patches.py --library "$scenario_library" --trials 24 --seed 84213 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin" "$scenario_data/belgium_osm.bin"
python -B benchmark_patches.py --library "$scenario_library" --trials 12 --seed 84241 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" --roads "$scenario_data/belgium_osm.bin"
```

從數學 Repo 根目錄執行 `lake build PatchRank` 核對 Lean 證明。

## 延伸研究｜混合求解與輕量路由

少量改動走稀疏增量更新，大量改動重新分解局部系統。求解器可先存好兩種參考版本。下界版本取每條邊的最低允許電導，同一族裡的更新只需往上加。眾數版本保留每條邊最常見的值。查詢會用事先算好的差異數，跳過與這次請求差太遠的版本。 [論文 PDF](hybrid-patches.pdf) · [原稿](hybrid-patches.tex) · [求解器](hybrid_patches.py) · [Lean 4](PatchReferences.lean)

IBM PG2 的兩輪混合工作量中，混合法每次平均 79.9–86.7 微秒，原先只用一個參考版本的路由為 147.5–157.3 微秒，快 1.82–1.85 倍。比利時路網快 1.71–1.73 倍，PG1 相較最快單參考策略快 1.11–1.12 倍。PG2 從已縮減的區塊算起，約 373–401 次查詢可攤回新增準備成本。若單參考路由已校準，約需 84–91 次。兩輪的 PG2 第 95 百分位耗時，混合法為 167.8–181.2 微秒，單參考路由為 167.9–174.1 微秒。計時包含路由成本，原始拓撲上的改動和電流均為合成。 [主實測](hybrid-results.json) · [重跑](hybrid-repeat.json)

下界版本可限制更新表示所引入的相對能量誤差。在所有逐邊下界中，它讓每個情境要更新的邊集合最小。兩節點測試中，從電導 1 出發，斷路和電導 $2^{-56}$ 會四捨五入成相同的差值。下界版本可分辨兩者，求出電壓 1 與 $8/9$。另用有理數完整求解核對了 128 組局部情境。電壓門檻預篩在 PG2 每輪 144 組查詢中，能先淘汰 35–38 組。原先的陣列版預篩放入流程後，這組工作量的平均決策時間多了 2.5–3.1 微秒。 [數值驗證](hybrid-verification.json) · [預篩實驗](hybrid-screening.json)

沿用前面的 Ubuntu／macOS 環境、CHOLMOD 介面，以及備好的 IBM 與比利時資料。Ubuntu 24.04 另可重跑數值驗證和 24 組 PG2 測試，兩者均已驗證。下列指令從本資料夾執行，Lean 建置從 Repo 根目錄執行。

```sh
python -B verify_hybrid_patches.py --library "$scenario_library"
for seed in 94127 94211; do
  python -B benchmark_hybrid_patches.py --library "$scenario_library" --seed "$seed" \
    --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
    --roads "$scenario_data/belgium_osm.bin" > "$native_build/hybrid-$seed.json"
  python -B screen_hybrid_patches.py --library "$scenario_library" --seed "$seed" \
    --ibm "$scenario_data/ibmpg2.spice.bz2" > "$native_build/screen-$seed.json"
done
python -B render_hybrid_report.py | diff -u hybrid-report.tex -
```

執行 `lake build PatchReferences` 核對下界版本、路由排除規則與電壓範圍。

### 加速路由判定與電壓預篩

原生路由用請求實際改寫的邊更新差異數與可用性。原生預篩直接用少數電流注入點算電壓界。用 `build-native.sh` 重編情境函式庫即可使用。兩輪 PG2 逐筆核對，求解器選擇、電導差值與預篩判定一致。平均選擇時間從 8.1–8.2 降到 5.0 微秒，預篩從 12.2–12.5 降到 5.9 微秒。用加速後的路由逐筆求解平均 80.7–83.7 微秒。先做原生預篩，平均降到 72.8–75.4 微秒，第 95 百分位從 172.0–172.7 增至 177.6–178.9 微秒。 [對照量測與驗證](fast-decisions.json)

在上方的預篩指令加上 `--compare-native` 可重跑對照。

## 共用倍率的快速求解與 AMPS 比較

[論文 PDF](shared-scale-patches.pdf) · [Lean 4](PatchTemplates.lean) · [求解器](template_patches.py) · [AMPS 對照](amps_baselines.py) · [第一輪數據](amps-run-117031.json) · [第二輪數據](amps-run-117089.json) · [有理數驗證](template-verification.json)

即使只讀一點電壓，精確的仿射求解器仍可能需要保留全部改動維度。手稿將先行定理應用於可獨立調整的電導。改動邊的基準 Green 矩陣中，同時和輸入、輸出耦合的分量，各自貢獻其改動秩。把兩個端口納入同一個行列式後，Al Ahmadieh 的不可約判準可證明該分量的分母無法約掉。Corfmat 與 Morse 的結構可控性判準也能推出相同下界，見 Liu 與 Morse 的命題 3。 [Al Ahmadieh](https://arxiv.org/pdf/2309.00806#page=11) · [Corfmat 與 Morse](https://doi.org/10.1109/TAC.1976.1101135) · [Liu 與 Morse](https://arxiv.org/pdf/1707.08243#page=7)

手稿也給出有限個最短路徑電壓見證。Lean 4 核對路徑見證、略過不可見分量的規則、仿射行列式的次數上界，以及共用倍率與個別改動的精確還原。分母因子和最小維度的其餘推導收錄在手稿。

一口氣把 512 條邊乘上同一個倍率時，可以預先分解區塊，每次只為少數個別改動解方程。在 IBM PG2 電阻拓樸上，沒有個別改動時，延遲中位數相較最快基準快 7.04–7.47 倍。有四項個別改動時快 2.93–2.99 倍。八個基準包含四種選擇性輸出的 AMPS 實作與快取版。PG2 有 64 項個別改動時，區塊重分解較快。PG1 有四項改動時便超過共用倍率法，兩張拓樸的獨立改動測試也由既有方法勝出。改動和電流是合成資料。

從本目錄沿用上面準備的原生函式庫與 IBM 資料。

```sh
python -B verify_template_patches.py --library "$scenario_library"
for seed in 117031 117089; do
  python -B benchmark_amps.py --seed "$seed" --library "$scenario_library" \
    --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
    > "$native_build/amps-$seed.json"
done
python -B render_amps_report.py | diff -u shared-scale-results.tex -
```

## 原始路網與選擇性 CHOLMOD

每輪指定 32 個輸入、讀 64 個節點。比利時、荷蘭與盧森堡都沿用原始拓撲和每個節點的同一接地值。CHOLMOD 以稀疏輸入與指定輸出點直接做三角求解。MUMPS 分別測了稀疏右端項與指定逆矩陣元素。表中是 Apple M2 單執行緒第一輪的查詢中位數，單位為毫秒。

| 原始路網 | 節點 | CHOLMOD 選擇性 | Kron＋完整回填 | Kron＋逐對 | Kron＋兩趟掃描 |
|---|---:|---:|---:|---:|---:|
| 盧森堡 | 114,599 | 0.103 | 0.471 | 0.086 | 0.089 |
| 比利時 | 1,441,295 | 0.660 | 5.137 | 0.595 | 0.590 |
| 荷蘭 | 2,216,688 | 0.613 | 8.660 | 0.529 | 0.524 |
| 德國 | 11,548,845 | 2.174 | 42.518 | 2.202 | 2.166 |

兩輪中，比利時的兩趟掃描版相對選擇性 CHOLMOD 快 1.08–1.12 倍，荷蘭快 1.05–1.17 倍。把三種回填的首次編譯成本算進去，這兩張百萬節點路網估計約 2.3 萬到 7.4 萬次查詢回本。

德國測了兩輪選擇性 CHOLMOD 和三種 Kron 版本。完整回填每次約 42 毫秒。兩趟掃描為 2.153–2.166 毫秒，選擇性 CHOLMOD 為 2.174–2.223 毫秒，兩者接近。

NetworKit LAMG 在盧森堡、比利時、荷蘭分別為 10.8、277.8、512.0 毫秒，達到設定的相對殘差門檻 $10^{-10}$。和同批選擇性 CHOLMOD 的讀值相比，最大絕對差約為 $6.9\times10^{-11}$。

三種 Kron 版本共用同一核心矩陣、分解與邊界回復。均勻取點時，比利時與荷蘭每輪 100 次查詢只有 0–4 次在同一路徑同時有輸入與讀取點，逐對法和兩趟掃描的總時間很接近。把輸入和讀取點集中在實際路網的同一條長路徑時，兩趟掃描的**局部回填**快 2.4–2.6 倍，選擇性 CHOLMOD 的**整次查詢**仍較快。人工控制組在 65,537 節點的長鏈上各放 2,048 個輸入與輸出點，掃描相對逐對法快約 76–77 倍，這一組只計回填。

- [兩輪原始路網與消融結果](review-results.json) · [獨立重跑](review-repeat.json)
- [德國原始路網](review-germany.json) · [德國重跑](review-germany-repeat.json) · [NetworKit LAMG 基準](review-lamg.json)

## SuperLU 與受控細分實驗

每輪指定 32 個輸入、讀 64 個節點。下表是 Apple M2 上的第一輪中位數，基準採用兩種 SuperLU 排序中較快的一種。兩邊都重用矩陣分解。

| 圖的來源 | 節點數 | 保留節點 | 完整求解 | 路徑求解 | 加速 |
|---|---:|---:|---:|---:|---:|
| 明尼蘇達原始路網 | 2,642 | 1,204 | 62.3 µs | 53.3 µs | 1.17 倍 |
| 美國西部原始電網拓撲 | 4,941 | 3,285 | 113.6 µs | 99.2 µs | 1.14 倍 |
| 盧森堡原始路網 | 114,599 | 16,905 | 2.188 ms | 0.471 ms | 4.645 倍 |
| 電網拓撲，每條邊人工細分成 64 段 | 420,363 | 3,285 | 5.308 ms | 0.158 ms | 33.70 倍 |

另一個 Python 行程重跑，盧森堡為 4.705 倍、細分電網為 34.62 倍。兩輪各有 9 組，每組 180 次計時查詢。和兩種完整求解比較，最大誤差以該次輸出的最大絕對值正規化，約為 $1.77\times10^{-11}$。

盧森堡第一次建表與分解用時 28.9 ms，完整求解的建表與分解用時 57.7 ms。把首次編譯 Numba 的時間也算進去，依兩輪實測估算，盧森堡約在 638–659 次查詢回本。圖結構、權重或接地變動時，需要重建分解。

## 證明涵蓋的條件

方程是加了接地項的加權圖拉普拉斯。邊權為正，每個連通分量至少有一個正接地項。只要保留節點和查詢大小固定，把路徑再拉長也不會增加逐點求解的工作。核心圖求解以外，每次的成本是建立核心右側向量，以及依路徑位置排序和掃過這次的輸入與讀取點。

Kron 化簡、消去度數為二的節點、三對角逆矩陣公式都有先例。這份實作把它們接到同一個介面，支援每輪更換路徑內部的輸入與輸出點，並證明每次查詢可以跳過未指定的途中點。技術報告列出公式、兩趟掃描的證明、基準限制和文獻。

- [PDF 技術報告](note.pdf)
- [完整計時](benchmark-results.json)與[重跑結果](benchmark-repeat.json)
- [驗證紀錄](verification.json)

## 本機重跑

核心 API 在 `path_solver.py`。`verify.py` 不需下載資料，會比較 23 個直接計算的 Schur 補和 392 次查詢，包含極長路徑、環、重複索引與不連通圖。

```sh
python -B verify.py
```

```python
import numpy as np
from scipy.sparse import diags
from path_solver import PathSolver

# 0 — 1 — 2 — 3, with a unit ground conductance at every vertex
adjacency = diags([np.ones(3), np.ones(3)], [-1, 1], shape=(4, 4), format="csr")
solver = PathSolver(adjacency, ground=1.0)
print(solver.solve_selected(sources=[1], values=[1.0], targets=[2, 3]))
# [0.19047619 0.09523810]
```

基準使用原始拓撲，原始邊導通量設為 1，再以腳本建立接地問題與對照用的細分圖。三個公開資料可各下載一次留在本機。

```sh
mkdir -p data
curl -fL https://raw.githubusercontent.com/dgleich/matlab-bgl/master/graphs/minnesota.mat -o data/minnesota.mat
curl -fL https://public.websites.umich.edu/~mejn/netdata/power.zip -o data/power.zip
curl -fL https://nrvis.com/download/data/misc/luxembourg_osm.zip -o data/luxembourg_osm.zip
python -B benchmark.py --data-dir data > local-results.json
```

可用 `--datasets luxembourg_osm --lengths 1` 單跑原始盧森堡路網。

### 原生 CHOLMOD 與 MUMPS 基準

沿用上面編譯的 CHOLMOD 與 MUMPS 介面。`data/` 沿用上面的盧森堡資料。原始路網測試用不同批次的查詢順序，讓各方法連續處理自己的查詢。

```sh
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o data/belgium_osm.zip
curl -fL https://nrvis.com/download/data/misc/netherlands_osm.zip -o data/netherlands_osm.zip
python -B verify.py --library "$review_library"
python review_benchmark.py --data-dir data --library "$review_library" \
  --inverse-on luxembourg_osm belgium_osm netherlands_osm > local-review.json
```

加入 `--seed 8713` 可重跑第二組查詢。德國一組以選擇性 CHOLMOD 比較三種 Kron 版本。

```sh
curl -fL https://nrvis.com/download/data/dimacs10/inf-germany-osm.zip -o data/inf-germany-osm.zip
python review_benchmark.py --data-dir data --library "$review_library" \
  --datasets germany_osm --selected-only --no-control --corridor-queries 0 > local-germany.json
```

### NetworKit LAMG

LAMG 用額外的接地節點表示同一組方程，求解後從輸出值扣除該接地節點的解。指定的 NetworKit 套件可用於 Linux x86-64、Linux ARM64 與 Apple Silicon。以下指令會編譯介面並重跑三張原始路網的比較。

```sh
lamg_prefix="$native_build/lamg"
"${MAMBA:-mamba}" create -y -p "$lamg_prefix" --override-channels -c conda-forge 'libnetworkit=11.2.1'
mkdir -p "$native_build/tlx"
curl -fL https://codeload.github.com/tlx/tlx/tar.gz/2dd63ab839909f0b43cd02108a1869c4670b2c8e \
  -o "$native_build/tlx.tar.gz"
tar -xzf "$native_build/tlx.tar.gz" --strip-components=1 -C "$native_build/tlx"
lamg_library="$(bash build-native.sh lamg "$lamg_prefix" "$native_build" "$native_build/tlx")"
python lamg_benchmark.py --data-dir data --library "$review_library" \
  --lamg-library "$lamg_library" --datasets luxembourg_osm belgium_osm netherlands_osm \
  > local-lamg.json
```

從已收錄的結果重建圖與表，執行 `python report_assets.py`、`python review_assets.py`，再以 `xelatex note.tex` 編譯兩次。

## Zenodo DOI

- Optimal Approximate Realizations under Sparse Edits · [10.5281/zenodo.24682499](https://doi.org/10.5281/zenodo.24682499)
- Exact Conductance Scenarios in Branching Network Patches · [10.5281/zenodo.24682510](https://doi.org/10.5281/zenodo.24682510)
- Fast Exact Conductance Scenarios on Corridors · [10.5281/zenodo.24682518](https://doi.org/10.5281/zenodo.24682518)
- Exact Affine Realizations under Sparse Interventions · [10.5281/zenodo.24682532](https://doi.org/10.5281/zenodo.24682532)
- Hybrid Voltage Solves with Conductance References · [10.5281/zenodo.24682552](https://doi.org/10.5281/zenodo.24682552)
- Selected Laplacian Solves on Long Graph Paths · [10.5281/zenodo.24682560](https://doi.org/10.5281/zenodo.24682560)
- Exact Conductance Sweeps and Affine State Size · [10.5281/zenodo.24682574](https://doi.org/10.5281/zenodo.24682574)
- Affine Realizations under Sparse Conductance Edits · [10.5281/zenodo.24682382](https://doi.org/10.5281/zenodo.24682382)
- Complexity of Minimum-Dimensional Sparse Realizations · [10.5281/zenodo.24682594](https://doi.org/10.5281/zenodo.24682594)
