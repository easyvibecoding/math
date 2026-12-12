# Math

[English](README.md) · 繁體中文 · [Zenodo DOI 清單](research/zenodo-dois.md) · [論文起稿流程](AGENTS.md#起稿與早期核對)

[![Research checks](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

數學研究的長期工作區。每個本機研究題目有一個資料夾，可從裡面的 README 找到手稿、證明、實驗結果和重跑指令。

## 研究

[多階段研究整合](research/integration-workflow/README.zh-TW.md) · [秩四驗收案例](research/rank-four-segment-orders/integration/README.zh-TW.md)

[同機低負載效能重測](research/benchmark-replay/README.zh-TW.md)

[Pi 數學提示、重試與工具研究](research/pi-math-context/README.zh-TW.md)

[B–F 軌延伸研究](research/six-track-followups-2026-12-03/README.zh-TW.md)

[十二月研究延伸](research/value-ranked-extensions-2026-12-03/README.zh-TW.md)

| 題目 | 成果與驗證 |
|---|---|
| [輸入域擴大揭露的表徵碰撞](research/representation-collisions/README.zh-TW.md) | 固定 ReLU 編碼器，精確定位碰撞臨界值，並比較最壞誤差、分布錯誤率與讀出的可恢復範圍。 [論文](research/representation-collisions/note.pdf) · [Lean](research/representation-collisions/RepresentationCollisions.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854129) |
| [整數 ReLU 網路的有限插值](research/four-problem-screening-2026-12-02/README.zh-TW.md) | 第一隱藏層固定後，仍可用第二層擬合滿足相容條件的有限有理資料表。這給出以有限點評估判定整數 MAX 問題的界線。 [論文](research/four-problem-screening-2026-12-02/finite-interpolation.pdf) · [Lean](research/four-problem-screening-2026-12-02/AxisLinearPatches.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854141) |
| [CG-Open15 與無三角幾何三配置](research/cg-open15/README.zh-TW.md) | 最短環長至少 8 的連通三正則二分圖，可在單側誤差的隨機多項式時間判定忠實實現。有解時，座標可取在至多二次的實數域。 [主論文](research/cg-open15/cycle-flex.pdf) · [完整四邊形情形](research/cg-open15/quadrilateral-ports.pdf) · [Lean 與重跑](research/cg-open15/README.md#replay) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854000) · [四邊形 DOI](https://doi.org/10.5281/zenodo.24854120) |
| [實三維 Kochen–Specker 集合的十一基底下界](research/ks-and-segment-continuation-2026-12-03/ks30/README.zh-TW.md) | Lean 核對的貪婪整理與兩套精確球面計算，統一涵蓋任意至多十組基底，包含共用射線。 [修訂論文](research/ks-and-segment-continuation-2026-12-03/ks30/eleven-bases.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.24855313) |
| [同一張圖上任意大的兩段著色數差距](research/simultaneous-colouring-gaps/README.zh-TW.md) | 同一張連通圖的兩段差距都能超過指定值。Lean 驗證定理 1，書面構造另能精確指定兩段差距。 [論文](research/simultaneous-colouring-gaps/paper.pdf) · [Lean](research/simultaneous-colouring-gaps/GapTheorem.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119634) |
| [刪去任一邊即消失的平面著色差距](research/planar-conflict-gap/README.zh-TW.md) | 18 點、38 邊的平面圖實現 (3,3,4)，任刪一邊得到 (3,3,3)。Lean 驗證原圖三個數值。 [論文](research/planar-conflict-gap/paper.pdf) · [Lean](research/planar-conflict-gap/PlanarGap.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119650) |
| [四個左點的完全二分圖分離列表門檻](research/separated-list-thresholds/README.zh-TW.md) | 列表可不等長，並給出一般左側大小的兩個最高有限門檻。Lean 涵蓋部分圖論與算術結果。 [論文](research/separated-list-thresholds/paper.pdf) · [Lean](research/separated-list-thresholds/ListThresholds.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119660) |
| [完全二分圖的列覆蓋與適應列表著色](research/bipartite-row-covers/README.zh-TW.md) | K(q+1,n) 的適應門檻是 q^q − (q−1)^q。Lean 驗證 K(4,n) 普通與適應列表的三色無解門檻為 19。 [論文](research/bipartite-row-covers/paper.pdf) · [Lean](research/bipartite-row-covers/RowCovers.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119666) |
| [一致超圖的分離與適應列表著色差距](research/uniform-hypergraph-gap/README.zh-TW.md) | 每種至少二階的一致超圖都能在充分大的分離數下指定任意固定正差距。Lean 核對根群與副本的界。 [論文](research/uniform-hypergraph-gap/paper.pdf) · [Lean](research/uniform-hypergraph-gap/HyperGap.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119679) |
| [完全二分圖 K(4,n) 的單一衝突著色數](research/k4n-single-conflict/README.zh-TW.md) | 右側至少要有 17 個頂點才可能讓三色無解。Lean 驗證所有 n 的三色門檻。[論文](research/k4n-single-conflict/paper.pdf) · [Lean](research/k4n-single-conflict/K4nConflict.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25116874) |
| [完全圖的單一衝突著色與適應列表著色](research/single-conflict-complete-graphs/README.zh-TW.md) | 兩種著色數在 $K_6,K_7,K_8$ 上依序是 3、3、4。$K_8$ 的明確反例通過兩種語義的 Lean 驗證。 [論文](research/single-conflict-complete-graphs/paper.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24855396) |
| [最大度數八的嚴格線段表示](research/strict-segment-degree-eight/README.zh-TW.md) | 以輔助點對強迫共線，證明三均勻、最大度數八的超圖仍具有完整的實數存在理論複雜度。 [論文](research/strict-segment-degree-eight/paper.pdf) |
| [秩四線段表示的交點順序](research/rank-four-segment-orders/README.zh-TW.md) | 秩至多四、點度數至多二的非嚴格辨識屬 P。 [定稿](research/rank-four-segment-orders/three-contact-cuts/pairing-caps/paper.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24961301) · [交點順序化約](research/rank-four-segment-orders/paper.pdf) |
| [三維正交實現的平面障礙](research/orthogonal-cycle-obstructions/README.zh-TW.md) | 在最大度數至多四的平面圖上，實數與複數三維正交實現都有任意大的極小障礙。刪掉內圈任一邊即可用有理射線實現。[論文](research/orthogonal-cycle-obstructions/paper.pdf) · [Lean 4](research/orthogonal-cycle-obstructions/OrthogonalCycleObstructions.lean) |
| [平面正交障礙的誤差下界](research/orthogonal-cycle-stability/README.zh-TW.md) | 固定射線分離度後，偶環的最小誤差是三次方量級，奇環是線性量級。Lean 核驗所有邊可擾動時的實三維三次方界。[論文](research/orthogonal-cycle-stability/paper.pdf) |
| [Tiny BERT 的可重播分類證書](research/tiny-bert-certificates/README.zh-TW.md) | 固定兩個模型輸入和一條共享嵌入擾動方向，精確重算分類分數差。 |
| [窄版 ReLU 網路的驗證與零點計數](research/narrow-relu-verification/README.zh-TW.md) | 在整段區間，寬度二的零點判定在 P，寬度三是 NP 完全。四種係數已足以讓寬度三的孤立零點計數成為 #P 完全。[論文](research/narrow-relu-verification/paper.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.25007525) |
| [寬度三 ReLU 的孤立零點計數](research/width-three-relu-counting/README.zh-TW.md) | 四種整數係數已足以在整個連續區間精確編碼子集和計數。 [論文](research/width-three-relu-counting/paper.pdf) |
| [秩二 Gram 補全的可驗證近似](research/rank-two-gram-approximation/README.zh-TW.md) | 固定精度下最大度數 2 可多項式近似，度數 3 已有 NP-hard 誤差空隙。串並聯圖有可驗上下界。 [論文](research/rank-two-gram-approximation/paper.pdf) |
| [強制無理座標的十三頂點圖](research/perles-orthogonality/README.zh-TW.md) | 邊正交與忠實正交的全域最小值都是 13，二分圖的最小值是 18。 [構造](research/perles-orthogonality/paper.pdf) · [全域下界](research/perles-orthogonality/minimum/paper.pdf) |
| [25 射線的 KS 集至少需要十一組基底](research/real-ks-ten-bases/README.zh-TW.md) | 優先選共享射線，再算可用基底對，排除十基底的全部情形。 [論文](research/real-ks-ten-bases/paper.pdf) |
| [二退化圖的有理正交實現空間](research/planar-orthogonal-elimination/README.zh-TW.md) | 非空實現空間光滑且有理，判定位於 RP，並精確檢查至 14 頂點的平面二分無四環圖。 [論文](research/planar-orthogonal-elimination/paper.pdf) |
| [實三維 Kochen–Specker 集的基底下界](research/real-ks-basis-bound/README.zh-TW.md) | 球面選取法證明任何實三維 KS 集至少需要十組完整基底，恰好十組時還須滿足正交邊數條件。[論文](research/real-ks-basis-bound/paper.pdf) · [Lean 4](research/real-ks-basis-bound/BasisBound.lean) |
| [最大度數四的三維正交實現空間](research/degree-four-orthogonal-singularities/README.zh-TW.md) | 給出 24 與 143 頂點的有理交叉奇點。局部概形普適性可由有限、連通、二分、無四環且最大度數四的圖實現。論文也證明度數三的障礙。 [論文](research/degree-four-orthogonal-singularities/paper.pdf) · [Lean 4](research/degree-four-orthogonal-singularities/prior-matroid/MatroidNode.lean) · [Zenodo v3](https://doi.org/10.5281/zenodo.24854215) |
| [三維複數投影的強滿足性](research/qutrit-satisfiability/README.zh-TW.md) | 三能階投影的強滿足性為 $\exists\mathbb R$ 完全。歸約使用顯式秩一模板與 Hermitian 實數檢查。[論文](research/qutrit-satisfiability/paper.pdf) · [Lean 4](research/qutrit-satisfiability/QutritSatisfiability.lean) |
| [零邊秩三 PSD 補全的度數四分界](research/degree-four-psd/README.zh-TW.md) | 度數至多三時，只有 $K_4$ 分量會阻止補全。在連通且最大團大小為三的四正則圖上，問題為 $\exists\mathbb R$ 完全。[論文](research/degree-four-psd/paper.pdf) · [Lean 4](research/degree-four-psd/DegreeFourPSD.lean) |
| [寬度二 ReLU 驗證的輸入域分界](research/width-two-relu/README.zh-TW.md) | 在有理多面體輸入域上的精確驗證在 P，有限四進位數字域上的零點判定則為 NP-complete。[論文](research/width-two-relu/paper.pdf) · [Lean 4](research/width-two-relu/WidthTwoReLU.lean) |
| [降低 Tiny BERT 隱藏表徵精度，何時會碰撞？](research/representation-quantization/README.zh-TW.md) | 固定編碼器與 908 筆測試資料。論文給出合併量化格後必錯筆數的精確增量，Lean 核對必錯下限與粗化的單調性。 [工作稿](research/representation-quantization/note.pdf) · [跨論文證明鏈](research/claim-index.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24854231) |
| [文字分類穩定性檢查器](research/verification-representations/neural/sentiment-stability/README.zh-TW.md) | 用本機 Tiny BERT 檢查指定的影評替換，找出使分類翻轉的最少改動，並在預算用完時回報覆蓋範圍。 |
| [可驗證的耦合 attention](research/verification-representations/neural/coupled-attention/README.zh-TW.md) | 邊權圖可用精確矩陣與逐邊證書，保留共享關係的 Taylor 包絡在每題 31 盒內判定 36 題中的 34 題。 [論文](research/verification-representations/neural/coupled-attention/paper.pdf) · [Lean 4](research/verification-representations/neural/coupled-attention/CoupledAttention.lean) · [唯一最小值證書](research/verification-representations/neural/coupled-attention/minimum/README.zh-TW.md) |
| [弱交互作用 Craig 插值的幾何穩定性](research/verification-representations/dobrushin/geometry/README.zh-TW.md) | 對可容許 $SU(5)$ 背景上的指定規範不變四次作用，耦合維持固定時，反覆細化的 Berry 比較電流仍絕對收斂。 [論文](research/verification-representations/dobrushin/geometry/paper.pdf) · [Lean 4](research/verification-representations/dobrushin/geometry/CraigGeometry.lean) · [自由譜隙證書](research/verification-representations/craig/free_gap.md) |
| [把難驗證的問題換成驗得完的表示](research/verification-representations/README.zh-TW.md) | 重現並收緊 Craig 自由譜隙，實測神經門檻證書，並驗證週期電路局部修改後的指定電壓。 [研究報告](research/verification-representations/report.pdf) · [Dobrushin 延伸](research/verification-representations/dobrushin/README.zh-TW.md) · [單點四次作用](research/verification-representations/dobrushin/onsite/README.zh-TW.md) · [幾何穩定性](research/verification-representations/dobrushin/geometry/README.zh-TW.md) |
| [用編輯區間更新多關鍵詞搜尋](research/revision-search/README.zh-TW.md) | 已有編輯紀錄時，對 SQLite 與 CPython 六個檔案做精確重疊計數，48 個樣式比最快的完整掃描快 24.1–42.5 倍。 [論文](research/revision-search/paper.pdf) · [Lean 4 證明](research/revision-search/RevisionSearch.lean) |
| [中斷後的可驗證交接](research/revision-search/verified-handoff-template/README.zh-TW.md) | 以 Flask 維護任務重跑版本綁定的測試收據，並用本機模擬接收端核對過期 PASS 與舊操作回條。 |
| [功能測試通過，不等於既有改動被保留](research/coding-agent-worktree-preservation/README.zh-TW.md) | 編碼代理的實驗先導，核對未提交修改、測試假通過，以及綁定交付快照的關卡。 [論文](research/coding-agent-worktree-preservation/paper.pdf) · [離線重跑](research/coding-agent-worktree-preservation/reproduction/README.md) |
| [有臨時封路時的精確最短路](research/road-routing/README.zh-TW.md) | 對三張原始路網比較使用相同地標的雙向 ALT。在每輪改動 32 條道路的工作量上快 2.92–3.62 倍。 [論文](research/road-routing/paper.pdf) · [Lean 4 證明](research/road-routing/RoadRouting.lean) |
| [用固定切點加速 SQL 等值連接計數](research/window-joins/README.zh-TW.md) | Divvy 真實紀錄上的共用切點查詢，含建表相較最快原生基準快 1.76–6.19 倍，另有 DuckDB 逐項核對。 [論文](research/window-joins/paper.pdf) · [Lean 4 證明](research/window-joins/WindowJoins.lean) |
| [反覆改價時的最小生成森林](research/range-spanning-forest/README.zh-TW.md) | 用價格上下界判定必選與永遠淘汰的邊。在三個交通網的 ±5% 改價情境，較最快實測基準快 6.18–23.66 倍。 [論文](research/range-spanning-forest/paper.pdf) · [Lean 4](research/range-spanning-forest/RangeSpanningForest.lean) |
| [大型依賴圖的反覆循環檢查](research/dependency-cycles/README.zh-TW.md) | 逐條指出在循環上的可選邊。在兩張 arXiv 引用圖的測試快 35.9–86.3 倍。 [論文](research/dependency-cycles/paper.pdf) · [Lean 4](research/dependency-cycles/OptionalCycles.lean) |
| [版本間精確編輯距離的安全切點](research/certified-edit-distance/README.zh-TW.md) | 以已知編輯區間找可證明的切點。221 組 CPython 與 SQLite 版本對逐一吻合，六個檔案的批次快 1.66–4.37 倍。 [論文](research/certified-edit-distance/paper.pdf) · [Lean 4](research/certified-edit-distance/CertifiedEditDistance.lean) |
| [三維正交嵌入](research/orthogonal-embeddability/README.zh-TW.md) | CG-Open16 所引用的相異方向版，即使在無四環的連通二分圖上仍是 $\exists\mathbb R$-complete。忠實版本適用同一圖類。弱版本及任意長度相異座標向量的困難性來自帶防退化構件的實數算術歸約。 [論文](research/orthogonal-embeddability/paper.pdf) · [Lean 4](research/orthogonal-embeddability/OrthogonalConventions.lean) · [Dawar–Shah Lean 4](research/orthogonal-embeddability/DawarShahCounterexamples.lean) |
| [有限正交圖的光滑性與應力](research/six-track-screening-2026-12-03/orthogonal-degree/README.zh-TW.md) | 涵蓋 2-退化圖的光滑性及忠實 Pappus 應力的精確見證。Jacobian 列秩缺額不等於奇異性普遍性。 [PDF](research/six-track-screening-2026-12-03/orthogonal-degree/note.pdf) · [Lean 4](research/six-track-screening-2026-12-03/orthogonal-degree/StressPropagation.lean) |
| [三維正交實現空間](research/orthogonal-realization-spaces/README.zh-TW.md) | 無四環的連通二分圖能呈現任意有限型代數奇異性，精確至光滑等價。一張 21 頂點圖強制出 2 的平方根，反駁 2011 年的立方格猜想。 [論文](research/orthogonal-realization-spaces/paper.pdf) · [Lean 4](research/orthogonal-realization-spaces/OrthogonalRealizationSpaces.lean) |
| [三維可數圖的正交實現](research/countable-orthogonality/README.zh-TW.md) | 每個有限誘導子圖都可在三維忠實實現，整張圖卻可以無解。即使有這個有限可解保證，判斷可計算圖能否整體實現仍是 $\Sigma^1_1$-complete。 [論文](research/countable-orthogonality/paper.pdf) · [Lean 4](research/countable-orthogonality/CountableOrthogonality.lean) |
| [最大度數五的正交緊緻性反例](research/locally-finite-orthogonality/README.zh-TW.md) | 重複接合固定構件得到最大度數五的無限圖。每個有限片段都能有理忠實實現，整張圖卻無法用相異的實數方向實現。 [論文](research/locally-finite-orthogonality/paper.pdf) · [Lean 4](research/locally-finite-orthogonality/OrthogonalChain.lean) |
| [可數正交圖的緊緻性分界](research/bounded-degree-orthogonality/README.zh-TW.md) | 緊緻性失敗與解析完備性的最小最大度數皆為 4。即使保證每個有限誘導子圖皆能有理忠實實現，完備性仍成立。 [論文](research/bounded-degree-orthogonality/paper.pdf) · [Lean 4](research/bounded-degree-orthogonality/BoundedArithmetic.lean) |
| [正交實現的共用構件](research/orthogonal-incidence-compilation/README.zh-TW.md) | 將精確點線關聯編譯成正交圖，由最小頂點覆蓋找出可共用的輔助點與線，並證明忘掉輔助座標的映射是光滑滿射。 [論文](research/orthogonal-incidence-compilation/paper.pdf) · [Lean 4](research/orthogonal-incidence-compilation/IncidenceCompilation.lean) |
| [固定正交實現的接合](research/orthogonal-gluing/README.zh-TW.md) | 共用兩個不垂直方向時可用奇偶條件判定。共用兩個垂直方向時，即使每塊和合併後的圖都是樹，保持各塊形狀的等距接合仍是 NP 完全。 [論文](research/orthogonal-gluing/paper.pdf) · [Lean 4](research/orthogonal-gluing/OrthogonalGluing.lean) |
| [無四環圖的字典序標號](research/square-free-canonicity/README.zh-TW.md) | 證明 Arends、Ouaknine 與 Wampler 於 2011 年提出的兩個標號猜想。即使圖是連通二分圖且附有忠實三維整數座標，判定逐欄讀取的鄰接字串是否最大仍是 coNP 完全。 [論文](research/square-free-canonicity/paper.pdf) · [Lean 4](research/square-free-canonicity/SquareFreeCanonicity.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24808657) |
| [三維 Hermitian 正交與三能階量測](research/hermitian-orthogonality/README.zh-TW.md) | 無四環的連通二分圖上，複數正交嵌入為 $\exists\mathbb C$-complete。精確證書給出完整基底的整數座標界五，以及指定量測集合的 36 基底最小值。Fano 鏈圖族有平方根級量子查詢優勢。 [論文](research/hermitian-orthogonality/paper.pdf) · [Lean 4](research/hermitian-orthogonality/HermitianOrthogonality.lean) |
| [稀疏干預下的精確仿射實現](research/path-solve/exact-sparse-interventions.pdf) | 用投影刻畫隱藏改動。接地星形電路上的對稱與非對稱最小維度可差到無上界。 [Lean 4](research/path-solve/SchlafliGap.lean) |
| [稀疏修改下的最優近似實現](research/path-solve/approximate-sparse-edits.pdf) | 逐項校準的確定性星形模型以 257 維支援 4,096 條支路，任意成對改動的電壓誤差最多約 4.26%。 [Lean 4](research/path-solve/ApproximateSparseEdits.lean) · [IBM 實測](research/path-solve/sparse-sketch-ibm.json) |
| [最小維度稀疏實現的計算複雜度](research/path-solve/sparse-realization-complexity.pdf) | 一、二階可多項式時間判定。有中心錨點且改動皆可單獨觀測時，三階是 NP-complete。有理秩二半正定補全有多項式證書。 [Lean 4](research/path-solve/SparseRealizationComplexity.lean) |
| [有理資料的秩二半正定補全](research/rank-two-psd-completion/README.zh-TW.md) | 秩二實數補全有多項式驗證證書，指定圖只有一個環時仍是 NP-complete。也證明 Laurent、Mascarin 與 Telen 的環多項式精確判零是 NP-complete。 [論文](research/rank-two-psd-completion/paper.pdf) · [Lean 4](research/rank-two-psd-completion/RankTwoPSDCompletion.lean) |
| [秩二 Gram 環的算術參數](research/six-track-screening-2026-12-03/gram-arithmetic/README.zh-TW.md) | 適用於指定高斯質數目錄下的單環精確補全。以不同型別數為參數的 FPT 界限要求目錄已給定，或可在多項式時間內產生。 [PDF](research/six-track-screening-2026-12-03/gram-arithmetic/note.pdf) · [Lean 4](research/six-track-screening-2026-12-03/gram-arithmetic/ArithmeticBalance.lean) |
| [長環平面圖的精確計數](research/graph-counting/README.zh-TW.md) | 一次查詢依然成立，即使要求平面二分長環圖刪除任一頂點後仍連通。緊湊版保留 $N/g$ 的線性界。 [新論文](research/graph-counting/biconnected-counting.pdf) · [原延伸](research/graph-counting/one-query.pdf) |
| [長路徑上的選擇性拉普拉斯求解](research/path-solve/README.zh-TW.md) | 分岔區塊也能用固定外部網路精確求解。IBM PG2 每輪改 768 條邊，比同區塊 CHOLMOD 更新快 6.07 倍。另有圖論定理判定影響空間的通用最小維度。IBM PG2 的合成混合工作量中，混合路由相較最快單參考策略快 1.82–1.85 倍。 獨立改動的最小維度公式可由先行定理推出。 PG2 有 512 條邊共用倍率和四項個別改動時，比八個選擇性輸出基準中最快者快 2.93–2.99 倍。 [共用倍率與 AMPS](research/path-solve/shared-scale-patches.pdf) · [混合路由](research/path-solve/hybrid-patches.pdf) · [原生判定實測](research/path-solve/fast-decisions.json) · [分岔區塊](research/path-solve/branching-patches.pdf) · [原延伸](research/path-solve/corridor-scenarios.pdf) 有 $m$ 條支路的接地星形電路，從單邊查詢改為支援任意兩邊時，最小仿射維度由 1 升到 $m$。 [有限改動論文第三版](research/path-solve/sparse-edits.pdf) · [Lean 4 有界實數算術歸約](research/path-solve/SparseEditHardness.lean) |
| [前饋電路的聯合改動](research/neural-circuits/README.zh-TW.md) | 可觀測的獨立改動可由配對精確重建，具前後探測條件的共享改動可用最優四階查詢重建。兩個公開 Transformer 另有留出實驗。有沉默獨立改動時，開關查詢可能需要指數多次。不同幅度的查詢可在最佳同時改動上限內以平方級次數重建。 [原論文](research/neural-circuits/paper.pdf) · [共享權重](research/neural-circuits/shared-edits.pdf) · [沉默改動](research/neural-circuits/silent-queries.pdf) |
| [數獨候選數、環長與第二解](research/sudoku-girth/README.zh-TW.md) | [最短環與第二解](research/sudoku-girth/paper/sudoku-girth.pdf) · [候選壓縮與 #SAT](research/sudoku-girth/paper/candidate-excess.pdf) · [候選數緊界與全域支援](research/sudoku-girth/paper/sharp-girth.pdf)。另收錄 [Lean 4 證明](research/sudoku-girth/formal/README.zh-TW.md) 與 [重跑方法](research/sudoku-girth/research/followups.md)。 |

長環圖計數與選擇性求解都從沒有岔路的路徑切入。一個把邊拉長來控制環長，另一個先壓縮路徑，再算回查詢點。

接續研究時，從對應題目的 README 和實際驗證命令開始。 [研究工作約定](AGENTS.md)

## 驗證與編譯

早期論文的署名為 **Chia Chuan Hsu（許嘉銓）、GPT-6.2 Sol**。新稿列出人類作者，並在 AI 使用聲明記錄模型貢獻。數獨三篇與原始提交歷史收在 `research/sudoku-girth`。GitHub Actions 會建置 Lean 函式庫、查核公理依賴，並重跑原生、數獨與選擇性電壓驗證。工作流程也會重編並上傳論文 PDF。

## 重跑整個專案

Ubuntu 24.04 和 macOS 使用同一套驗證指令。Windows 可在 WSL 2 的 Ubuntu 裡執行。

### Ubuntu 24.04

安裝 C++ 編譯器、Python、TeX 及繁體中文字型。

```sh
sudo apt-get update
sudo apt-get install -y --no-install-recommends \
  build-essential ca-certificates curl git python3 python3-venv \
  unzip xz-utils texlive-xetex texlive-pictures texlive-fonts-recommended fonts-noto-cjk
```

### Windows（WSL 2）

以系統管理員身分開啟 PowerShell 安裝 Ubuntu 24.04，完成後確認它使用 WSL 版本 2。接著開啟 Ubuntu，在 Linux 的家目錄內取得 Repo，再照上面的 Ubuntu 步驟做。 [WSL 安裝方式](https://learn.microsoft.com/en-us/windows/wsl/install) · [WSL 的檔案位置](https://learn.microsoft.com/en-us/windows/wsl/filesystems)

```powershell
wsl --install -d Ubuntu-24.04
wsl --list --verbose
```

### macOS

C++20 編譯器由 Xcode Command Line Tools 提供，需要時可執行 `xcode-select --install`。用 Homebrew 安裝 Python、XeLaTeX 和 Ubuntu 使用的同款字型。

```sh
brew install python@3.12
brew install --cask mactex-no-gui font-noto-serif-cjk-tc
export PATH="/Library/TeX/texbin:$PATH"
```

### 驗證與編譯

安裝 Elan 並確認終端機能執行 `lake`。Repo 的 `lean-toolchain` 會選用指定的 Lean 版本。從 Repo 根目錄執行下列指令，即可編譯並核對 Lean 證明、重跑原生與數獨驗證，以及將論文編譯成 PDF。 [Lean 安裝方式](https://lean-lang.org/install/manual/)

```sh
paper_output="$(mktemp -d)"
bash scripts/reproduce.sh "$paper_output"
```

完整實驗需要額外的 Python 套件。在 Repo 根目錄建立 Python 3.12 環境，啟用後再進入各題資料夾。

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

各題 README 收錄資料下載與實驗指令。[拉普拉斯求解的設定](research/path-solve/README.zh-TW.md) 也包含 CHOLMOD、MUMPS、NetworKit 的編譯方式。已發布的計時保留實驗當時的硬體資訊。
