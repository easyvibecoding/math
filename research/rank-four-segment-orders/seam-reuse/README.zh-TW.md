# 在接點已滿的秩四接縫上強制順序

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex) · [前篇組內順序](../in-block-orders/README.zh-TW.md) · [兩個接點的聯合約束](joint-bridges/README.zh-TW.md)

舊接縫 \(Y\) 的四個接點已用滿。將 \(Y\) 定向為第一組 \(\{EY,RY\}\) 排在第二組 \(\{PY,FY\}\) 前，目標是強制 \(EY<RY<PY<FY\)。支撐線可以自由移動，\(R\) 保留 \(RY,RW,RS\)，所有點與線段的隸屬關係都須精確成立。

| 檢查 | 結果 |
| --- | --- |
| 五線 \(K_5-01\) 對照 | 單獨可強制兩組順序。固定外側兩點後，內側兩點可任意選合乎順序的位置。直接套進舊接縫可重用五個接點，需再加四個，讓 \(E,R,P,F\) 各自從三個變成五個接點。凡直接用到 \(YR\) 或 \(YP\) 的 \(K_4\) 或 \(K_5\) 去一邊對照，都會遇到共同鄰線數上限。 |
| 保留舊接點和分組的獨立構件 | 要同時強制兩組順序，至少需 **十條支撐線**。消去低度支撐線後，九線以下只剩十種接法。十種都有 \(EY<RY<FY<PY\) 的精確有理見證。 |
| 十六線新增 \(PR\) | 可保留 \(RW,RS\)，每條支撐線仍至多四個接點。第一份見證讓 \(Y,Z\) 的完整順序都成立，但原固定底圖證明需要的比值比較翻轉，成為 \(\Xi_L=2/5>9/100=\Xi_R\)。只移動 \(F\) 就得到第二份見證，直接翻轉 \(Y\) 的第二組。每例都是 59 點、32 線段。 |

十線下界適用於能單靠自身約束強制順序、且沿用舊接點和分組的構件。十六線反例針對新增 \(PR\) 的接法。如何用整張圖的聯合約束，在底圖自由移動時強制所需的正規化比值，以及原問題的一般辨識複雜度，都仍待解。 [Dobler 等人第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從本目錄執行，使用 Python 3.12 標準函式庫。

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[結果](results.json) 收錄五線對照的標記映射和切分圖平面嵌入、九線的完整比對資料，以及兩份十六線見證的有理座標、線段端點和逐條隸屬表。[邊界證書](boundary-certificates.json) 列出十種接法各自的直線係數。在 arm64 macOS、Python 3.12.8 實際重跑。

從 Repo 根目錄用 Lean 4.19.0 核對，並重編 PDF。

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/SeamReuse.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/paper.tex
~~~

[Lean](SeamReuse.lean) 核對五線強制次序的不等式、共同鄰線數上限、有限候選的度數檢查及比值計算。幾何消去和原超圖的精確線段見證，由手稿與有理數重跑程式核對。
