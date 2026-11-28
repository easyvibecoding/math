# Sudoku-Girth 後續研究

兩篇英文研究稿沿用 Sudoku-Girth 的 Python 與 Lean 4 專案。PDF 署名為 Chia Chuan Hsu 許嘉銓與 GPT-6.2 Sol。

## 第二篇　把計數問題壓小

單值傳播後，令 $\kappa$ 為每格超過兩個的候選數加總。二元限制可以合併成「一起選或反向選」的關係。其餘限制只需最多 $24\kappa$ 個布林變數和 $48\kappa$ 個子句。把這個小公式算出的模型數乘上一個可算出的 2 的冪，就得到數獨解數。這項壓縮適用於任意空格配置。

兩種可重跑的演算法在 131,072 筆 4×4 代表盤面上和既有真值一致。三張 529×529 盤面各剩 50 格空格和 102 個候選位置，壓縮後只需 1、2、3 個布林變數，精確覆蓋驗算的解數分別是 0、1、3。 [英文 PDF](../paper/candidate-excess.pdf) · [XeLaTeX](../paper/candidate-excess.tex) · [Python](candidate_excess.py) · [驗證報告](candidate-excess-verification.json)

同一台 arm64 Mac 上，這三張盤面的原計數器中位時間約 1.01 秒，壓縮計數約 0.13 秒。每個演算法暖機一次，再輪流實測五次，盤面建立時間另計。

直接二分支演算法保證 $O(2^\kappa\operatorname{poly}(s))$ 時間。套入近期稀疏 #SAT 預印本的定理可得到次指數上界，並把第一篇特定空格配置下的多項式時間最短環門檻改善到 $\sqrt{s}\sqrt{\log\log s}/\log s$ 的量級。 [稀疏 #SAT 預印本](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026)

## 第三篇　算出候選數界線的極限

構造一族數獨，任選一個候選值，都能找到真的用上它的完整解。即使這麼強，精確計數在指定的最短環承諾下仍是 #P 完全。另一個代數構造證明第一篇的三候選格上界 $O((N/g)\log(2N/g))$ 可以達到同一量級，其中 $N$ 是空格圖頂點數，$g$ 是最短環長。這確立了候選格數量的界線，最佳計數時間仍是開放問題。

獨立精確覆蓋核對了 511 種二分圖的全部投影解與逐候選支援。三張實際建立的盤面分別有 3、5、7 組解。五個代數例子以等價空格圖驗算，其中最大的一個有 2,184 個三候選格，最短環長 214。 [英文 PDF](../paper/sharp-girth.pdf) · [XeLaTeX](../paper/sharp-girth.tex) · [Python](sharp_girth.py) · [驗證報告](sharp-girth-verification.json)

## 重跑

使用 Python 3.10 以上、Math 根目錄鎖定的 Lean 4，以及含 TikZ 的 XeLaTeX。從 Math 根目錄執行以下指令。Lean 檢查候選位置數的界線與配對端點的條件表，兩份 PDF 包含完整歸約與複雜度分析。 [Lean 原始碼](../formal/SudokuGirth/Followups.lean)

```sh
lake build SudokuGirth
lake env lean research/sudoku-girth/formal/FollowupsAudit.lean
cd research/sudoku-girth
python3 -B -m research.verify_candidate_excess
python3 -B -m research.verify_candidate_excess --benchmark
python3 -B -m research.verify_sharp_girth
mkdir -p paper/build
for manuscript in candidate-excess sharp-girth; do
  xelatex -halt-on-error -output-directory=paper/build "paper/$manuscript.tex"
  xelatex -halt-on-error -output-directory=paper/build "paper/$manuscript.tex"
done
```
