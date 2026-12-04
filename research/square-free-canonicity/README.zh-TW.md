# 無四環圖的字典序標號判定是 coNP 完全

[English](README.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24808657) · [Zenodo v1](https://doi.org/10.5281/zenodo.24687637)

給定一張已標號的圖，能不能快速判斷重排頂點後是否還能得到更大的鄰接字串？Arends、Ouaknine 與 Wampler 在 2011 年搜尋小型 Kochen–Specker 系統時提出猜想。他們的規則是從左到右，逐欄讀取鄰接矩陣嚴格上三角的部分。[原猜想](https://arxiv.org/abs/1111.3301)

論文證明了兩個版本都達到 coNP 完全。即使圖是連通二分圖、沒有四環、半徑至多三，而且已附上三維的忠實整數正交實現，判定仍具有同樣的困難度。構造用一個頂點記錄每個矩陣格的位元，再透過兩個樞紐將矩陣的橫列與直欄排序帶入圖的標號。[論文](paper.pdf)

第 2 版提供可獨立編譯的 TeX 原始碼。論文署名 Chia Chuan Hsu，並在 AI 使用聲明中記錄 GPT-6.2 Sol 的參與。

## 證明與重現

- 手稿證明完整歸約。更好的矩陣排列會給出更好的圖標號，而圖的最大標號可讀回矩陣排列。歸約起點是 Crawford、Ginsberg、Luks 與 Roy 於 1996 年證明的關聯矩陣排序困難性。[LaTeX](paper.tex) · [原始困難性來源，附錄引理 9.1](https://www.cs.uoregon.edu/Reports/TR-1996-012.pdf)
- Lean 核驗圖連通、二分且無四環，也核驗整數座標的內積關係與方向互異性、下一欄的貪婪規則，以及矩陣與格頂點鄰接欄的嚴格字典序等價。全局區塊順序、補零橫列與複雜度歸約的完整證明收錄於手稿。[Lean 4](SquareFreeCanonicity.lean)
- Python 驗證程式逐一測過橫列與直欄各一至三的 682 個二元矩陣。矩陣端與圖端獨立搜尋最大字串，並核對每組非零整數向量的垂直關係和方向互異性。[程式](verify_canonicity.py) · [驗證資料](verification.json)

使用 Lean 4.19.0 和 Python 3.10 以上。獨立重編論文使用 pdfLaTeX。全專案的 PDF 建置使用 XeLaTeX。Python 驗證只用標準函式庫。本機在 macOS arm64 驗證，Linux CI 採 Ubuntu 24.04。Windows 可透過 WSL 2 執行相同指令。

```sh
lake build SquareFreeCanonicity
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/square-free-canonicity/verify_canonicity.py \
  | diff -u research/square-free-canonicity/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```
