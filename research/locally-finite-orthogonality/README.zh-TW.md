# 最大度數五的三維正交實現緊緻性反例

[English](README.md) · 繁體中文

[論文](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24690003) · [Lean 4](OrthogonalChain.lean) · [精確算術結果](verification.json)

把一個二十頂點的點線構件和一個五頂點接線構件重複串接，每個頂點最多只有五個鄰居。所得的無限圖，每個有限誘導子圖都能以相異方向在三維忠實實現，甚至可以使用有理座標。整張圖即使只要求相鄰頂點互相垂直，也無法用相異的實數方向實現。

每一段的幾何關係決定輸入和輸出，接線保留四個指定點的交比。遞推式為 $x_j=1+x_{j+1}^2$。有限時可以從末端倒推，無限時則會要求數值每一步至少下降 $3/4$，同時一直大於等於 1。有限片段的路徑寬度至多 19，逐項寫出有理座標仍需要指數長度的位元。

## 驗證範圍

- Lean 驗證座標表的精確關聯、任意單段實現的校準、接線保留交比、全圖無法實現、最大度數，以及有限遞推的有理解與成長下界。
- 手稿證明任意有限片段的有理忠實實現、無四環、路徑寬度和有理座標位元下界。
- Python 用精確算術構造並核對 1、2、4、7、12 段的忠實實現。最大實例有 295 個頂點、504 條邊。

## 重現

從儲存庫根目錄執行。需要專案指定的 Lean 工具鏈與 Python 3.10 以上版本，同一套指令適用於 Ubuntu 24.04、macOS 與 WSL 2。

```sh
lake build OrthogonalChain
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/locally-finite-orthogonality/verify_chain.py | diff -u research/locally-finite-orthogonality/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

固定測例在 macOS 27.2.1 的 arm64 環境執行。論文使用 XeLaTeX 與支援中文的字型編譯。

許嘉銓 Chia Chuan Hsu 與 GPT-6.2 Sol · v1，2026 年 12 月 1 日
