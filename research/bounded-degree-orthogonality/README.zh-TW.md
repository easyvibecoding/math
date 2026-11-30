# 可數正交圖的緊緻性分界

[English](README.md) · 繁體中文

[論文](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24691398) · [度數四 Lean 證明](DegreeFourChain.lean) · [算術 Lean 引理](BoundedArithmetic.lean) · [反例鏈證書](degree-four-verification.json) · [電路證書](arithmetic-verification.json)

**緊緻性失敗的最小最大度數是 4。** 可數連通圖的最大度數若至多為 3，只要每個有限誘導子圖都能用相異的三維實數方向實現，整張圖也可以。這對只要求相鄰點垂直的版本，以及也要求非相鄰點不垂直的忠實版本都成立。

最大度數到了 4，重複接上一個 22 頂點構件就能得到反例。每個有限片段都能用有理數忠實實現，整張無限圖卻連只要求邊垂直的版本都無解。沿著鏈走，每隔兩步，構件傳遞的數值平方至少少 2，因此無法無限延伸。

最大度數至多 6 時，即使每個有限片段都保證能用有理數忠實實現，整張可計算圖的實現判定仍是 $\Sigma^1_1$-完備。兩次中心投影可以接上已定位的算術構件，把「一棵樹有沒有無限分支」化為正交條件。在相同保證下，完備性所需的最小度數仍介於 4 和 6。

## 驗證

- Lean 核對度數四構件的完整有理關聯表、有限數值見證、最大度數、任意配置的座標正規形與整條無限鏈無實數解。度數六部分核對局部算術與投影等式、有理平方和，以及如何從數值限制讀出無限分支。
- 論文給出度數三的緊緻性證明、任意長度的有限接合，以及度數六的完整複雜度歸約。
- 精確有理數程式核對五種長度的反例鏈，最長有 265 個頂點。另一個程式核對 243 個頂點、八個雙中心接合的連通循環電路。

## 重跑

在 Repo 根目錄使用固定版本的 Lean 工具鏈和 Python 3.10 以上執行。Ubuntu 24.04、macOS 和 WSL 2 使用同一組指令。

```sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/bounded-degree-orthogonality/verify_degree_four.py | diff -u research/bounded-degree-orthogonality/degree-four-verification.json -
python3 -B research/bounded-degree-orthogonality/verify_bounded_arithmetic.py | diff -u research/bounded-degree-orthogonality/arithmetic-verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

本機精確算術驗證在 arm64 的 macOS 27.2.1 執行。論文用 XeLaTeX 和 CJK 字型編譯。

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · v1，2026 年 12 月 1 日
