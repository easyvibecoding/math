# 可數正交圖的緊緻性分界

[English](README.md) · 繁體中文

[論文](paper.pdf) · [第二版 DOI](https://doi.org/10.5281/zenodo.24692580) · [第一版 DOI](https://doi.org/10.5281/zenodo.24691398) · [度數四反例鏈](DegreeFourChain.lean) · [度數上界與乘法構件](DegreeFourCells.lean) · [算術 Lean 引理](BoundedArithmetic.lean) · [反例鏈證書](degree-four-verification.json) · [電路證書](arithmetic-verification.json)

**緊緻性失敗及 $\Sigma^1_1$ 完備性的分界都是 4。** 每個頂點最多有 3 個鄰居時，只要所有有限誘導子圖能用相異的三維實數方向實現，整張可數圖也可以。在這個度數限制下，可計算圖的實現問題可化為逐一檢查有限前綴。

度數四的緊緻性反例由重複的 22 頂點構件組成。它是可計算的連通二分圖，而且沒有四環。每個有限片段都有忠實的有理數解。沿著整條鏈，每隔兩步傳遞值的平方至少減 2，因此整體無解。

最大度數四時，即使保證每個有限片段都能用有理數忠實實現，連通、二分且無四環的可計算圖上，兩種實現判定仍是 $\Sigma^1_1$ 完備。歸約把 $z=x+y$ 寫成 $x=zu$ 和 $y=z(1-u)$。接線時對調 0 和 1，就能傳遞 $1-u$，接線度數維持相同。新版也校正複製構件的 $0,\infty,1,s$ 標記順序，並驗證含分數的例子。

## 驗證

- Lean 核對度數四反例鏈的有理數構件、有限遞推見證、度數上界與整鏈無實數解。
- 複雜度部分核對參照標記交換、兩次乘法實現加法、分數見證、乘法與有理數複製構件的精確關聯，以及各構件與接線的度數預算。
- 論文給出度數三的緊緻性與複雜度下界、精確的幾何接合，以及來自可計算樹的完整歸約。精確有理數程式核對最長 265 個頂點的反例鏈，並核對兩張分別有 553 和 523 個頂點的度數四電路。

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

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · v2，2026 年 12 月 1 日
