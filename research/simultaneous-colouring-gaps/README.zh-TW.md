# 三個著色數之間的兩段差距可以同時任意大

[English](README.md) · 繁體中文 · [論文](paper.pdf) · [手稿](paper.tex) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119634)

Chia Chuan Hsu · 2026 年 12 月 12 日

**先指定任意大的差距，就能找到同一張連通圖，讓兩段差距都超過它。** 令 S、A、C 分別為分離列表著色數、適應列表著色數與單衝突著色數。定理 1 回答 [Problems 2.7、2.11](https://arxiv.org/pdf/2509.13913v1#page=5)。對任意整數 k ≥ 0，有一張有限連通簡單圖滿足 S + k < A 且 A + k < C。單獨讓 C − A 無界是既有結果。

把一組共用頂點接到許多份二分圖。適應列表可以針對每一種共用頂點選色，安排一份必定失敗的副本。分離列表則有額外的限制。兩個鄰點如果還有共用色，就不可能已經一起失去同一色。利用這個限制，可以把每條仍可能撞色的邊分給其中一端負責避開。

## 證明範圍

| 論文 | 驗證 |
|---|---|
| 引理 2 | [GapSeparation.lean](GapSeparation.lean) 以 Hall 配對證明 `avoid_of_degree`。 |
| 引理 3 | [GapDefs.lean](GapDefs.lean)、[SimultaneousGaps.lean](SimultaneousGaps.lean) 定義圖和列表，證明 `good_iff_local`、`sep_lift_iff`、`exact_lift` 和 `gap_of_estimates`。 |
| 定理 1 | [GapBase.lean](GapBase.lean) 和 [GapArithmetic.lean](GapArithmetic.lean) 提供計數及整數界。[GapTheorem.lean](GapTheorem.lean) 的 `SimultaneousGaps.unbounded` 包含有限性和連通性。 |
| 定理 4 | 書面證明。固定任意非負整數 p、h，對每個充分大的 s，精確實現 (s, s+p, s+p+h)，普通著色至多三色、普通列表著色數恰為 s+p，頂點連通度恰為 s−1。最小可行 s 仍待判定。 |

## 重跑

在 Ubuntu 24.04、WSL 2 或 macOS 使用 Lean 4.19.0 與 XeLaTeX，從庫根執行。實測環境是 Apple M2、macOS arm64。證明不依賴實驗輸出。

```sh
lake build GapTheorem
bash scripts/build-papers.sh /tmp/math-papers research/simultaneous-colouring-gaps/paper.tex
```

全庫執行 `lake build` 後可用 `lake env lean -DwarningAsError=true research/ProofAudit.lean` 檢查依賴。主定理只使用 propext、Classical.choice、Quot.sound。延伸見[分離列表門檻](../separated-list-thresholds/README.zh-TW.md)與[平面例](../planar-conflict-gap/README.zh-TW.md)。
