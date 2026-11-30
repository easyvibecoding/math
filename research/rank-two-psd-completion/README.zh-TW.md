# 有理資料的秩二半正定補全是 NP-complete

[English](README.md)

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · 2026 年 11 月 30 日

給一份只填了一部分的相關矩陣，能找到一組平面向量，精確符合所有已知的相關係數嗎？每條指定的邊只要提供一位元的旋轉方向，即使補全後有無理數，驗證也只需要有理數運算。

[論文 PDF](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4](RankTwoPSDCompletion.lean) · [精確驗證程式](verify_cycle_reduction.py)

## 主要結果

- **有理輸入的秩二實數 PSD 補全屬於 NP。** 這回答 Eisenberg-Nagy、Laurent 與 Varvitsiotis 於 2013 年論文第 5 節所問問題的秩二情形。他們已證明單位對角線的一般圖版本是 NP-hard。 [2013 年論文](https://ir.cwi.nl/pub/22241/)
- **指定位置只有一個環時，仍是 NP-complete。** 歸約的相關係數介於零與 1/√2，每條邊的正弦絕對值也都是有理數，而且可以直接給出三維與滿秩的有理補全。這個構造處理 ENV Remark 3.1 指出的位元大小問題。Tanigawa 也曾引述 ENV 提及單環困難性。 [ENV 預印本](https://arxiv.org/pdf/1203.6602#page=13) · [Tanigawa 第 4.4 節](https://arxiv.org/pdf/1603.08370#page=21)
- **判斷環多項式 Γₙ 在有理資料上是否為零，也是 NP-complete。** Laurent、Mascarin 與 Telen 在 2026 年 5 月的預印本中，用 Remark 2.7 與公式 (16) 連結了環多項式與秩二補全。本篇的歸約甚至落在環圖橢圓體的內部。 [2026 年預印本](https://arxiv.org/abs/2605.02484)

## 驗證範圍

Lean 的 `pure_quadratic_factors` 證明二次因子乘積為實數時，每類因子只能是純實或純虛。證明建立分裂域、核對符號作用的忠實性與特徵標相異，並分類二冪階單位根。Lean 也核對精確覆蓋的指數等式、四分之一圈的調整及環多項式乘積為零的條件。純實與純虛因子的奇偶及符號判準、生成森林的等價性、高斯質數歸約與位元複雜度由手稿證明。

Python 以精確算術比較 69 組小型精確覆蓋與環上的窮舉結果，並核對 69 組三維有理表示及八組二次因子乘積。 [預期輸出](verification.json)

從 repo 根目錄執行。Lean 使用 repo 固定的版本，Python 需要 3.10 以上。指令適用 Ubuntu、macOS 與使用 Ubuntu 的 WSL。

```bash
lake build RankTwoPSDCompletion
python3 -B research/rank-two-psd-completion/verify_cycle_reduction.py \
  | diff -u research/rank-two-psd-completion/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

NP 證書也出現在[原稀疏實現論文](../path-solve/sparse-realization-complexity.pdf)，驗證器程式見 [rational_planar_gram.py](../path-solve/rational_planar_gram.py)。

## Zenodo DOI

- Rank-Two PSD Completion over Rational Data Is NP-Complete · [10.5281/zenodo.24682208](https://doi.org/10.5281/zenodo.24682208)
