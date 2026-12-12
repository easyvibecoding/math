# 一致超圖的分離與適應列表著色數之差沒有上界

[English](README.md) · 繁體中文 · [預印本](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean](HyperGap.lean) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119679)

Chia Chuan Hsu · 2026 年 12 月 12 日 · 第 1 版

**定理 1 可以在普通色數恰為 3 的連通超圖上，精確指定兩種列表著色數之差。** 固定每條邊的頂點數 $r\ge2$ 和差距 $k\ge1$。對每個夠大的整數 $s$，都能構造出分離列表著色數為 $s$、適應與普通列表著色數皆為 $s+k$ 的超圖。構造沒有重複邊，也未要求任兩條邊最多相交於一個頂點。

兩種分離定義都得到相同的數值。「成對分離」要求同一條邊上任兩張列表最多共用一色，「整條邊分離」只限制整條邊上所有列表的共同交集。[Casselgren 與 Eriksson 第 2.5 命題](https://arxiv.org/pdf/2601.06990v1#page=5)採用前者。他們的[第 2.10 問題](https://arxiv.org/pdf/2601.06990v1#page=7)字面上也包含 $r=1$。只要有單點邊，就不可能正常著色，成對分離列表著色數也沒有有限值。論文第 5 節另外討論這個邊界。

## 構造與前人結果

令 $t=s-1$。引理 4 構造 $B_{r,k}$，主定理適用於每個 $t\ge\max\{k,\Delta(B_{r,k})\}$。[配套圖論手稿](../simultaneous-colouring-gaps/README.zh-TW.md)使用單一根頂點。本稿改用一組根頂點，迫使某個顏色出現至少 $r-1$ 次，讓某份副本的每個頂點都無法使用這個顏色。分離列表的上界靠兩次配對論證控制被排除的顏色。當 $r\ge3$ 時，另接一塊超圖取得成對分離的下界。

對固定的 $r\ge3$，只考慮成對分離時，[Kostochka 與 Zhu 第 2.3 命題](https://kostochk.web.illinois.edu/docs/2008/sidma08z.pdf#page=3)和 [Füredi、Kostochka 與 Kumbhat 第 1 定理引述的 Kratochvíl、Tuza 與 Voigt 結果](https://arxiv.org/pdf/1109.2969v1#page=2)已能推出差距無界。論文第 5 節證明，在完全超圖上，即使採用整條邊分離，兩個參數的比值仍無上界。若 $p$ 為質數冪，且 $n=(r-1)p(p+1)$，整條邊分離列表著色數恰為 $p+1$。

## 驗證

[HyperGap.lean](HyperGap.lean) 在 `HyperGap` 命名空間中形式化下列結果。

* `root_group` 和 `avoid_of_degree` 證明引理 2、3。
* `separated_upper`、`ordinary_upper` 和 `adaptable_lower` 在各自的基底、列表及根群大小假設下，證明構造 $G_0$ 的三個界。完整假設見論文第 6 節。

基底遞迴構造、達成成對分離下界的連接方式、普通色數與完全超圖比較採書面證明。本文未使用數值實驗。OpenAI Codex（GPT-6）協助證明、文獻查核、形式化、撰稿與審閱。

從儲存庫根目錄使用指定的 Lean 4.19.0 工具鏈與 XeLaTeX 執行下列命令。Ubuntu 24.04 與 macOS 使用相同入口，Windows 可使用 WSL 2 的 Ubuntu。

```
lake build HyperGap
bash scripts/build-papers.sh /tmp/hypergap-papers research/uniform-hypergraph-gap/paper.tex
```

本機驗證使用 Apple M2 與 macOS 27.2.1。
