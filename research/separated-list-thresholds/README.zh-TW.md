# 左側有四個頂點的完全二分圖，分離列表的精確著色門檻

[English](README.md) · 繁體中文 · [論文](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4](ListThresholds.lean) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119660)

Chia Chuan Hsu · 2026 年 12 月 12 日

**左邊四個點各有六色可選，右邊每點各有兩色，只要每條邊兩端的列表最多共用一色，右邊有 17 點就一定能著色。** 到 18 點就有反例。把四組互不重疊的三個顏色分別放到四環的四條邊上，每個左點可用相接兩條邊上的六色。右側列表從一對對邊各取一色，每對有九種取法。只要選色涵蓋四個左點，就會用到一對對邊，讓某個右點的兩色全被用掉。

## 精確結果

取整數 $Q\ge j\ge1$，每份列表有 $j$ 到 $Q$ 色。相鄰兩份列表最多共用一色，一旦共用，兩份列表的長度和至少要有 $Q+j$。令 $T_{m,j}(Q)$ 為完全二分圖 $K_{m,n}$ 能出現無解指定的最小右側點數 $n$。低於門檻時，所有符合條件的列表指定都可著色。

| 最少可選色數 | 定理 1 的 $T_{4,j}(Q)$ |
|---|---|
| $j=1$ | $Q\le4$ 時是 $1$，其他情形是 $Q$ |
| $j=2$ | $\lceil Q^2/2\rceil$ |
| $j=3$ | $Q\lceil3Q^2/4\rceil$ |
| $j=4$ | $Q^4$ |
| $j\ge5$ | $\infty$ |

定理 2 把兩個門檻推廣到任意 $m\ge3$。若 $Q\ge j$，則 $T_{m,m-1}(Q)=Q^{m-3}\lceil3Q^2/4\rceil$，而 $T_{m,m}(Q)=Q^m$。當 $j>m$，門檻為無限大。四個左點、所有列表等長時的分離著色門檻 21 和 256，已見於 [Casselgren 與 Eriksson 推論 3.3](https://arxiv.org/pdf/2509.13913v1#page=8)。本稿另給獨立證明。

定理 4 取任意一張有 $t\ge0$ 點的圖，把每個點接到 $M\ge1$ 份互不相連的 $K_{m,n}$ 的所有頂點，其中 $n\ge1$。令 $Q=t+j$。在上述範圍內，只要 $n<T_{m,j}(Q)$，不論副本數，整張圖的分離選擇數都至多是 $Q$。若 $M\ge Q^t$，反向也成立。當 $m=4$ 且 $M\ge(t+4)^t$，推論 5 給出精確值

$$
t+\min\{j\in\{1,2,3,4,5\}: n<T_{4,j}(t+j)\}.
$$

最少需要多少份副本仍待研究。本稿也未完整分類 $m\ge5$ 時的 $j<m-1$。

## 驗證範圍

論文的證明不依賴計算。[Lean 檔案](ListThresholds.lean) 使用專案固定的 Lean 4.19.0 與命名空間 `ListThresholds`。

- `above_left_size` 證明 $j>m$ 時一定可著色。當 $j=m>0$，`full_lower` 證明無解必有 $n\ge Q^m$，`full_witness` 在 $Q\ge m$ 時為每個這樣的 $n$ 構造無解例。
- `short_lower` 也在圖上證明，當 $m\ge3$、$j=m-1$ 且至少一份左側列表少於 $Q$ 色時，無解必有 $n\ge Q^{m-3}\lceil3Q^2/4\rceil$。
- `cycle_weights` 和 `triangle_weights` 證明在第 3.4、3.5 節的排序與長度條件下，有理數大小的各色群存在符合成對容量限制的非負權重，且總重至少 $Q^2/2$。
- `cycle_sharp`、`single_edge_min` 和 `single_edge_sharp` 核對第 3.1 節及第 4 節的計數與整數最小值。`nonuniform_three`、`nonuniform_four` 和 `nonuniform_high` 核對短列表的數值不等式。

交集圖分類、引理 3 的機率分布及接入根頂點的論證由正文給出。以下有限檢查使用精確整數，沒有隨機種子。

- [thresholds.py](thresholds.py) 依支集判斷哪些色群有成對容量限制，核對 $2\le Q\le20$ 的 28,024 組四環與 16,298 組三角形參數。對 $Q\le10$ 的四點有限門檻構造，逐一檢查所有左側選色。另核對 $0\le t\le2$、$1\le j\le4$ 的所有根選色，以及 $(t,j)=(4,2)$ 的 1,296 種根選色。
- [general.py](general.py) 對定理 2 的兩種有限門檻構造，逐一核對 $3\le m\le6$、$m-1\le Q\le6$ 且 $j\le Q$ 時的每一種左側選色。[output.txt](output.txt) 保存兩支程式的原始輸出。第一張表的空括號表示只檢查了權重。

## 重跑

在 Ubuntu 24.04 或 macOS 的專案根目錄，使用專案固定的 Lake 工具鏈、啟用斷言的 Python 3.10 以上版本與 XeLaTeX。Windows 可用 WSL 2 的 Ubuntu。

```sh
lake build ListThresholds
bash scripts/build-papers.sh /tmp/list-papers research/separated-list-thresholds/paper.tex
cd research/separated-list-thresholds
(python3 -B thresholds.py && python3 -B general.py) | diff -u output.txt -
```

本機環境為 Apple M2、macOS 27.2.1、Python 3.15.2。原始研究紀錄為 `conflict-gap-lift` 的 C012、C013 與 C016，本目錄已包含驗證所需資料。論文列明 OpenAI Codex（GPT-6）參與推導、文獻搜尋、形式化、測試、撰稿與審閱。
