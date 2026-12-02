# 秩二 PSD 補全的相位與三路徑障礙

[English](README.md) · 繁體中文 · [Lean 4](RankTwoTheta.lean) · [精確重跑資料](verification.json)

把每個平面向量表示成一個複數方向。對固定的正對角值 $d_i,d_j$ 與內積 $g_{ij}$，有向邊的相位比只能是

$$
z_{ij}=\frac{g_{ij}+i\sigma_{ij}\sqrt{d_id_j-g_{ij}^2}}{\sqrt{d_id_j}},
\qquad z_{ji}=\overline{z_{ij}} .
$$

一組共同的正負號必須讓生成森林的每個基本迴圈相位乘積等於一。沿樹由根向外乘有向相位可重建所有平面方向，再用基本迴圈核對非樹邊。若頂點的對角值為零，先檢查它所有已指定的相鄰內積也為零，再移除該頂點。 [Eisenberg-Nagy、Laurent 與 Varvitsiotis，引理 3.2](https://optimization-online.org/wp-content/uploads/2012/03/3413.pdf#page=11)

## 逐圈可行仍可能無法合併

- $K_4$ 的對角值全為一，其餘內積為 $-1/2$。七個簡單迴圈各自都通過，64 組共同符號卻沒有一組可行。全一向量的二次型為 $-2$，故任意秩的 PSD 補全都不存在。
- 讓兩個端點之間有三條內部互斥的兩邊路徑。取路徑相關值 $(4/5,4/5)$、$(0,24/25)$ 與 $(3/5,3/5)$。它們在平面允許的端點內積集合分別為 $\{7/25,1\}$、$\{-7/25,7/25\}$ 和 $\{-7/25,1\}$。每兩組都有交集，三組沒有共同值。整張圖存在一個有理 Gram 矩陣的秩三實現。 [向量座標與推導](README.md#two-regression-cases)

每條路徑的候選端點內積是 $ab\pm\sqrt{(1-a^2)(1-b^2)}$。檢查共同候選時，只需保存第一條路徑的至多兩個值，再逐條排除。若交集為空，第一條加上每個候選各一條排除路徑就給出至多三條的見證。在 1,024 條兩邊路徑的測例，精確程式做了 3,069 次候選比較。該圖的簡單迴圈有 523,776 個。

## 有向複數相位

方向與完整複數值都會影響迴圈乘積。若 $w$ 是三次單位根，$(w,w,w)$ 和 $(\bar w,w,w)$ 的逐邊實部相同，乘積卻分別是 $1$ 與 $w$。在 Craig 的規範背景，有限迴圈的小殘差和恰為一是兩個不同條件。 [Craig 原文式（11）至（13）、（160）、（164）至（166）](https://arxiv.org/html/2610.09093v1#A2)

## 重跑

從 repo 根目錄執行。Lean 檢查平面端點內積的候選式與固定反例，Python 重跑符號搜尋、見證和候選計數。

~~~bash
python3 -B research/verification-representations/phases/verify_phases.py \
  | diff -u research/verification-representations/phases/verification.json -
lake build RankTwoTheta
~~~
