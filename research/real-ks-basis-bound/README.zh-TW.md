# 實三維 Kochen–Specker 集至少需要十組完整基底

[English](README.md) · 繁體中文

[Zenodo v1 DOI](https://doi.org/10.5281/zenodo.24760724)

任何至多有九組完整正交基底的實三維射線集，都能做 \(010\) 著色。證明從球面隨機挑一個方向，再讓每組基底挑一條分數夠高的射線。只屬於同一組基底的兩條射線不可能同時被挑中，因此可以省去這些正交對的衝突檢查。剩餘壞事件的機率總和小於 1，保證存在有效著色。

若恰好有十組完整基底，刪除不在任何基底內的射線後，任何 KS 集都必須滿足 \(e+30-A\geq69\)。\(e\) 是正交對數，\(A\) 是兩端各自只屬於同一組基底的邊數。**射線數**的全域最小值仍介於 25 和 31。射線下界和先前的九基底下界見 [Li 與 Ganesh](https://arxiv.org/html/2611.35799v1)。

- [論文 PDF](paper.pdf)與 [LaTeX 原稿](paper.tex)
- [Lean 4](BasisBound.lean) 核對共同鄰點的邊數限制、重複基底關聯的計數、\(t=12/25\) 的兩射線機率積分上界，以及如何由事件機率界得到著色。球面取樣公式和射線幾何到有限輸入的對接在論文中推導。
- [精確重跑](verify.py)重現 31 條射線、71 對正交關係與 17 組基底。刪去任一條射線的著色及 20 條非基底邊的必要性都已檢查。在保留全部正交條件下，逐一嘗試 465 種射線合併，並對每個四環的兩種對角合併都分支，皆導致矛盾。

## 25 條射線的搜尋

任何 25 射線的候選都能要求每條射線至少在一組基底內，否則移除基底外的射線便得到至多 24 射線的 KS 集。若恰好有十組基底，共有 30 個基底位置，超出射線數五個。[獨立枚舉程式](ten_bases.py)利用這個差額分類基底重疊，有 45 類森林型與 1 類含環型。還要檢查這 46 類中基底以外的正交關係及幾何實現性。

## 重跑

在儲存庫根目錄使用固定的 Lean 版本與 Python 3.10 以上。

```sh
lake build BasisBound
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/real-ks-basis-bound/verify.py | diff -u research/real-ks-basis-bound/verification.json -
python3 -B research/real-ks-basis-bound/ten_bases.py | diff -u research/real-ks-basis-bound/ten-bases-counts.json -
```
