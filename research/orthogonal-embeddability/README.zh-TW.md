# 三維正交嵌入的計算複雜度

[English](README.md) · 繁體中文

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · 2026 年 11 月 30 日

CG-Open16 問能否給每個頂點一個相異的三維向量，讓每條邊兩端都互相垂直。它引用的 Arends、Ouaknine 與 Wampler 將同一直線上的正負單位向量視為同一方向。若按「座標相異」來讀，同一條直線可以給多個頂點使用。整合稿為兩種讀法都給出 ∃ℝ-completeness 證明，並列出各歸約適用的圖類。[論文 PDF](paper.pdf) · [CG-Open16 原文](https://arxiv.org/html/2407.18006v1) · [被引用的原始定義第 2 節](https://people.mpi-sws.org/~joel/publications/ks11.pdf#page=5)

後續論文證明正交實現概形的普遍性，並給出一張必須使用無理座標的圖。 [三維正交實現空間](../orthogonal-realization-spaces/README.zh-TW.md)

## 各種向量定義下的結果

| 只要求每條邊兩端正交的版本 | 證明困難性的圖類 |
|---|---|
| 每個頂點使用相異的射影方向 | 無四環的連通二分圖 |
| 單位向量的座標相異，可同時用正、負方向 | 連通二分圖 |
| 允許重複非零方向的弱正交表示 | 一般圖 |
| 任意長度的相異非零座標向量 | 一般圖 |
| 任意長度的相異座標向量，允許零 | 一般圖 |

忠實版本另外要求沒有邊的相異頂點不正交。五種忠實版本在無四環的連通二分圖上都是 ∃ℝ-complete。

## 三條歸約如何接起來

- **相異方向。** 把秩三擬陣變成點與直線的二分圖。相異方向會保留精確的點線關係，再用射影座標變換得到忠實嵌入。[擬陣困難性](https://dmtcs.episciences.org/en/articles/10810) · [Lean 基底清單歸約](MatroidOrthogonality.lean)
- **允許重複方向。** 利用帶有防退化構件的射影作圖，把有界實數算術轉成弱正交判定。這段證明與接地星形電路論文共用。改變向量長度即可使非零座標相異，兩份不相交的圖則處理允許零向量的情況。[共用證明原稿](weak-orthogonality.tex) · [稀疏電導論文](../path-solve/sparse-edits.pdf) · [Lean 算術歸約](../path-solve/SparseEditHardness.lean)
- **相異單位向量。** 每個頂點複製成兩個，可用一對反向單位向量。反過來，用 Hall 婚配定理從每對選出一個方向，讓選到的方向全部相異。[Lean 定義轉換](OrthogonalConventions.lean)

## 重現驗證

Lean 核對兩套建圖與雙向等價、擬陣歸約的圖形限制，以及兩套歸約的規模界。Lean 也核驗各項向量定義的轉換，並證明擬陣圖上的忠實表示自動使用相異的非零方向。來源問題的困難性引用已發表的定理，位元複雜度及各定義轉換的圖形限制由論文說明。

```bash
lake build MatroidOrthogonality OrthogonalConventions SparseEditHardness HardnessFeasibility
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

## Zenodo DOI

- Three-Dimensional Orthogonal Embeddability Is ∃ℝ-Complete · [10.5281/zenodo.24682369](https://doi.org/10.5281/zenodo.24682369)
