# 三維正交嵌入的計算複雜度

[English](README.md) · 繁體中文

Chia Chuan Hsu 許嘉銓 · 2026 年 12 月 2 日修訂稿

主定理解決 CG-Open16 所引用的嵌入版本。每個頂點都要使用相異的射影方向，即使圖是無四環的連通二分圖，判定仍是 ∃ℝ-complete。同一圖類也適用於忠實版本。若按綜述的字面讀法只要求座標相異，同一方向可重複使用。論文也證明任意長度的相異座標向量版與其允許零向量的版本皆為 ∃ℝ-complete。[論文 PDF](paper.pdf) · [CG-Open16 原文](https://arxiv.org/html/2407.18006v1) · [被引用的原始定義第 2 節](https://people.mpi-sws.org/~joel/publications/ks11.pdf#page=5)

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
- **相異單位向量。** 每個頂點複製成兩個，可用一對反向單位向量。反過來，用 Hall 婚配定理選出互異方向。這個構造保留連通及二分性，原圖的每條邊都會在新圖產生四環。[Lean 定義轉換](OrthogonalConventions.lean)

## 與 Dawar–Shah 的關係

他們的構造每個最大團都是三角形，弱表示可轉成符合 Definition 5.2 的秩一投影。Proposition 6.7 的叉積編碼允許兩個運算元共用方向。修訂稿給出一個叉積無定義、輸出圖卻有秩一解的反例，也用五環加中心頂點找出 Lemma 6.6 對任意秩投影的反例。本文用帶有防退化構件的實數算術歸約證明弱版本困難性。 [LICS 論文](https://doi.org/10.4230/LIPIcs.LICS.2026.37) · [完整證明 §6.1](https://arxiv.org/html/2602.24164v1#S6.SS1)

## 重現驗證

Lean 核對兩套建圖與雙向等價、擬陣歸約的圖形限制，以及兩套歸約的規模界。Lean 也核驗各項向量定義的轉換，並證明擬陣圖上的忠實表示自動使用相異的非零方向。論文引用已發表的來源問題困難性，給出位元複雜度與各轉換適用的圖類。[Lean 4 也完整驗證兩個 Dawar–Shah 反例](DawarShahCounterexamples.lean)，涵蓋精確的語法圖與三角形補全、CKE 輸出上的 Definition 5.2 條件，以及五環輪圖無秩一表示。定理可直接套用到任何至少有兩個頂點的有限簡單因子圖。

```bash
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

## Zenodo 版本

- v2（2026 年 12 月 2 日），CG-Open16 補強稿 · [10.5281/zenodo.24738458](https://doi.org/10.5281/zenodo.24738458) · [Hexagon 2612.00273v1](https://hexagonmath.org/abs/2612.00273v1)
- v1（2026 年 11 月 30 日），初稿 · [10.5281/zenodo.24682369](https://doi.org/10.5281/zenodo.24682369)
