# 固定三維正交實現的接合

[English](README.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24686347)

兩塊正交圖要共用一些方向時，每一塊還能怎麼動？只固定一個方向，可以靠連續旋轉避開碰撞。固定兩個不垂直的方向時，每塊只剩兩種射線配置，接合變成奇偶條件。固定兩個垂直方向時，則剩四種選擇。

在四種選擇的情況下，每塊只有一個私有方向時，只要求邊垂直的接合問題可在多項式時間判定。增為兩個私有方向就達到 NP 完全。歸約把原圖的每條邊做成一塊，兩個端點分別對應兩個私有方向。另一個整數座標構造讓每塊都是八頂點的樹，接合後也仍是一棵樹。困難性針對維持各塊既有形狀的等距接合。

## 研究材料

- [PDF 論文](paper.pdf)及 [LaTeX 原稿](paper.tex)
- [Lean 4 證明](OrthogonalGluing.lean)
- [精確整數驗證器](verify_gluing.py)及[實測紀錄](verification.json)

Lean 驗證固定兩個座標軸的實數等距變換，在射線上只有四種作用。也證明產生的圖是一棵樹，而且這些構件能以相異方向接合，恰好等價於原圖有合法的四邊著色。一般介面分類、複雜度推論和忠實正交的延伸收錄於論文。

程式逐一核對每塊的整數座標及兩塊之間的所有擺法。對 $K_{4,4}$，著色可組成 98 頂點的忠實正交實現。對 $K_5$，四組匹配最多只能覆蓋十條邊中的八條，因此 62 頂點的實例無法接合。

## 重現

從儲存庫根目錄執行。使用 Lean 4.19.0、Python 3.10 以上及 XeLaTeX。本機在 macOS arm64 核對，GitHub Actions 在 Ubuntu 24.04 執行相同驗證程式。

```sh
lake build OrthogonalGluing
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-gluing/verify_gluing.py \
  | diff -u research/orthogonal-gluing/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```
