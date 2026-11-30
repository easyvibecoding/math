# 三維正交實現空間與立方格猜想

[English](README.md) · [論文](paper.pdf) · [Lean 4](OrthogonalRealizationSpaces.lean) · [21 頂點圖資料](quadratic-field-graph.json)

**只用圖的正交限制，就能實現任何在 $\mathbb Z$ 上有限型的代數奇異性類型。** 這張圖可以同時連通、二分而且沒有四環。每個頂點代表一個不同的射影方向。結果同時涵蓋只要求邊正交的版本，以及要求邊恰好對應正交配對的忠實版本。

證明從 Lee–Vakil 的點線關聯概形出發。忠實正交實現概形可寫成固定框架的關聯概形與 $\operatorname{PGL}_3$ 乘積的一個開子概形。投影是光滑滿射，保留奇異性類型，每個幾何纖維有八維。對簡單秩三擬陣，列出全部秩二平坦後，只要求邊正交的實現概形就是帶標籤擬陣實現概形的一個開子概形。 [Lee–Vakil](https://arxiv.org/abs/1202.3934) · [前一篇正交嵌入論文](../orthogonal-embeddability/README.zh-TW.md)

文中也給出一張 **21 個頂點、34 條邊**的圖。在特徵為零的域 $K$ 上，三維正交嵌入存在的充要條件是 $x^2=2$ 在 $K$ 有解。因此它能嵌入 $\mathbb R^3$ 和 $\mathbb Q(\sqrt 2)^3$，且沒有有理座標的嵌入。這反駁了 Arends、Ouaknine 與 Wampler 在 2011 年提出的立方格猜想。 [原文猜想 5](https://arxiv.org/abs/1111.3301)

固定框架後，精確的關聯概形是 $\operatorname{Spec}(\mathbb Q[x]/(x^2-2))$。實數上的忠實正交實現概形有兩個代數不可約分支。

後續論文證明複數 Hermitian 正交嵌入的複雜度，並研究完整的三能階量測基底。 [三維 Hermitian 正交與三能階量測](../hermitian-orthogonality/README.zh-TW.md)

## 重現與驗證

Lean 驗證立方格猜想的反例與 21 頂點圖的數域充要條件，包含 $\mathbb Z[\sqrt 2]$ 裡的有限關聯表。它也驗證無限域上的擬陣等價定理、得到忠實實現的對偶剪切，以及任意交換環上可逆子式座標圖的法向量唯一性。概形同構與奇異性普遍性的證明收錄在論文。

Python 程式用精確整數算術檢查一組忠實實現的所有內積與外積，並檢查圖的連通性與無四環性質。以下指令從 repo 根目錄執行，Ubuntu、macOS 與 WSL 2 皆適用。需要 Lean 4、Python 3.10 以上及 XeLaTeX。

~~~sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-realization-spaces/verify_quadratic_field.py |
    diff -u research/orthogonal-realization-spaces/quadratic-field-graph.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~

## Zenodo DOI

- Orthogonal Realization Spaces and the Cubic Grid Conjecture · [10.5281/zenodo.24682260](https://doi.org/10.5281/zenodo.24682260)
