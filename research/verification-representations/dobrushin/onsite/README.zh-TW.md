# 單點四次密度交互作用的全溫度指數衰減

[English](README.md) · [論文 PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](OnsiteQuartic.lean) · [Zenodo 版本 DOI](https://doi.org/10.5281/zenodo.24855436)

在每個粗格點選兩個模態 $a,b$，加入一項 $\lambda_x n_{x,a}n_{x,b}$。Craig 的整段插值 $s\in[0,1]$，在每個正溫度下，都有以下等時密度相關上界。距離 $D$ 以粗格點的曼哈頓距離計。單色 324 模態與完整 15 色的 4,860 模態版本使用同一張表。

| 耦合強度上限 $\sup_x|\lambda_x|$ | 密度相關上界 |
|---:|---:|
| $2\times10^{-5}$ | $148e^{-D/200}$ |
| $1.5\times10^{-5}$ | $67e^{-D/100}$ |
| $10^{-5}$ | $118e^{-D/50}$ |

這些界從有限環面傳到週期 Gibbs 態的無限體積極限。若耦合在每格相同，極限是唯一平移不變的 KMS 態。有虛時間間隔時，上界再乘 $e^{-d_\beta(t)/100}$。有限環面的多體基態譜隙至少 $0.01$。 [既有自由譜隙證書](../../craig/free_gap.md) · [樹行列式公式](https://arxiv.org/html/1712.00977v2) · [平移不變變分原理](https://arxiv.org/abs/math-ph/0211016)

若改動前後的單點耦合都落在中間一列，格點 $x$ 的密度期望變化至多 $60000\sum_z|\lambda'_z-\lambda_z|e^{-d(x,z)/100}$。這是弱耦合修改的局部響應界。在較大的門檻下，任意 KMS 態唯一性及任意強度缺陷的純指數界仍待證明。

門檻提高來自兩個步驟。第一，把自由傳播子放入加權的虛時間 $L^2$ 估計，只加總真正出現在作用項裡的兩個模態。第二，用 Prüfer 序列計數，把多體展開的每階成本控制為至多 $(27/4)\alpha\sup_x|\lambda_x|$ 的幾何比。上表是充分門檻與衰減率的取捨，並保留了同一套可檢查的常數推導。[舊的一般 Dobrushin 界](../README.zh-TW.md)

從 repo 根目錄重跑：

~~~sh
python3 -B research/verification-representations/dobrushin/onsite/verify_profiles.py
lake build OnsiteQuartic
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

Python 核對三組有理常數及低階 Prüfer 計數。Lean 核對常數與一項二項式界。無限體積、樹展開和壓力微分的論證見論文。
