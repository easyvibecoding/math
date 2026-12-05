# 把 Craig 的自由譜隙接到量子 Dobrushin 定理

[English](README.md) · [論文 PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](CraigDobrushin.lean) · [常數核對程式](verify_constants.py) · [Zenodo 版本 DOI](https://doi.org/10.5281/zenodo.24855446)

[單點四次作用的延伸](onsite/README.zh-TW.md) 給出更大的充分門檻，以及整段插值的全溫度指數衰減界。[幾何穩定性的延伸](geometry/README.zh-TW.md) 進一步處理容許規範背景和 Berry 曲率。

Craig 的自由譜隙下界 $g=0.4504$ 可以保留到 Majorana 係數，進而為整段插值算出溫度一致的弱耦合充分門檻。把每個粗格點看成包含 81 個子格點和四個自旋分量。單一顏色有 324 個複數模式，完整顏色表示有 4,860 個。寫 $H_s=A+\mathrm i B$，逐格點的酉基底變換把純虛 Hermitian 矩陣 $h=\mathrm i\begin{psmallmatrix}B&A\\-A&B\end{psmallmatrix}$ 變成 $H_s\oplus(-\bar H_s)$。譜離零的距離、最近鄰範圍及跳躍塊範數都保留下來。多體哈密頓量採用 $d\Gamma(H_s)$ 的正規化，相差的半跡只是一個常數。 [Craig，(172)、(177)、(179)–(180)](https://arxiv.org/html/2610.09093v1#A2) · [自由下界證書](../craig/free_gap.md) · [Dobrushin，§2.3](https://arxiv.org/html/2611.27873v2)

## 多體弱耦合與缺陷衰減

每個 $V(Z)$ 為偶、自伴，只在單點或最近鄰點對上有作用。完整顏色版本允許混色。令 $J=\sup_x\sum_{Z\ni x}\|V(Z)\|$，實際強度為 $u=|\lambda|J$。例如每個格點加入 $\lambda n_{x,1}n_{x,2}$ 時，$J=1$。下表每列都保證任何正溫度的平衡態唯一，基態唯一且多體基態譜隙至少 $0.4$。

| 每粗格點複數模式數 | 充分門檻 $u\le$ | $b$ | 局部影響前因子 $C_{\rm loc}$ | 無缺陷相關前因子 $C_{\rm cov}$ |
|---:|---:|---:|---:|---:|
| 324 | $2^{-1460}$ | $1/128000$ | $2^{380}$ | $2^{174}$ |
| 4,860 | $2^{-1580}$ | $1/448000$ | $2^{400}$ | $2^{178}$ |

設 $S$ 為缺陷所有作用項的支撐聯集，$Y$ 為觀測 $O$ 的支撐。以粗格點曼哈頓距離計，對任何正溫度與任何缺陷平衡態 $\rho$，有

$$
|\rho(O)-\omega(O)|\le C_{\rm loc}\|O\|\sum_{y\in Y}e^{-b\sqrt{d(y,S)}} .
$$

缺陷可有任意強度和範圍，條件是每項為偶、自伴，且 $\sup_x\sum_{Z\ni x}|Z|\|\Psi(Z)\|<\infty$。無缺陷時，兩個觀測的相關絕對值至多 $C_{\rm cov}\|O_1\|\|O_2\|\min(|X|,|Y|)e^{-b\sqrt{d(X,Y)}}$。 [Dobrushin，Hypothesis 4.6、Theorem 4.9、Corollaries 4.11、4.13](https://arxiv.org/html/2611.27873v2)

常數由明確的負頻濾波器、有限球截斷及加權 Schur 列和估計推出，屬於保守的通用充分證書。在 $s=1$ 的平帶子空間選兩個能量 $+1$ 的模式，上述單點四次作用給出局部能量 $0,1,1,2+\lambda$。當 $\lambda>-2$，多體譜隙恰是 $\min(1,2+\lambda)$。這個例子顯示通用門檻和特定模型的真實門檻可以相差很大。

## 二次缺陷的指數界

另考慮作用在自由背景上、支撐於有限 $S$ 的二次缺陷。設其 Majorana 係數改變量為 $Q$，$q=\|Q\|\le0.2252$，並令 $\alpha=\log(1+0.4504/16)\approx0.02776$。對所有正溫度，兩點矩陣的塊變化至多

$$
\frac{16q}{9(0.4504-q)}\,e^{-\alpha[d(x,S)+d(y,S)]}.
$$

同一個 resolvent 估計也給出自由兩點矩陣離對角塊小於 $28.075\,e^{-\alpha d(x,y)}$。此處 $q$ 是單粒子算子範數，上表的 $u$ 是多體局部作用項的逐點範數。

## 重跑與驗證範圍

從 repo 根目錄執行。Python 核對整數門檻、前因子及帶複數跳躍的兩模態 Hamiltonian 正規化。Lean 核對有限矩陣的酉變換和常數不等式。無限晶格、濾波與比較定理的分析推導見論文。這裡的動力學是以 Craig 的 Euclidean 格點核定義的第二量子化哈密頓量。

~~~sh
python3 -B research/verification-representations/dobrushin/verify_constants.py
lake build CraigDobrushin
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~
