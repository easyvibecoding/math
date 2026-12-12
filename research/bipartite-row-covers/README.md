# Row Covers and Adaptable Choosability of Complete Bipartite Graphs

English · [繁體中文](README.zh-TW.md) · [Preprint](paper.pdf) · [LaTeX](paper.tex) · [Lean](RowCovers.lean) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119666)

Chia Chuan Hsu · 12 December 2026 · Version 1

**Nineteen right vertices are necessary and sufficient to defeat adaptable three-list colouring on $K_{4,n}$.** Each edge has a prescribed colour. A choice fails on an edge only when both endpoints and the edge have that colour. In the certificate on page 3, the nineteen right vertices collectively rule out all 81 choices on the left.

For $n\ge4$, the ordinary and adaptable choice numbers are both 3 through $n=18$, 4 for $19\le n\le255$, and 5 from $n=256$. This corrects the ordinary and adaptable entries at 19 and 20 in [Casselgren and Eriksson, arXiv:2509.13913v1, Corollary 3.3](https://arxiv.org/pdf/2509.13913v1#page=8). The ordinary value at 19 was already recorded by [Hoffman, Johnson and Wantland, p. 252](https://ajc.maths.uq.edu.au/pdf/13/ocr-ajc-v13-p247.pdf#page=6).

## What the proofs cover

* **Theorem 1.** With $q+1$ left vertices and lists of size $q\ge2$, the first obstruction occurs at $q^q-(q-1)^q$ for both models. The proof equips a star of intersecting lists with edge colours and proves the known ordinary lower bound by counting choices in the star and triangle cases.
* **Theorems 3 and 4.** For $q+r$ left vertices, let $A_r(q)$ and $N_r(q)$ denote the least number of right vertices admitting adaptable and single-conflict obstructions, respectively. As $q\to\infty$ with $1\le r=o(\sqrt q)$, we prove $A_r(q)\le(1+o(1))(1-e^{-1})^r q^q$ and $N_r(q)\sim 2^{-r}q^q$. The first estimate is an upper bound. The second uses a finite cover by pairs of coordinate lines and allows repeated centres.
* **Related results.** At $q=3,r=1$ the general cross construction gives eighteen rows. [A separate seventeen-row certificate](../k4n-single-conflict/README.md) is optimal for single conflicts. The nineteen-row adaptable example has adjacent lists sharing two colours. [The separation problem](../separated-list-thresholds/README.md) has its own threshold.

## Verification

[RowCovers.lean](RowCovers.lean) checks the explicit obstruction at 19 for lists of size three. In namespace `RowCovers`, `list_sizes` and `cover` verify the data and all left choices, while `not_adaptable_19` and `not_choosable_19` refute the two universal guarantees. The additional theorems `adaptable_threshold` and `choosable_threshold` prove the three-list guarantees on $K_{4,n}$ exactly when $n\le18$, for every natural $n$. The variable-$q$ and asymptotic results have written proofs.

[reproduce.py](reproduce.py) enumerates all 81 choices against the edge rule and compares the row parameters to the Lean constructors. The [recorded output](output.txt) shows 75 single and six double hits. It also checks four finite products of stars and every syndrome for six small prime-field cross covers. The checks use no random input. They test the constructions on the stated inputs and do not establish the general bounds.

From the repository root with Lean 4.19.0 via Lake, Python 3.10 or newer and XeLaTeX on Ubuntu 24.04 or macOS, run the following commands. Windows users can use Ubuntu under WSL 2.

```
lake build RowCovers
bash scripts/build-papers.sh /tmp/rowcovers-papers research/bipartite-row-covers/paper.tex
cd research/bipartite-row-covers
python3 -B reproduce.py | diff -u output.txt -
```

Release checks used an Apple M2 running macOS 27.2.1 and Python 3.15.2. OpenAI Codex (GPT-6) assisted with the derivations, literature search, proofs, code, writing and review.
