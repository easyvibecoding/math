# Lexicographic Canonicity Is coNP-Complete on Square-Free Graphs

[繁體中文](README.zh-TW.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24808657) · [Zenodo v1](https://doi.org/10.5281/zenodo.24687637)

Can you efficiently certify that a graph's labels already give its greatest adjacency word? Arends, Ouaknine, and Wampler asked this in 2011 while searching for small Kochen–Specker systems. Their word reads the strict upper triangle of the adjacency matrix down each column, from left to right. [Original conjecture](https://arxiv.org/abs/1111.3301)

The paper proves both parts of their coNP-completeness conjecture. Hardness holds for connected bipartite graphs without four-cycles, of radius at most three, even with a faithful integer realization in three dimensions supplied with the graph. The reduction uses one vertex per matrix cell. Its edges record the bit, and the two hubs make the row and column orders of the matrix appear in the graph word. [Paper](paper.pdf)

Revision 2 uses a self-contained TeX source and lists Chia Chuan Hsu as the author. The AI use disclosure records the role of GPT-6.2 Sol.

## Proof and reproduction

- The manuscript proves the full reduction. Any matrix improvement lifts to a graph relabeling. Every maximum graph word can be read back as a matrix ordering. The input hardness is Crawford, Ginsberg, Luks, and Roy's 1996 result for row-wise incidence-matrix improvement. [LaTeX](paper.tex) · [Source hardness, Appendix Lemma 9.1](https://www.cs.uoregon.edu/Reports/TR-1996-012.pdf)
- Lean checks the graph is connected and bipartite and has no four-cycle. It checks the exact dot-product incidences and distinct rays, the greedy next-column rule, and the strict row-major order equivalence of the cell signatures. The manuscript proves the forced global block order, the zero-row padding argument, and the complexity transfer. [Lean 4](SquareFreeCanonicity.lean)
- The Python program checks all 682 binary matrices with one to three rows and columns. It independently searches the row-and-column orders and the graph orders, and checks the nonzero integer vectors, orthogonality, and ray distinctness. [Verifier](verify_canonicity.py) · [Results](verification.json)

Use Lean 4.19.0, Python 3.10 or later, and pdfLaTeX for the standalone manuscript. The repository-wide PDF build uses XeLaTeX. The checks use standard-library Python. The local run used macOS arm64 and Linux CI uses Ubuntu 24.04. On Windows use the same Ubuntu steps under WSL 2.

```sh
lake build SquareFreeCanonicity
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/square-free-canonicity/verify_canonicity.py \
  | diff -u research/square-free-canonicity/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```
