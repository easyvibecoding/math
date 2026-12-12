# The Single-Conflict Chromatic Number of K(4,n)

English · [繁體中文](README.zh-TW.md) · [Preprint](paper.pdf) · [LaTeX manuscript](paper.tex) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25116874)

**Seventeen right vertices are necessary and sufficient to defeat three colours.** This gives 3 for n = 5–16 and 4 for n = 17–18, filling the range identified after [Corollary 3.4 of Casselgren and Eriksson](https://arxiv.org/pdf/2509.13913v1#page=8). The full formula for n ≥ 4 has breakpoints at 17 and 256.

A row of [the certificate](witness.txt) gives two words a and b. Edge i forbids the pair of digits at position i. To block a left word the matching positions must expose all three right colours. A row can therefore block at most five words. Sixteen rows miss at least one of the 81 words. Table 1 gives a blocking row for each word using seventeen rows.

[Lean 4.19.0](K4nConflict.lean) proves Theorem 1 for all natural n, including zero. The declaration `K4nConflict.threshold` quantifies over arbitrary pairs of local words at each right vertex and requires simultaneous choices on both sides. Corollary 2 uses written arguments for the other palette sizes. The comparison with adaptable and separation choosability uses Corollary 3.3 of the cited paper.

## Reproduce

From the repository root with its pinned Lake toolchain, Python ≥ 3.10 and XeLaTeX on Ubuntu 24.04 or macOS (WSL 2 on Windows):

```sh
lake build K4nConflict
bash scripts/build-papers.sh /tmp/k4n-papers research/k4n-single-conflict/paper.tex
cd research/k4n-single-conflict
python3 -B reproduce.py | diff -u output.txt -
```

The [checker](reproduce.py) enumerates 6,561 row types, checks each grid entry, counts coverage and checks the stored witness against Lean, TeX and the final search state. [Output](output.txt) shows 77 single and four double hits. Run without Python optimization.

The optional [search](search.cpp) used an MT19937 seed of 123, at most 5,000 restarts and 50,000 steps per restart. Each move tries to cover a missed word. The [trace](search-output.txt) records improvements as a miss count and 17 cross indices. Divide an index by six to get the centre in base three, least significant digit first. The remainder selects 01, 02, 12, 03, 13 or 23 as variable positions, indexed from zero. Floating-point acceptance can affect the path. The proof does not require repeating the search.

```sh
c++ -O3 -std=c++17 search.cpp -o /tmp/k4n-search
/tmp/k4n-search | diff -u search-output.txt -
```

Release checks ran on Apple M2, macOS 27.2.1, Apple clang 21.0.0 and Python 3.15.2. The original investigation was recorded as vibe-research topic `k4n-single-conflict`, claims C001–C003. This directory contains all inputs for checking the paper.
