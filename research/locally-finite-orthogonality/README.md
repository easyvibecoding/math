# A Degree-Five Counterexample to Compactness for Three-Dimensional Orthogonal Realization

English · [繁體中文](README.zh-TW.md)

[Paper](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24690003) · [Lean 4](OrthogonalChain.lean) · [Exact arithmetic results](verification.json)

A twenty-vertex incidence block and a five-vertex bridge repeat along a one-way chain. Each vertex has at most five neighbors. Every finite induced subgraph admits a faithful rational realization by distinct directions in three dimensions. The full graph has no real realization by distinct directions even when only edges prescribe orthogonality.

Each block forces an input-output relationship, and the bridge preserves the scalar encoded by four matching pins. The recurrence is $x_j=1+x_{j+1}^2$. Finite prefixes can start at their far end and work backward. An infinite sequence would decrease by at least $3/4$ at each step while all terms stay at least one. The finite prefixes also have pathwidth at most nineteen and require exponentially many bits in explicitly written rational coordinates.

## Verification

- Lean verifies the exact canonical block, calibration of arbitrary realizations, cross-ratio transfer, absence of a full real placement, the degree bound, and the finite recurrence witnesses and their growth.
- The manuscript proves rational realization of every finite prefix, the absence of four-cycles, the pathwidth bound, and the rational-coordinate bit bound.
- The Python reproducer constructs and checks faithful rational realizations for prefixes of 1, 2, 4, 7 and 12 blocks. The largest has 295 vertices and 504 edges.

## Reproduce

Run from the repository root on Ubuntu 24.04, macOS or WSL 2 with the pinned Lean toolchain and Python 3.10 or newer.

```sh
lake build OrthogonalChain
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/locally-finite-orthogonality/verify_chain.py | diff -u research/locally-finite-orthogonality/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The deterministic example sweep ran on macOS 27.2.1 on arm64. Manuscripts use XeLaTeX with a CJK font.

Chia Chuan Hsu 許嘉銓 and GPT-6.2 Sol · v1, December 1, 2026
