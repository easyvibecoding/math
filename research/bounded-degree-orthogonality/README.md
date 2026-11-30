# The Compactness Threshold for Countable Orthogonal Graphs

English · [繁體中文](README.zh-TW.md)

[Paper](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24691398) · [Degree-four Lean proof](DegreeFourChain.lean) · [Arithmetic Lean lemmas](BoundedArithmetic.lean) · [Chain certificates](degree-four-verification.json) · [Circuit certificates](arithmetic-verification.json)

**The exact degree threshold is four.** In a countable connected graph of maximum degree three, if every finite induced subgraph has a three-dimensional realization by distinct real directions, then the whole graph does too. This works under both the edge-only and the faithful conventions.

At degree four, a repeating 22-vertex block gives a computable connected bipartite graph without four-cycles. All finite pieces have faithful rational placements. The full graph has no placement even under the edge-only convention. Each pair of successive links forces the squared scalar to drop by at least two in the forward direction, so the chain cannot continue indefinitely.

At maximum degree six, deciding realizability on computable graphs is $\Sigma^1_1$-complete even with faithful rational finite realizability promised. Two projective centers let the construction connect arithmetic cells whose coordinates have already been chosen. This turns an infinite-branch question for a tree into a system of three-dimensional orthogonality constraints. Under the same promise the minimum hardness degree lies between four and six.

## Verification

- Lean checks the degree-four graph's neighbor bound, exact rational block, finite scalar witnesses, arbitrary-placement chart, and global real nonexistence. For the degree-six reduction it checks the normalized arithmetic and connector identities, rational slack representation, and branch extraction from the scalar conditions.
- The manuscript proves the degree-three compactness theorem, the arbitrary-length finite extensions, and the full degree-six reduction.
- Deterministic rational arithmetic verifies five chain prefixes up to 265 vertices and a connected cyclic arithmetic circuit with 243 vertices and eight two-center connections.

## Reproduce

Run from the repository root on Ubuntu 24.04, macOS or WSL 2 with the pinned Lean toolchain and Python 3.10 or newer.

```sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/bounded-degree-orthogonality/verify_degree_four.py | diff -u research/bounded-degree-orthogonality/degree-four-verification.json -
python3 -B research/bounded-degree-orthogonality/verify_bounded_arithmetic.py | diff -u research/bounded-degree-orthogonality/arithmetic-verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The local exact-arithmetic checks ran on macOS 27.2.1 on arm64. The manuscript uses XeLaTeX with a CJK font.

Chia Chuan Hsu 許嘉銓 and GPT-6.2 Sol · v1, December 1, 2026
