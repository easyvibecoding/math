# Certified entrywise approximation for rank-two Gram completion

English · [繁體中文](README.zh-TW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24765625)

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean 4](GramGap.lean) · [Approximation replay](verification.json) · [Hardness replay](gap-verification.json)

With unit diagonal, let `D` be the smallest maximum change in a measured inner product that permits a planar real Gram representation. For any fixed additive precision, paths and cycles admit certified polynomial-time approximation. Already at maximum degree three, distinguishing `D = 0` from `D > 1/(1250 q²)` is NP-hard for each fixed positive integer `q`. The reduction has girth at least `3q`, is bipartite for even `q`, and supplies a rational positive semidefinite completion of rank at most three. The exact difficulty of a single cycle and this fixed-precision degree boundary concern different decisions.

## Structured graphs

For a supplied two-terminal series–parallel expression, phase differences on an equal-angle cyclic grid combine by sumset in series and intersection in parallel. Exact convolution gives soft-O(`|E|(B+1)/epsilon`) bit complexity with fast integer multiplication. Here `B` bounds each rational input's bit length. The certificate consists of a rational unit-vector assignment and an empty-table replay at a lower threshold. This theorem's bit bound uses a quasi-linear multiplication algorithm. The portable Python reference uses the interpreter's integer multiplication.

For cactus graphs, block optima join by rotations at articulation vertices with no increase in the largest edge error. This argument cannot treat every cycle as independent in general. The included `K₂,₃` example has a separately feasible Gram completion on each cycle, yet its common optimum is at least `3/512`.

## Replay

Use Python 3.10 or later from this directory.

```sh
python3 -B gram_sp.py --self-test | diff -u verification.json -
python3 -B gap_replay.py | diff -u gap-verification.json -
proof_path=$(mktemp)
python3 -B gram_sp.py theta.json --epsilon 1/32 > "$proof_path"
python3 -B gram_sp.py theta.json --epsilon 1/32 --check "$proof_path"
```

A graph file contains a postfix array of rational correlation strings and operators `S` and `P`. The checker verifies the upper witness by exact dot products and recomputes infeasibility at the claimed rejected threshold with direct pair enumeration. The `--fast` checker uses the exact packed-convolution implementation. The two arithmetic replays test 240 convolutions, 100 full label enumerations on small meshes, 5 altered certificates, and the reduction's phase tables and supplied higher-rank witnesses on all 1,099 labelled graphs with one through five vertices.

From the repository root with the pinned Lean 4.19.0 toolchain and Mathlib, run `lake env lean -DwarningAsError=true PATH_TO_THIS_DIRECTORY/GramGap.lean`. Lean checks the terminal-difference identities, the relative-phase perturbation estimates and the seven-factor and bounded-degree closed-walk contradictions. The graph encodings, complexity proof and rational mesh algorithm are in the manuscript. Compile the TeX with XeLaTeX twice.

The signed-cycle criterion appears in Eisenberg-Nagy, Laurent and Varvitsiotis. Saxe established fixed-tolerance hardness for Euclidean linkages using short cycles. Cho, Choi, Park and Siggers studied terminal difference sets for finite cyclic graph homomorphisms. The results here concern the fixed-rank Gram entry objective, including a bounded-degree hardness promise and rational lower and upper approximation certificates. [Signed-cycle criterion](https://arxiv.org/abs/1203.6602) · [Saxe's report](https://citeseerx.ist.psu.edu/document?doi=40c783985abafb4ea653373c0ffbfd76f27ab7a5&repid=rep1&type=pdf) · [Cyclic terminal sets](https://arxiv.org/abs/2503.19411)
