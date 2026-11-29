# Math

English · [繁體中文](README.zh-TW.md)

[![Research checks](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

A workspace for ongoing mathematics research. Each topic has a directory with a README linking to manuscripts, proofs, experimental results, and reproduction commands.

## Research

| Topic | Results and verification |
|---|---|
| [Incremental multi-keyword search from edit intervals](research/revision-search/README.md) | Ranked first. With edit records available, exact overlapping counts for 48 patterns on six SQLite and CPython files are 24.1–42.5× faster than the fastest full scan. [Paper](research/revision-search/paper.pdf) · [Lean 4 proof](research/revision-search/RevisionSearch.lean) |
| [Exact shortest paths under temporary road closures](research/road-routing/README.md) | Ranked second. Across three original road networks with 32 road changes per query, the method is 2.92–3.62× faster than bidirectional ALT using the same landmarks. [Paper](research/road-routing/paper.pdf) · [Lean 4 proof](research/road-routing/RoadRouting.lean) |
| [Faster SQL equijoin counts with shared cutoffs](research/window-joins/README.md) | Ranked third. On real Divvy records, shared-cutoff queries are 1.76–6.19× faster than the fastest native baseline, including index construction. DuckDB checks individual results. [Paper](research/window-joins/paper.pdf) · [Lean 4 proof](research/window-joins/WindowJoins.lean) |
| [Exact counting on high-girth planar graphs](research/graph-counting/README.md) | One query still suffices when the planar bipartite query graph must stay connected after deleting any one vertex. A compact variant preserves a linear bound on $N/g$. [Biconnected reduction](research/graph-counting/biconnected-counting.pdf) · [Earlier follow-up](research/graph-counting/one-query.pdf) |
| [Selected-output Laplacian solves on long paths](research/path-solve/README.md) | Branching patches can be solved exactly with a fixed exterior network. On IBM PG2 with 768 edge changes per scenario, patch refactorization is 6.07× faster than CHOLMOD updates on the same condensed patch. A graph theorem also determines the generic minimum dimension of the response space. [Branching patches](research/path-solve/branching-patches.pdf) · [Earlier follow-up](research/path-solve/corridor-scenarios.pdf) |
| [Sudoku candidate counts, girth, and second solutions](research/sudoku-girth/README.md) | [Girth and second solutions](research/sudoku-girth/paper/sudoku-girth.pdf) · [Candidate compression and #SAT](research/sudoku-girth/paper/candidate-excess.pdf) · [Sharp girth bounds and global support](research/sudoku-girth/paper/sharp-girth.pdf). See the [Lean 4 proofs](research/sudoku-girth/formal/README.md) and [reproduction guide](research/sudoku-girth/research/followups.md). |

The high-girth counting and selective-solve studies both start from unbranched paths. The counting construction lengthens edges to control girth. The solver compresses paths and then recovers the requested entries.

The first three topics were ranked by their estimated chances of success before research began. Edit locations directly bound the text regions that must be searched again. Road-network vertex degrees give an initial estimate of how much the graph can be compressed. The benefit for equijoins depends on cutoff reuse and the preprocessing costs of the strongest baselines.

To continue a study, start with its README and reproduction commands. [Research workflow](AGENTS.md)

## Verification and builds

The papers on text search, road routing, equijoins, and Sudoku, along with the four follow-up papers, are credited to **Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol**. The three Sudoku papers and their original commit history are in `research/sudoku-girth`. GitHub Actions builds eight Lean libraries, audits theorem dependencies, reruns native reference checks and four Sudoku verification reports, and rebuilds and uploads ten papers as PDFs.

Run these commands from the repository root. Elan selects Lean through `lean-toolchain`. Native checks require C++20 and Python 3. Building the papers requires XeLaTeX, TikZ, and `Noto Serif CJK TC` or `Songti TC` on macOS.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
bash scripts/check-native.sh
bash scripts/check-sudoku.sh
bash scripts/build-papers.sh "$(mktemp -d)"
```

Each topic README provides complete reproduction commands for public datasets. The small native checks run without downloading a dataset. The [GitHub Actions configuration](.github/workflows/research.yml) lists the fonts and installation commands used on Ubuntu.
