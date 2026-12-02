# The Degree-Four Threshold for Rank-Three PSD Completion at Zero Edges

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Lean 4](DegreeFourPSD.lean) · [Exact replay](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24746617)

The matrix has unit diagonal, zero entries on specified edges, and free entries on nonedges. For maximum degree at most three, a real positive semidefinite completion of rank at most three exists exactly when there is no $K_4$ component. On connected 4-regular graphs with clique number three, deciding feasibility is $\exists\mathbb R$-complete. The same hardness holds for exact rank three.

A five-vertex block copies a vector's direction across its independent terminals. Chaining these blocks distributes incident edges across vertices of degree at most four. An octahedron with one edge removed fills two remaining degree slots without imposing any restriction on the two boundary vectors. The 6-vertex octahedron is feasible. The 7-vertex complement of a cycle is a smallest infeasible 4-regular $K_4$-free instance.

## Verification

Lean 4 verifies the rank-three Gram equivalence, propagation of ray directions, the extension through an octahedral filler, and the seven-vertex impossibility. The manuscript proves the complete graph reduction and the subcubic classification. The exact replay checks a 378-vertex lifted Gram witness, including 14 fillers attached twice to the same old vertex.

Run the checks from the repo root with Lean 4.19.0 and Python 3.10 or later.

```sh
lake build DegreeFourPSD
python3 -B research/degree-four-psd/check.py | diff -u research/degree-four-psd/results.json -
```

The reduction reads a JSON graph with a vertex count and a zero-based edge list. For example, save `{"vertices":3,"edges":[[0,1],[1,2],[0,2]]}` as `triangle.json` and run the following command to produce a connected 4-regular instance with the same answer.

```sh
python3 -B research/degree-four-psd/reduce.py triangle.json > regular.json
```

Every listed edge in the output specifies a zero entry. The vertex count determines the unit diagonal.
