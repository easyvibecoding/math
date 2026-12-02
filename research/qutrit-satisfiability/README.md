# Strong Satisfiability for Complex Qutrit Projections

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Lean 4](QutritSatisfiability.lean) · [Exact replay](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24746047)

Can compatible tests on a single three-level quantum system encode arbitrary real polynomial feasibility? In the partial Boolean algebra of projections on $\mathbb C^3$, deciding whether a meaningful assignment gives a formula the value $I$ is $\exists\mathbb R$-complete. The hardness construction uses only clauses of the forms $\neg p\vee\neg q$ and $p\vee q\vee r$.

A 117-variable collection of orthogonal basis constraints forces a designated projection to have rank one. Its proof tracks the ranks of four consecutive subspaces inside a fixed orthogonal complement. In the normalized projective chart, the constraints $yz=-1$ and $\bar y z=-1$ force $y$ to be real. The second equation is imposed by a Hermitian orthogonality clause.

## Verification

Lean 4 checks the disjointness implication of the guards, the four-step rank bound, rank-one forcing, and the Hermitian scalar identities. The paper proves the witnessed extensions, the incidence construction, and the full complexity classification. An independent review checked both directions of the reduction. The Python replay uses exact integer and rational arithmetic and includes a rank-only false positive, 49 Gaussian-rational addition and multiplication cases, and two real inputs that evade range checking if the square-root variables may be complex.

Use Lean 4.19.0 and Python 3.10 or later from the repo root.

```sh
lake build QutritSatisfiability
python3 -B research/qutrit-satisfiability/check.py | diff -u research/qutrit-satisfiability/results.json -
```

The compiler accepts a JSON object with a variable count and an explicit clause list, using zero-based indices. For example, this instance has the real solution $x_0=1$, $x_1=2$.

```json
{"variables":2,"clauses":[["one",0],["add",0,0,1],["inv",0,0]]}
```

Save it as `instance.json` and run the compiler to export the qutrit formula.

```sh
python3 -B research/qutrit-satisfiability/compile.py instance.json > formula.json
```

Every record in `negative_pairs` represents $\neg p\vee\neg q$, and every record in `positive_triples` represents $p\vee q\vee r$. All clauses are conjoined. The replay checks the compiler's output structure and the small arithmetic examples. The compiler produces formulas for the exact feasibility problem.
