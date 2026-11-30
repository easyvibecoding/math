# Orthogonal Realization Spaces and the Cubic Grid Conjecture

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Lean 4](OrthogonalRealizationSpaces.lean) · [21-vertex graph](quadratic-field-graph.json)

**A graph of orthogonality constraints can have any algebraic singularity type of finite type over $\mathbb Z$.** The graph can be connected and bipartite, with no four-cycles. Each vertex represents a distinct projective direction. The result applies both when edges prescribe orthogonality and when the graph must record exactly the orthogonal pairs.

The proof turns Lee–Vakil's framed point–line incidence schemes into orthogonal realization schemes. The faithful orthogonal scheme is an open of the framed incidence scheme times $\operatorname{PGL}_3$. Its smooth surjective projection retains the singularity type and adds eight dimensions in each geometric fiber. For a simple rank-three matroid, using all rank-two flats gives an open immersion of the edge-only orthogonal scheme into the labelled matroid realization scheme. [Lee–Vakil](https://arxiv.org/abs/1202.3934) · [Earlier paper on embeddability](../orthogonal-embeddability/README.md)

The paper also gives a graph with **21 vertices and 34 edges**. Over any field $K$ of characteristic zero, it has a three-dimensional orthogonal realization exactly when $x^2=2$ has a solution in $K$. It embeds over $\mathbb R$ and $\mathbb Q(\sqrt 2)$. Its realization space has no $\mathbb Q$-point. This refutes the cubic grid conjecture of Arends, Ouaknine, and Wampler, which proposed that every real embedding can be replaced by a cubic grid embedding. [Conjecture 5](https://arxiv.org/abs/1111.3301)

In the fixed frame the exact incidence scheme is $\operatorname{Spec}(\mathbb Q[x]/(x^2-2))$, and the faithful orthogonal scheme over $\mathbb R$ has two algebraic irreducible components.

The follow-up establishes complex Hermitian hardness and studies complete qutrit measurements. [Hermitian Orthogonality and Qutrit Measurements](../hermitian-orthogonality/README.md)

## Verification

Lean checks the cubic grid counterexample and both directions of the field test, including the finite incidence table in $\mathbb Z[\sqrt 2]$. It also checks the infinite-field matroid equivalence, the dual shear giving faithful realizations, and the common-normal formula on a unit-minor chart over any commutative ring. The scheme identifications and singularity universality are proved in the paper.

The Python verifier checks connectivity, the absence of four-cycles, and every dot and cross product of one explicit faithful realization with exact arithmetic. Run from the repository root on Ubuntu, macOS, or WSL 2 with Lean 4, Python 3.10 or later, and XeLaTeX.

~~~sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-realization-spaces/verify_quadratic_field.py |
    diff -u research/orthogonal-realization-spaces/quadratic-field-graph.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~

## Zenodo DOI

- Orthogonal Realization Spaces and the Cubic Grid Conjecture · [10.5281/zenodo.24682260](https://doi.org/10.5281/zenodo.24682260)
