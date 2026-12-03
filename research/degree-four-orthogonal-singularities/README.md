# Degree Four and Real Orthogonal Realization Spaces

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Zenodo version DOI](https://doi.org/10.5281/zenodo.24766932)

How much algebra can be encoded if each direction is perpendicular to at most four others? Finite connected bipartite graphs without four-cycles already give universality for pointed real germs of schemes of finite type over ℤ or ℚ. Near the chosen faithful realization, the local scheme is an open chart of the input germ times a smooth factor. In particular, the construction preserves nilpotents. For connected graphs of maximum degree three, the local equations reduce to at most one equation in a smooth chart, so this universality cannot hold at degree three.

Both examples have different projective directions at every vertex and perpendicularity exactly on edges.

| Graph | Vertices | Edges | Local dimension | Tangent dimension |
|---|---:|---:|---:|---:|
| [Corey–Luber catalogue, real rational chart](prior-matroid/chart.tex) | 24 | 38 | 10 | 11 |
| [Independent arithmetic construction](construct/CHART.md) | 143 | 232 | 54 | 55 |

Both germs are a transverse node, locally of the form `uv = 0`, times a smooth factor. The 24-vertex construction uses row 67 of the [published companion data](https://github.com/dcorey2814/matroidRealizationSpaces/blob/9b1a60a9785a7be75819091c550df44ac64b6557/d3n12/singular_3_12.dat#L67). [Corey and Luber's paper](https://arxiv.org/abs/2307.11915v2) already classifies the underlying complex matroid space as singular. The new transfer theorem is for finite, degree-four faithful orthogonality, with an explicit local product. It builds on [incidence universality](https://arxiv.org/abs/1202.3934), [orthogonal universality without the degree cap](https://hexagonmath.org/2612.00181v1), and the [bounded-degree arithmetic construction](https://doi.org/10.5281/zenodo.24692580).

## Replay

From the repository root, use Python 3, the repository's Lean 4 and mathlib toolchain, and XeLaTeX.

```sh
topic=research/degree-four-orthogonal-singularities
python3 -B "$topic/prior-matroid/verify_matroid_node.py"
python3 -B "$topic/construct/witness.py" --check "$topic/construct/witness.json"
lake env lean -DwarningAsError=true "$topic/prior-matroid/MatroidNode.lean"
lake env lean -DwarningAsError=true "$topic/NodeGerm.lean"
work=$(mktemp -d)
(cd "$topic" && xelatex -halt-on-error -output-directory="$work" paper.tex && xelatex -halt-on-error -output-directory="$work" paper.tex)
```

The first checker can also take `--source` with the pinned catalogue file to confirm the selected record. The Python checks cover the exact finite graph certificates. Lean checks the smaller graph's integer realization, local factorization and determinant, plus the arithmetic node's coordinate identities and tangent-velocity obstruction. The [cell and wire charts](universality/charts.tex), scheme universality, and subcubic obstruction are established in the written proof. An independent review checked the wire inverse over local rings and tested a perturbation over the dual numbers.
