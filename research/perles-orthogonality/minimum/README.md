# The Minimum Order of a Nonrational Orthogonality Graph

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Lean 4 identity](ForcedExtra.lean) · [Zenodo v3](https://doi.org/10.5281/zenodo.24766917)

**The minimum is 13 vertices.** Every graph on at most 12 vertices with a real three-dimensional realization by distinct projective rays has a rational realization under the same convention. This holds both with orthogonality required on edges and with orthogonality exactly on edges. The 13-vertex construction and its Lean 4 proof are in the companion paper. [Companion paper, Zenodo v3](https://doi.org/10.5281/zenodo.24766917)

The lower bound identifies 71 square-free connected 3-cores. There are 41 faithful integer realizations, one edge-only integer realization with a forced extra perpendicular pair, and 29 exclusions by certified subgraphs. All 96 one-step and 648 ordered two-step rigid extensions of the smaller realizable cores have faithful integer realizations. Free extensions and empty cores are handled by the paper's rationalization argument.

## Replay

Use Python 3.10 or newer, nauty 2.8.8, and the pinned obstruction catalogue. Download the upstream catalogue at the fixed revision and pass its local path. The checker compares the full file against SHA-256 `78057cb44c36f84f30846f3f4df9741c325e0f21e575fcee4fd0b469973bb3f4` before it accepts any embedded row. [Nauty distribution](https://pallini.di.uniroma1.it/) · [Pinned KS24 catalogue](https://raw.githubusercontent.com/BrianLi009/KS24/88c9702/data/obstructions/libstarstar.txt)

Run the following from this directory with the executable paths supplied as shown. The first command reconstructs the census and checks the integer witnesses, obstruction injections, and the entire attachment replay. The second reconstructs the census by vertex insertion and calls only the isomorphism labeller.

~~~sh
python3 -B check.py --geng /path/to/geng --catalogue /path/to/libstarstar.txt |
    diff -u checked.json -
python3 -B extension_census.py /path/to/labelg | diff -u extension-census.json -
~~~

From the math repository root with Lean 4.19.0 and Mathlib, the formal identity can be checked with `lake env lean -DwarningAsError=true /absolute/path/to/ForcedExtra.lean`. This identity concerns the normalized exceptional case. The census and integer certificates use the commands above. Real exclusions from library injections use the published nonembeddability certificates. [Li–Ganesh, Section 5 and Appendix F](https://arxiv.org/html/2611.35799v1#S5) · [Companion Lean 4 proof](https://github.com/easyvibecoding/math/blob/16a73e93f7ab90f41b98cf5002d8820047fb73c0/research/perles-orthogonality/PerlesOrthogonality.lean)
