# Geometric 3-Configuration Recognition

English · [繁體中文](README.zh-TW.md)

CG-Open15 asks for an exact realization of a cubic bipartite graph by distinct points and distinct straight lines in the real plane. The Compendium establishes membership in `∃ℝ`. In the sources checked through December 5, 2026, we found no claim of a complexity classification for this exact cubic problem. The closest hardness results bound the number of points on a line or the number of lines through a point in separate reductions. [Compendium, CG-Open15](https://arxiv.org/pdf/2407.18006#page=88) · [Pisanski's question](https://mathoverflow.net/q/17635) · [Dobler et al., §4.1](https://arxiv.org/html/2411.13985v4#S4.SS1)

## Results of this investigation

- For a chordless cycle in a connected, four-cycle-free cubic instance, fix its exterior realization. All ways to fill in the cycle are valid fixed directions of one projectivity of a projective line. One binary quadratic and the distinctness and nonincidence tests describe exactly those choices.
- Graphs with a 2-degenerate Levi graph and connected cubic graphs with a cyclic edge cut of size at most five have `RP` decision algorithms based on polynomial identity testing. Every real yes-instance in these classes has a rational realization. The four-edge proof gives rational projective gluing charts. The five-edge proof reduces the last contact to an indefinite quadratic and removes the singular forward-rank case by a motion of one piece. [Four-edge theorem](FOUR-CUT.md) · [Five-edge theorem](FIVE-CUT.md)
- A uniform cubic completion uses a Fano configuration with one incidence deleted. This gives an explicit induced linear-size reduction from faithful subcubic to cubic recognition. Flowers's extension theorem and the use of missing-incidence Fano configurations by Dukes and Iwasaki provide precedents. [Flowers, Thm. 4.2.1 and Cor. 4.2.2](https://dspace.library.uvic.ca/bitstream/handle/1828/6049/Flowers_Garret_PhD_2015.pdf#page=59) · [Dukes and Iwasaki](https://doi.org/10.26493/1855-3974.1685.395)
- The Anti-Pappian gives an exact obstruction to using Martinetti reductions as geometry-preserving rules. Its legal smaller reduction has an integer drawing. A balanced six-contact interface between two fixed rational placements can require solving `x²+x−1=0`. A separate rank-two limiting construction supplies a sufficient real-positive certificate for some balanced interfaces. [Martinetti obstruction](MARTINETTI.md) · [Six-contact analysis](SIX-CUT.md)
- An infinitesimal stress at a faithful connected cubic placement is unique up to scale when it exists. Its existence reduces to a spanning-tree propagation with a check around each fundamental cycle. The same local force rule rules out forcing concurrence of degree-two line terminals when a connected gadget has a spare degree slot. [Stress and boundary tests](STRESS.md)
- Abelian group labellings give exact certificates for realizations on fixed cubic curves. The cyclically six-edge-connected ten-point example is realizable over the integers, but in every faithful realization its ten points lie on no real plane cubic, even with reducible cubics allowed. Ten points are optimal for this obstruction. [Group labellings and proof](CUBIC-LABELS.md)
- A complete quadrilateral with six external connectors gives a randomized polynomial-time recognition theorem on inputs with no cyclic cut of size at most five. Every yes-instance in this class has a rational drawing. There is also a cyclically six-edge-connected family requiring at least one free abscissa per six points for independent generic pinning. [Proof](QUADRILATERAL-PORTS.md) · [Working PDF](quadrilateral-ports.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854120)
- Composing the motions of a cycle basis gives randomized polynomial-time recognition for all connected inputs of girth at least eight. This includes girth twelve at cyclic edge connectivity six. Every yes-instance in this class has a drawing over a real field of degree at most two. [Working PDF](cycle-flex.pdf) · [Stress propagation](CYCLE-FLEX.md#self-stress-cycle-products-and-return-derivatives) · [Decision algorithm and bit bound](CYCLE-FLEX.md#5-the-recognition-algorithm-and-its-bit-complexity) · [Determinant sign test](CYCLE-SIGN.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854000)

The full CG-Open15 complexity classification remains open in this investigation. The remaining connected inputs have girth six, no cyclic cut of size at most five, and no complete quadrilateral in either polarity. Lean checks the local projection, gluing and obstruction algebra, individual group collisions and the fixed Fano pad. For the cycle argument it checks local stress coefficients, propagation and walk products, the algebraic transport identity, circulation identities and the local-to-global polynomial step. The graph and geometric reductions and the randomized complexity proof are written arguments. [Initial working note and literature](NOTES.md) · [Lean for the determinant switch](CycleSign.lean) · [Lean for stress propagation and cycle motions](CycleFlex.lean)

A separate working note eliminates all heights using the affine rigidity matrix. It gives a rank criterion at fixed abscissas, a polynomial-time decision with one free abscissa, and exact controls on two pinned fibers. [Working note and replay](ABSCISSA-RANK.md)

## Replay

From the Math repository root:

```sh
python3 -B research/cg-open15/verify_open15.py | diff -u research/cg-open15/results.json -
python3 -B research/cg-open15/verify_four_cut.py | diff -u research/cg-open15/four-cut-results.json -
python3 -B research/cg-open15/verify_five_cut.py | diff -u research/cg-open15/five-cut-results.json -
python3 -B research/cg-open15/verify_six_cut.py | diff -u research/cg-open15/six-cut-results.json -
python3 -B research/cg-open15/verify_cubic_labels.py | diff -u research/cg-open15/cubic-label-results.json -
python3 -B research/cg-open15/verify_quadrilateral_ports.py | diff -u research/cg-open15/quadrilateral-ports-results.json -
python3 -B research/cg-open15/verify_cycle_sign.py | diff -u research/cg-open15/cycle-sign-results.json -
python3 -B research/cg-open15/verify_cycle_flex.py | diff -u research/cg-open15/cycle-flex-results.json -
lake build OrthogonalEmbeddability
lake env lean -DwarningAsError=true research/cg-open15/CycleClosure.lean
lake env lean -DwarningAsError=true research/cg-open15/FourCut.lean
lake env lean -DwarningAsError=true research/cg-open15/FiveCut.lean
lake env lean -DwarningAsError=true research/cg-open15/CubicLabels.lean
lake env lean -DwarningAsError=true research/cg-open15/QuadrilateralPorts.lean
lake env lean -DwarningAsError=true research/cg-open15/CycleSign.lean
lake env lean -DwarningAsError=true research/cg-open15/CycleFlex.lean
```

The Python replays use exact arithmetic. They include drawings with minimum cyclic cuts four, five and six, a rank-three degeneration and a regularization on a 46-vertex graph, positive and rejected six-contact certificates, and two labelled group collisions. The fixed seeds are recorded in the scripts. The replays ran on macOS arm64 with Python 3.15.2 and the repo's Lean 4.19 toolchain. [Initial replay](results.json) · [Four-edge replay](four-cut-results.json) · [Five-edge replay](five-cut-results.json) · [Six-contact replay](six-cut-results.json) · [Cubic labels replay](cubic-label-results.json)
