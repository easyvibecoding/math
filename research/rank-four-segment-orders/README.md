# A Line-Order Reduction for Rank-Four Segment Representability

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [TeX](paper.tex) · [Zenodo v2](https://doi.org/10.5281/zenodo.24766918)

For hypergraphs with rank at most four and vertex degree at most two, segments forced to one line form a path, with at most two contacts at each end. Segment representability reduces to separating the two contact blocks on each line of a graph of maximum degree four.

Every subcubic residual graph has a layout. A \(K_5\) instance with the two complementary pentagons as contact blocks has no layout. Its ten-hyperedge encoding passes the local tests but would force five common supporting lines of two disjoint convex polygons. The exact check finds 147 feasible and 96 infeasible paired splits on \(K_5\). The [follow-up theorem](three-contact-cuts/pairing-caps/README.md) gives a deterministic polynomial-time decision algorithm for the general rank-four, point-degree-two problem. This earlier paper remains the equivalence reduction and its initial obstruction. [Dobler et al., Section 7](https://dmtcs.episciences.org/en/articles/15876/download#page=21)


[Final proof, code and replay](three-contact-cuts/pairing-caps/README.md) · [Rigidity and high-cut classification](laman-directions/low-private-trail/README.md) · [Contact-cut proofs](three-contact-cuts/README.md)

## Verification

From this directory run:

~~~sh
set -o pipefail
python3 -B five_lines.py | diff -u five-lines.json -
python3 -B verify_subcubic.py | diff -u subcubic.json -
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The first Python check enumerates the adjacent-crossing orders and provides exact rational line equations for every feasible order, with fifteen controls obtained by deleting a split or a contact from the pentagon example. The second check constructs layouts for all 256 subcubic prescriptions on \(K_4\), a prism and a ladder, and rejects altered labels.

From the repository root run `lake env lean -DwarningAsError=true research/rank-four-segment-orders/CommonSupports.lean` with Lean 4.19.0. The module proves the common-support bound for horizontally separated sets. The local path reduction, general-position perturbation and subcubic extension are written proofs.
