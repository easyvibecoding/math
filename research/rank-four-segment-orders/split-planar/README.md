# Split-planar line orders and gluing at cut vertices

English · [繁體中文證明與重跑](README.zh-TW.md) · [Literature search](LITERATURE.zh-TW.md)

Every marked-line instance on at most eight supporting lines with a planar split graph has a rational realization. The same holds for a connected nine-line instance with a 4-regular carrier. The split graph replaces each constrained carrier vertex by two adjacent halves, with the marks of each block incident to its own half.

| Lines | Connected cores | Planar carriers | Split-planar prescriptions | Exact witnesses |
| ---: | ---: | ---: | ---: | ---: |
| 7, degrees 3 and 4 allowed | 24 | 11 | 10,053 | 10,053 |
| 8, degrees 3 and 4 allowed | 117 | 49 | 125,536 | 125,536 |
| 9, 4-regular | 16 | 1 | 512 | 512 |

Counts use one carrier per isomorphism class and all labelled splits on that carrier. The verifier reconstructs the carrier catalogue and split-planarity tests, and uses exact intersection coordinates to check every witness. The underlying marked-line problem comes from the [rank-four reduction](https://doi.org/10.5281/zenodo.24766918). The preceding [six-line theorem](https://doi.org/10.5281/zenodo.24854212) handles smaller cores.

The realizability of any two-block instance factors over the biconnected blocks of its carrier. To glue at a cut vertex, identify the shared supporting lines with the horizontal axis and set a common separator to zero, with the first block on the negative half-axis and the second on the positive half-axis. A scale along that axis separates all contact positions. A shear varying the horizontal coordinate by a multiple of the vertical one avoids all new parallels and triple intersections and preserves the two half-axes. The [full proof](README.zh-TW.md#割點接合與參數化判定) also handles empty blocks after restriction.

For $r$ the largest cycle rank of a carrier block, degree-two peeling leaves components of order at most $2r-2$. This gives a $2^{O(r\log(r+2))}\operatorname{poly}(\text{input size})$ decision algorithm using the existential theory of the reals. For split-planar carriers, every block may have cycle rank at most five, with arbitrarily many supports. The mixed-degree nine-line cases and the unrestricted rank-four complexity classification remain open in this round.

From this directory with Python 3.12 and NetworkX 3.5:

~~~sh
python3 -B verify.py 7 lines-7.json.gz
python3 -B verify.py 8 lines-8.json.gz
python3 -B verify.py 9 lines-9-regular.json.gz
~~~
