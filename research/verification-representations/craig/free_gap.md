# Craig free interpolation gap

The 324-dimensional free symbol of Craig's (179) satisfies \(0.4504<g_*<0.45272\).

The prescribed interpolation estimate gives the requested lower bound \(0.4502\). The same corner coverage reaches \(0.4504\) by bounding the difference between interpolation endpoints by eight. The upper witness uses exact arithmetic over \(\mathbb{Q}(\sqrt{3})\). Craig's proof gives qualitative positivity for this free symbol with unit gauge links. Appendix B.3 starts the comparison for admissible gauge fields. [Craig, Appendix B, equations (172)–(185)](https://arxiv.org/html/2610.09093v1#A2)

## Reproduce

From the repository root, use Python 3.9+ and a C++20 Clang or GCC compiler.

~~~sh
python3 -B research/verification-representations/craig/replay_lower.py \
  --compare-floating --repeats 4 --timing-json /tmp/craig-timing.json
python3 -B research/verification-representations/craig/upper_witness.py
~~~

The lower runner selects strict floating-point flags, generates the sine table from exact fractions, and checks all box corners with directed intervals. It compares the deterministic counts to the saved receipt and checks six positive rational interpolation margins. The midpoint control uses scalar binary64 on the same grid. The upper verifier prints the saved exact inertia receipt. [Lower counts](lower_counts.jsonl) · [Upper receipt](upper_witness.json) · [Upper arithmetic](upper_witness.md)

## Lower certificate

The four momentum axes cover \([0,\pi]\) in initial widths \(\pi/24\). The interpolation axis covers \([0,1]\) in initial widths \(1/64\). Sorting the momentum interval indices chooses one representative per axis-permutation orbit. The checker visits all 32 corners and bisects each failing box along all five axes. A unit index in the receipt means \(\pi/96\) for momentum and \(1/256\) for the interpolation parameter.

| Layer | Test value \(q\) | Representative boxes | Distinct corners | Failed boxes |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.4840 | 1,123,200 | 1,330,875 | 3,160 |
| 2 | 0.4590 | 85,928 | 133,140 | 5,787 |
| 3 | 0.4524 | 165,928 | 249,966 | 0 |

At each node the noncentral 80 blocks have strictly positive shifted denominators since their unshifted squared magnitudes are at least \(1/4\). The checker retains the center and verifies the pole-free scalar \(F\) together with the required sign condition. The inequalities imply 162 negative eigenvalues at each of the two shifts and zero nullity. Multilinear interpolation extends the result to the complete box cover. [Inertia and interpolation proof](lower-math.md)

The sine input uses \(\pi=16\arctan(1/5)-4\arctan(1/239)\) and consecutive alternating arctangent partial sums. This identity follows since \(\tan(2\arctan(1/5))=5/12\), \(\tan(4\arctan(1/5))=120/119\), and subtracting \(\arctan(1/239)\) gives the tangent of \(\pi/4\) in the first-quadrant branch. Monotonicity and alternating rational sine sums enclose each first-quadrant sine. Symmetry gives the remaining sines. The table rounds the enclosure endpoints outward to exact multiples of \(2^{-52}\). The C++ checker represents \([l,u]\) by \((-l,u)\) and rounds endpoint operations upward. It takes products of the relevant corners and uses only positive denominator intervals for division. Each strict inequality compares a lower endpoint to an upper endpoint of the threshold.

On Apple silicon with macOS 27.2.1, Apple Clang 21 and Python 3.15.2, the rational table took 0.91 s. The outward-rounded sweep had median 1.84 s and the midpoint control had median 0.84 s. Each method ran four timed sweeps after a warmup. Compilation and table generation are separate. [Timing samples and setup](timing-replay.json) Both evaluate 1,713,981 distinct corners summed across the three layers. Eliminating 80 four-spinor blocks reduces each dense 324-dimensional inertia problem to scalar signs derived from an eight-dimensional retained border and a sum of 80 resolvent contributions.

The first layer's initial failed box has lower indices \((0,0,0,84,112)\). The adaptive sweep refines it. A separate failure of the full diagonal inverse occurs at \(p=0,s=1/2\). The center diagonal block is zero there, while the complete comparison acts on it as \(-\gamma_5\).

## Upper certificate

For \(p=(\pi,3t,3t,3t)\), \(t=2\arctan(1/18)\), and \(s=31/64\), the exact negative inertias at the positive shifts \(0.45270\) and \(0.45272\) are 162 and 164. Both shifted matrices are nonsingular. Two eigenvalues counted with multiplicity lie strictly inside the interval, yielding \(g_*<0.45272\).

The value \(0.452694514\) remains a numerical candidate for the global minimum. Its exact value and location remain open.
