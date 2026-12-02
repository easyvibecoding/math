# Exact polyhedral reachability for width-two ReLU networks

English · [繁體中文](polyhedral-verifier.zh-TW.md)

The prototype decides whether a point in an explicit rational input polyhedron can reach a polyhedral target. It implements the first-clipping decomposition in [paper v2](https://doi.org/10.5281/zenodo.24747196) with standard-library Python 3.10 or later.

## Run the producer and checker

From the repository root, run the two examples.

```sh
topic=research/width-two-relu
proof_dir=$(mktemp -d)
for case in witness triangle; do
  python3 -B "$topic/verify_polyhedral.py" --stats "$topic/polyhedral_examples/$case.json" > "$proof_dir/$case.json"
  python3 -B "$topic/check_certificate.py" "$topic/polyhedral_examples/$case.json" "$proof_dir/$case.json"
done
cat "$proof_dir/witness.json"
python3 -B "$topic/check_polyhedral.py"
python3 -B "$topic/benchmark_polyhedral.py"
```

The first example returns the exact input `["1/3","0","0"]`. The second proves that the triangle `x ≥ 0, y ≥ 0, x + y ≤ 1` cannot reach `x + y ≥ 3/2` through a ReLU identity on that triangle. Replacing the triangle by its axis-aligned box incorrectly makes the target reachable. The checker exits nonzero for an invalid proof.

The JSON fields are `dimension`, `input`, `hidden`, and `target`. A row `[a0, ..., b]` in the input or target encodes $a\cdot v\le b$. Two opposite inequalities encode equality. Each hidden layer has one or two rows, each encoding $a\cdot v+b$ before ReLU. The first layer consumes the original input, and later layers consume the actual width of the previous layer. Target rows apply to the last hidden state, or directly to the input when there are no hidden layers. To test a separate linear readout, substitute it into the target inequalities. Use JSON integers or rational strings such as `"-7/9"`. An empty target allows every output. Input domains can be unbounded, empty, or lower-dimensional.

## How the certificates cover the input

- **SAT.** Replay the listed rational input through the original model and check every input and target inequality. The producer finds it by pulling an exact reachable point backward through the suffix and interpolating between two LP endpoint witnesses.
- **UNSAT.** Every layer contributes three closed sign cells `00`, `01`, and `10` after an all-active prefix. The last cell keeps every layer active and includes the target inequalities. Together these $3L+1$ cells cover every input. A preactivation equal to zero may belong to both cells, and its ReLU value is identical in each.
- An empty cell carries nonnegative Farkas weights with $A^\top\lambda=0$ and $b^\top\lambda<0$. A feasible cell with mask `00` includes a primal point and sends the entire cell to $(0,0)$. A single-active cell carries lower and upper LP dual bounds for the retained coordinate. The checker derives those endpoints from the supplied weights and then independently propagates their entire enclosing segment through the suffix. It retains gaps between disjoint collinear pieces and checks all target inequalities jointly on each final segment.

The checker rebuilds the complete ordered list and rejects missing or reordered branches, invalid weights, and false witnesses or bounds. It shares the parser and branch specification, and uses its own closed-mask segment propagation. It runs without the producer or a linear solver.

When explicit one-coordinate rows give both bounds for every input coordinate, the input is already bounded. Otherwise the parser's branch specification adds a universal search box with radius $m!H^m$. For a fixed activation mask, lift the affine equalities to the input and hidden-state variables. Each neuron needs at most two inequalities for the equation and one for the sign. Thus $m$ can be the number of input and target rows plus $6L$. After each row is cleared of denominators, $H$ bounds all coefficients and right-hand sides, including the implicit hidden-state coefficients. Split free variables into positive and negative parts and introduce nonnegative slacks. If the resulting system is feasible, a feasible solution with minimal positive support has independent support columns. A nonsingular minor of size at most $m$ then gives the positive coordinates by Cramer's rule, each at most $m!H^m$. The difference of two such nonnegative coordinates is in the same symmetric box. Therefore any reachable target has a witness in the search box, even for an unbounded original domain.

## Measurements and limits

The same exact rational LP backend is used for first clipping and activation-mask enumeration with feasibility pruning. Times are medians of four serial, alternating runs with warmed inputs on an eight-logical-CPU arm64 Mac using Python 3.15.2. They measure the Python API calls after input parsing and exclude process startup and JSON I/O. CPU idle was 86.18% before the run, 79.60% during the run including the benchmark, and 87.85% after. Peak Python allocation was recorded in a separate traced pass. Certificate sizes use compact JSON. [Raw samples and memory counts](polyhedral_benchmark.json)

| Case | Produce (ms) | Check (ms) | Enumerate (ms) | Peak segments | Certificate (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Coupled triangle | 0.44 | 0.24 | 0.46 | 1 | 544 |
| Axis witness | 0.40 | 0.03 | 0.53 | 2 | 75 |
| All-active witness | 5.87 | 0.07 | 0.39 | 0 | 85 |
| Fold, 4 layers | 1.53 | 1.04 | 4.73 | 2 | 1,374 |
| Fold, 6 layers | 3.03 | 2.35 | 27.84 | 2 | 2,188 |
| Fold, 8 layers | 4.92 | 4.33 | 143.95 | 2 | 3,130 |

On macOS, add `--mac-cpu-idle` to the benchmark command to sample the host's Mach CPU counters. It records idle time in the two seconds before the run, during the entire benchmark, and in the two seconds after it finishes. The saved run used the same counters around the launched benchmark process.

The fold changes activation on genuine subintervals while repeatedly collapsing its image to the same two segments. At eight layers the producer used 33 LP calls and the baseline used 1,020. Checking as well as producing was around 16 times faster than baseline enumeration. Producer peak allocation was 34,651 bytes, compared with 13,232 bytes for enumeration. The all-active witness shows the opposite time trade-off. The baseline tries that mask first, while this prototype follows first-clipping order. Zero peak segments means the suffix solver was never called. The baseline decides with exact arithmetic and has no exported UNSAT certificate.

The in-repository cross-check covers 16 directed cases and 64 seeded cases, including 40 checks against a separate vertex enumeration oracle and 11 invalid certificates. Current limits include the dense rational simplex, which can have exponential worst-case pivot count, substantial intermediate rational sizes on large inputs, and repeated suffix replays for different cells. The published v2 complexity result uses a polynomial-time LP algorithm. The software and certificate format have been tested in Python. The v2 Lean development verifies mathematical pieces of the first-clipping proof.
