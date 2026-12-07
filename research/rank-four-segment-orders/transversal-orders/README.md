# Transversal order constraints for rank-four segments

English · [繁體中文](README.zh-TW.md) · [Local draft PDF](paper.pdf) · [TeX](paper.tex)

In a marked triangle, three collinear exterior contacts cannot all point in the same cyclic direction. All six other orientation patterns occur. An incidence construction adds a second transversal to any legal old drawing, fixes every old mark and segment endpoint, and makes the two labelled triples have the same middle index. The enlarged instance has 15 points and eight segments, rank four and point degree two.

For two prescribed parallel transversals, agreement of the middle labels leaves a metric constraint on their gaps. The proof gives an exact criterion. Directly sharing a transversal between two unchanged copies forces the two outer rows to merge under the global rank and point-degree bounds. An exact rank-five example shows where the rank enters this argument.

A five-support instance has two free rows with one available mark each. Exactly one of nine pairs of middle labels is impossible. With each of those rows split into a pair and a singleton, the comparison admits three of four binary states and retains one slot in each singleton block. Direct identification of two copies saturates both distinct outer rows. Replacing the common reference by a single marked meeting of two supports restores all nine states. The order table is existential in the coordinates. The replay includes a fixed-axis boundary.

A separate six-support comparison realizes exactly 31 of 36 possible order profiles. Five choices of partitions each exclude precisely one of four pairs of middle labels. Removing one old contact at each output and freeing both rows restores the full relation in all nine deletion choices. A composition for unrestricted recognition remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

Two paired groups on shared axes admit exactly 53 of 81 simultaneous middle-label profiles. The criterion is that at most one group straddles the axis crossing on either axis. The constructive proof realizes every feasible profile. For binary profiles whose connecting marks are grouped with the old within-pair contact, all selected receiver rays can be made upward. Independent affine shears join arbitrary finite networks of these choices, including odd cycles. With four cyclically directed rays the common-direction hypothesis fails, but exact controls still realize all 24 matchings of two pieces with either local crossing choice.

## Reproduce

Run from the repository root. The replay uses the Python standard library and C++17 and was checked with Lean 4.19.0 on arm64 macOS.

~~~sh
dir=research/rank-four-segment-orders/transversal-orders
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/sweep.cpp" -o /tmp/rank-four-transversal-sweep
python3 -B "$dir/replay.py" --sweep /tmp/rank-four-transversal-sweep > /tmp/rank-four-transversal-orders.json
cmp "$dir/results.json" /tmp/rank-four-transversal-orders.json
python3 -B "$dir/paired-axes-replay.py" > /tmp/rank-four-paired-axes.json
cmp "$dir/paired-axes-results.json" /tmp/rank-four-paired-axes.json
python3 -B "$dir/receiver-rays-replay.py" > /tmp/rank-four-receiver-rays.json
cmp "$dir/receiver-rays-results.json" /tmp/rank-four-receiver-rays.json
lake env lean -DwarningAsError=true "$dir/TransversalOrders.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

The [exact line data](witnesses.json) give one rational witness per profile, in the coordinate format constructed by the replay. The [results](results.json) include six triangle orientations, a blocked first-offset control, fixed parallel layouts, and the five-support tables, the 209 identification choices, and the 81 freed-slot witnesses. The sweep checks all 720 initial line orders, visiting 10,044,724 prefixes and 2,109,648 complete sweeps after pruning by the four fixed splits. [Lean 4](TransversalOrders.lean) verifies the scalar exterior comparisons, strict interpolation for the middle point, the parallel concurrency equation, and the rank and degree arithmetic. The geometric constructions and sweep coverage are written proofs.
