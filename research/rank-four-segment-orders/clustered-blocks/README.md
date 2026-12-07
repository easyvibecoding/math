# Recognition for carriers with distinct block components

English · [繁體中文](README.zh-TW.md) · [Local PDF](paper.pdf) · [TeX](paper.tex)

Splitting each constrained support into its two contact blocks gives a graph of block occurrences. Its components are cycles in a split quartic carrier. If each support belongs to two different components, the paper characterizes when every component's marks can be drawn arbitrarily close to its own prescribed center.

For each component pair, recursively partition the shared supports by the connected components of the two colored intersection graphs. An induced set of two or more supports connected in both colors is exactly the obstruction to tight clustering. The constructive case gives rational non-strict segment realizations. Three or fewer shared supports per component pair suffice. With two cycles, global affine separation of the colors is equivalent to a permutation graph sandwich with prescribed and forbidden comparisons. [Golumbic, Kaplan and Shamir](https://doi.org/10.1006/jagm.1995.1047)

Recognition is polynomial-time whenever the two prescribed blocks of every support belong to distinct block components. The components may be paths or cycles of arbitrary length, with up to two contacts in each block. The only obstructions are isolated odd cycle-square components, in either color order. The four-, five- and six-support deletions can be used between arbitrarily long cycles. The four-support construction works at prescribed ports with no three collinear, including alternating and interior-point arrangements. Four collinear ports in order `ABCD` give a failure. Two block cycles projecting to `UABUCD` and `ACBD` give a separate split \(K_5\) obstruction with a repeated support.

The six-support control admits a globally separated realization and has common normalized projected radius at least \(1/6\). The first replay checks four clustered layouts, 729 independent graph comparisons and 4,964 literal point-segment pairs. The second checks 1,872 fixed four-port layouts, the 672 abstract projection sweeps for each of the three disjoint-end five-support profiles, 5,469 literal pairs and 7,440 labelled crossing orders for the repeated-support obstruction. The third checks 53 six-support projection profiles, including 384 sweeps for each of the 23 disjoint-end cases. It checks all 23 heptagon profiles, with 8,232 literal pairs for the 21 realizable profiles. The two negative profiles use the [odd cycle-square proof](../two-separator/paper.pdf).

For two edge-disjoint spanning cycles, the only obstructions at any size are odd cycle squares, up to interchanging colors. If at least one color is a spanning path, a global affine separator always exists. A cycle and a path can be reinserted at any two distinct ports. Two paths also admit reinsertion with up to three receiving marks in open windows. With four distinct ends, the shortening theorem reduces to at most twelve supports and lifts each compatible order pair while preserving all four ends. The structural bound is 45 after adding the common root, and 32 checked refutations rule out terminal sizes 14 through 45. Together with the exact small sweeps, this gives four-port reinsertion at every length for locations selected in the receiving windows.

The spanning-graph replay checks 1,757 cycle pairs, 2,226 cycle-and-path profiles, 2,996 path pairs and 32,586 literal point-segment pairs in large exact controls. The larger shortcuts reduce 27 supports to 7 and 24 to 6, with exact reconstructions at fixed ports. The three-vertex change shortens two previously terminal cases from 13 to 7 and 16 to 10, also with fixed-port reconstructions. One control holds six existing supports and their contacts fixed as twelve supports are reinserted, checking all 2,592 point-segment pairs. The unbounded control reinserts 27 supports around those six lines, checking 8,712 pairs. It also checks a mixed degree-three and degree-four restriction and rejects an odd square on nineteen supports. The C++ replay checks the 192 simple sweep sets against 16,693 profiles on seven through nine supports. On ten through twelve supports it enumerates 24,538,621 labelled profiles up to the fixed cycle order and reversal, and verifies explicit sweep witnesses for the 365 profiles left by the one-, two- and four-vertex changes. The optional generator uses Z3 4.15.4. The C++ checker needs only the saved witnesses.

Lean 4 checks all 284 local anchor states of the larger shortcuts, the five-step template, the path and slope bounds, the slope digit rule, the far-crossing inequalities, three five-support sweep profiles and the shortcut prefix condition. Lean also checks the final arithmetic of the 45-vertex bound and the archived LRAT proofs for the regenerated CNFs. The graph argument for the bound and the CNF clauses, and the geometric reinsertion, are written proofs. The replays use exact rational or integer arithmetic and were run on macOS arm64. The projective control shows that simple sweeps can miss a realizable arrangement of four fixed points.

General recognition with unconstrained placement remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

Theorem 23 covers a repeated-component family. If two edge-disjoint spanning paths have four distinct ends, attaching all four ends to one fixed line is possible for either pairing that mixes the two colors in each of its blocks. The four marks can be chosen in prescribed open windows on that line. One block cycle then visits every support twice. The two exact controls on 28 supports check 6,272 point-segment pairs per pairing. The next case is when cutting a repeated receiver leaves one additional support twice on one of the two resulting paths. General free supports of degree three or four also remain outside the theorem.

## Reproduce

~~~sh
dir=research/rank-four-segment-orders/clustered-blocks
python3 -B "$dir/replay.py" > /tmp/rank-four-clustered-blocks.json
cmp "$dir/results.json" /tmp/rank-four-clustered-blocks.json
python3 -B "$dir/six_cycle_replay.py" > /tmp/rank-four-six-cycles.json
cmp "$dir/six-cycle-results.json" /tmp/rank-four-six-cycles.json
python3 -B "$dir/seven_cycle_replay.py" > /tmp/rank-four-seven-cycles.json
cmp "$dir/seven-cycle-results.json" /tmp/rank-four-seven-cycles.json
python3 -B "$dir/closed_cycle_replay.py" > /tmp/rank-four-spanning-graphs.json
cmp "$dir/spanning-graph-results.json" /tmp/rank-four-spanning-graphs.json
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$dir/port_sweep_frontier.cpp" -o /tmp/rank-four-port-sweeps
/tmp/rank-four-port-sweeps > /tmp/rank-four-port-sweeps.txt
cmp "$dir/port-sweep-results.txt" /tmp/rank-four-port-sweeps.txt
/tmp/rank-four-port-sweeps --verify-residuals "$dir/port-residual-witnesses.txt" > /tmp/rank-four-port-residuals.txt
cmp "$dir/port-residual-results.txt" /tmp/rank-four-port-residuals.txt
/tmp/rank-four-port-sweeps --verify-crossed "$dir/port-residual-witnesses.txt" "$dir/crossed-port-witnesses.txt" > /tmp/rank-four-crossed-ports.txt
cmp "$dir/crossed-port-results.txt" /tmp/rank-four-crossed-ports.txt
python3 -B "$dir/port_kernel_replay.py" > /tmp/rank-four-port-kernel.json
cmp "$dir/port-kernel-results.json" /tmp/rank-four-port-kernel.json
lake env lean -DwarningAsError=true "$dir/ClusteredBlocks.lean"
lake env lean -DwarningAsError=true "$dir/FourPortKernel.lean"
python3 -B "$dir/terminal_certificates.py" verify > /tmp/rank-four-terminal-lrat.txt
cmp "$dir/terminal-lrat-results.txt" /tmp/rank-four-terminal-lrat.txt
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[Clustered layouts and controls](results.json) · [Fixed ports and six-cycle certificates](six-cycle-results.json) · [Six-support returns and heptagons](seven-cycle-results.json) · [Spanning cycles and paths](spanning-graph-results.json) · [Four-port shortening controls](port-kernel-results.json) · [Residual order certificates](port-residual-witnesses.txt) · [Lean 4](FourPortKernel.lean) · [Checked LRAT proofs](terminal-proofs/) · [LRAT replay log](terminal-lrat-results.txt)

[Crossed port pairing witnesses](crossed-port-witnesses.txt)
