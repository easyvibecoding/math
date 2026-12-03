# Independent checks and unsuccessful searches

These files concern the same minimum problem in real three-space. They are auxiliary to the manuscript proof.

* The order-24 baseline uses the published `q63.cert` from Li–Ganesh's pinned KS24 repository. Fetch that small file to the current directory before running the replay below. Its SHA-256 is checked against the upstream manifest. The original 8 selected rays meet all 18 listed bases once. Of their 28 unordered pairs, 24 would create an unlisted triangle if joined; the other four would create a square. The checker records one complete path per pair and verifies the 20-way Boolean cube partition. This is an independent semantic replay of one retained certificate, and does not claim all-order upstream checker execution. [Pinned certificate](https://github.com/BrianLi009/KS24/blob/88c9702/data/order24/hard/q63.cert) · [Recovered paths](q63-replay.json)
* At the start of this run the ten-basis search had 37/46 solver exclusions. The nine outstanding zero-based indices were 15,16,17,19,20,33,36,38,41. Before the shared-first proof, counting occupied pairs in place of individual edge selectors closed cases 15 and 16 with separate independent CNF and Lean LRAT readbacks (58,715 and 379,057 proof actions). The main proof supersedes that partial search. The cyclic shape 20 also has an independently rebuilt 35,334-clause CNF, for which Lean accepts 515 actions. The stored formula and compressed LRAT are optional checks; the five-versus-ten proof establishes that case directly. [Formula summary](audit20.json) · [Acceptance](lrat-replay.txt)
* We compared the published planar cycle obstruction D5,D6,D7,D8, of orders 15,18,21,24, with all 1,107 graphs from the earlier library. No old graph embeds edge-preservingly into any of those four, and none of the four embeds into an old graph. The 28 frozen candidate rows from the unfiltered 25-ray ten-basis screen each contained an old obstruction; none contained a D5–D8. Appending the four after the existing catalogue yielded zero incremental hits. As the old catalogue stopped at its first hit in every row, both orders do the same matching work. In six warm interleaved pairs the median difference was +0.000000666 s for all 28 graphs, smaller than the observed run-to-run variation. Checking only the four new templates across all 28 took 0.00324 s in the recorded pass. These are process-local observed matching times on this host, excluding file parsing, startup and compilation. The raw file includes first-hit vertex maps, independent injective edge checks, and the individual timings. [Raw comparisons](matches.json) · [Obstruction family](https://github.com/easyvibecoding/math/tree/64466c1e5d3bc6b9d5997f00244e57dc8492f707/research/orthogonal-cycle-obstructions) · [Upstream library](https://github.com/BrianLi009/KS24/blob/88c9702/data/obstructions/libstarstar.txt)
* For eleven bases the shared-first inequality requires $C'\ge64$. A certificate assigns every possible nonbasis edge to a frame pair in an explicitly checked cover; any such pair can take at most one edge. Comparing cover size and the spherical lower bound excludes 60 of the 945 archived eleven-basis skeletons. The other 885 remain unclassified by this test. The file lists the excluded indices; order-eleven-table coverage is an input of this computational statement and is not needed by the main theorem. [Indices](eleven.json)

From this directory, with the upstream KS24 checkout and the cited math checkout available, use:

```sh
cp "$KS24/data/order24/hard/q63.cert" .
python3 -B replay_q63.py | diff -u q63-replay.json -
c++ -O3 -std=c++20 match.cpp -o match
python3 -B bench.py "$KS24/data/obstructions/libstarstar.txt" stream-source.txt "$MATH/research/orthogonal-cycle-obstructions" > fresh-matches.json
python3 -B priority_bound.py eleven.g6 25 11 > fresh-eleven.json
python3 -B rebuild20.py /tmp/rebuilt-priority20.cnf
cmp priority20.cnf /tmp/rebuilt-priority20.cnf
zstd -d priority20.lrat.zst -o /tmp/priority20.lrat
lean -j 1 --run CheckLRAT.lean priority20.cnf /tmp/priority20.lrat
```

The matcher uses injective subgraph monomorphisms; extra edges in the host are permitted. The public arXiv version page on 3 December 2026 showed v1 (26 November). Searches for later minimum results found no paper closing order 25. [Li–Ganesh](https://arxiv.org/abs/2611.35799)
