# What must a summary remember for one sparse change?

English · [繁體中文](README.zh-TW.md)

Two exact examples show that an interface which answers every unedited query
can need far more state once it also answers a single edit. A shared-cutoff
join table can be identical for all source instances, while one insertion
forces a linear number of bits. With fixed route endpoints, a chain of
detours has the same obstruction under one closure. We count the exact
response classes as the permitted edit locations vary.
[Working note](note.pdf) · [Exact ledger](results.json) · [Lean arithmetic lemmas](SparseCuts.lean)

## Model and counting rule

The base input \(x\) comes from a specified finite family. The public
parameters include the allowed update set, query set, dimensions, and any
listed topology or auxiliary relation. In one call, a decoder receives a
fixed-length \(b\)-bit representation \(E(x)\) and a public allowed
update/query pair \(t\). It must answer exactly without reading \(x\),
accessing additional input-dependent state, carrying state across calls,
or being given a token that encodes part of \(x\). Calls apply their edits
independently to the same base input. Preprocessing time, temporary
decoding workspace, and online time are separate costs.

Write \(x\sim y\) when every permitted call returns the same answer on the
two inputs. A shared encoding forces \(x\sim y\), so at least one code per
response class is necessary. If there are \(M\) classes, at least
\(\lceil\log_2 M\rceil\) stored bits are necessary. An enumeration of the
public finite family gives a matching information-theoretic upper bound
by storing a class index and using a public decoder. This proof alone
allows slow decoding. The examples give explicit stored fields instead.
The fixed width counts an arbitrarily large integer by its bit length.
[Shannon, *A Mathematical Theory of Communication*](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x)

## Cutoff equijoin with one right insertion

Fix \(n\ge1\) public left time buckets with exactly one row in each bucket.
Its hidden key is in \(\{0,\ldots,q-1\}\), with \(q\ge1\). The whole right
window is public and has one row of each key. The decoder counts exact
matching pairs between any left interval of whole buckets and that right
window. Each call allows no edit or insertion of one additional right
row with a key in a public set \(H\). The inserted row is in the right
window, and its key is the only information the edit supplies.

Every unedited cell count is one, so the whole unedited cutoff index is
the same across all \(q^n\) inputs. Under insertion of key \(k\in H\), the
count for the first \(t\) buckets is
\(t+\#\{i<t:x_i=k\}\). Taking consecutive differences and subtracting one
reveals \([x_i=k]\). Thus each position can retain its key in \(H\), or one
symbol for all keys outside \(H\). Conversely, these projected keys suffice
for every allowed call, since an interval with \(m\) rows has answer \(m\)
plus the count of the inserted key in that interval. This is an exact
description of the response equivalence.

Put \(r=|H|+\mathbf1[|H|<q]\). All \(r^n\) projected words occur, so the
minimum is \(\lceil n\log_2 r\rceil\) bits. The encoder can pack the
projected word as a radix-\(r\) integer. With only the whole left window
allowed, the fingerprint instead gives the histogram of projected keys,
including its residual bin if present. The number of classes is exactly
\(\binom{n+r-1}{r-1}\), and enumerating these weak compositions gives a
matching index. With \(q=2\) and even just one permitted insertion key, this
changes the lower bound from \(\lceil\log_2(n+1)\rceil\) for a whole window
to \(n\) for the prefixes. With storage for editable-key prefix counters,
a query uses two counters and simple arithmetic. Radix packing attains the
bit bound and may scan the projected word in the supplied decoder.
[Shared-cutoff equijoin study](../../window-joins/README.md) ·
[Kara et al., factorized incremental view maintenance](https://doi.org/10.1007/s00778-023-00817-w)

## Fixed-endpoint route with one closure

Fix a public chain \(v_0,\ldots,v_n\) with source \(v_0\) and destination
\(v_n\). Between each successive pair put a direct edge of hidden integer
weight \(w_i\in\{1,\ldots,W\}\) and a private two-edge bypass of public
total weight \(W+1\). The two bypass edges have respective weights \(1,W\).
This is a simple undirected graph. A call either leaves the graph intact
or closes one direct edge in a public set \(H\). Its answer is the exact
shortest distance, with an unreachable marker when needed.

Each chain vertex separates preceding and following triangles. A shortest
route chooses the shorter available connection in each triangle. The
baseline is \(S=\sum_iw_i\), and closing edge \(i\) yields
\(S-w_i+W+1\). Therefore the response class specifies \(S\) and all
\(w_i\) for \(i\in H\), or equivalently those weights and the sum of
weights outside \(H\). Every integer between \(n-h\) and \((n-h)W\)
is a possible outside sum, with \(h=|H|\). All choices of that sum
and the \(h\) visible weights coexist. The exact class count is
\(W^h((n-h)(W-1)+1)\). Packing the editable weight digits and the bounded
outside sum in mixed radix attains the bit bound. An index with the
baseline sum and individually addressable weights uses extra storage for
direct lookup and arithmetic instead of unpacking each digit.

Without bypasses, every allowed closure makes the route unreachable.
Only the baseline sum survives in the responses, giving
\(n(W-1)+1\) classes. When \(H\) contains every direct edge, the detoured
chain instead has \(W^n\) classes. Fixed endpoints and sparse closures
alone therefore allow both logarithmic and linear-size retained information
at fixed \(W>1\). With all edges editable and \(n\ge2\), even allowing
exactly one closure and no baseline query still suffices on the detoured
chain, since the closure distances sum to \((n-1)S+n(W+1)\).
Section 8 of the distance-sensitivity paper already recovers hidden
edge-weight bits by varying destinations and failures from one source.
The triangle calculation gives the full finite class count with both
terminals fixed and a specified set of editable edges.
[Road-routing study](../../road-routing/README.md) ·
[Demetrescu et al., distance-sensitivity oracles](https://www.cs.utexas.edu/~vlr/papers/sicomp08.pdf)

## Interface comparison

The first and third rows report bit results for the specified finite
families above. The other rows identify the public promises and the
separate resource studied in the existing work.

| Study | Edits and answers in the source study | Retained information and cost boundary |
|---|---|---|
| [Shortest routes](../../road-routing/README.md) | Temporary road closures and increases, exact distances or unreachable. The finite chain fixes endpoints and allows one named direct-edge closure. | Segment positions, weights, and landmarks support the source solver. The finite chain quantifies the information cost of editable detours. Search time still depends on the representation and graph. |
| [Minimum spanning forest](../../range-spanning-forest/README.md) | Scenario weights within intervals and permitted absences, exact weight and components, with edge IDs in verification. | Extremal scenarios classify mandatory and impossible edges. A reduced query graph can speed recomputation. Listing IDs, returning weight, and a bit lower bound are different tasks. |
| [Windowed equijoin](../../window-joins/README.md) | Exact pair counts on shared cutoffs, with a separate one-row insertion identity. The finite family uses a fixed public right window with at most one named insertion. | A prefix grid gives fast static answers. After an insertion the source's editable-key distribution matters. The finite family gives the exact number of response classes under two window interfaces. |
| [Revision keyword search](../../revision-search/README.md) | Verified batches of paired edit intervals, exact overlapping counts for fixed keywords. | The method reuses counts and scans old/new padded bytes. The source access is an input assumption. A no-reread variant must account for retained text or equivalent edit context. |
| [Certified edit distance](../../certified-edit-distance/README.md) | Verified revision intervals, exact unit-cost Levenshtein distance. | The split certificate verifies byte uniqueness and then uses distances on local groups. Both the verified intervals and accessed revision bytes enter the resource model. |
| [Sparse conductance and Laplacian response](../../path-solve/README.md) | Prescribed sparse changes to conductance at a fixed baseline, exact scalar port response or specified approximate response. | Affine realization order and partial Gram rank measure real-state dimension. A finite bit bound also needs bounds or encodings on coefficients and an equality or error contract. |
| [Feedforward neural interventions](../../neural-circuits/README.md) | Fixed affine circuit and input, allowed edge edits and observed scalar response. | Singleton/pair recovery and silent-edit results count exact scalar measurements. Turning measurements into stored bits requires a finite input/output model, and fast inference needs separate analysis. |

## Bounds and replay

The two formulas are exact for the stated workload families. They use the
same elementary information argument as classical finite-message coding
and specialize established join and replacement-distance primitives.
Independent input-dependent storage, randomized approximate decoding,
joint multi-edit queries, and unrestricted graph families have different
contracts. This pass leaves bit/time tradeoffs for larger sparse-update
interfaces outside the two families open.

Lean verifies the exact prefix-fingerprint equivalence and the
single-closure arithmetic equivalence. The written proof supplies the
physical graph reduction, class counts, and fixed-width storage conclusions.
Python independently enumerates matching pairs and runs Dijkstra on
the original graphs. Its search covers \(1\le n\le5,\ 1\le q\le4\) for
joins and \(1\le n,W\le4\) for paths. All editable-edge subsets in those
route instances are checked. The join test uses canonical editable key
sets, since key renaming preserves that family.

~~~sh
topic=research/six-track-screening-2026-12-03/sparse-representations
python3 -B "$topic/verify.py" --check "$topic/results.json"
lake env lean -DwarningAsError=true "$topic/SparseCuts.lean"
~~~
