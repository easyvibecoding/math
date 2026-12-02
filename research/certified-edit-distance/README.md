# Certified split points for exact edit distance between revisions

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [Lean 4](CertifiedEditDistance.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736137)

When two long texts differ in only a few places, edits that are far apart can be solved separately. First, a shortest edit path has to be shown to pass through a split point. Repeated text can make a split based on an arbitrary shared substring give the wrong answer. This project certifies splits by comparing bytes directly and computes Levenshtein distance with unit costs for substitutions, insertions, and deletions.

## When a split is safe

The input includes a verified list of change intervals identifying the equal runs between revisions. Summing the edit distances of the individual change intervals bounds the whole-file distance from above by \(U\). If the edit path has consumed \(i,j\) bytes, let \(d=j-i\) and \(\Delta=|B|-|A|\). Every path of total cost at most \(U\) satisfies

\[
  |d|+|\Delta-d|\le U.
\]

The prefix of the path has to account for the length difference \(d\), and the suffix has to account for the remaining difference \(\Delta-d\).

Within an equal run, choose disjoint eight-byte blocks. Compare each block at every possible starting position within the offset bound. A block passes when **its unique matching start is the known aligned position**. This check compares bytes directly.

**Proposition.** If an equal run contains \(U+1\) disjoint blocks that pass this check, the exact distance splits into two independent subproblems at any aligned position in the run.

An edit operation disrupts at most one block. An insertion breaks a contiguous match only when it occurs inside a block. An optimal path of cost at most \(U\) therefore matches at least one block intact. Uniqueness forces it to meet the known alignment in the equal run. Moving the split along that run adds or removes a common suffix to both strings on the left and a common prefix to both strings on the right. Removing common prefixes and suffixes preserves exact Levenshtein distance, so both subproblem distances stay constant. One forced intersection therefore certifies the entire run. When several runs are certified independently, a single shortest path meets them in order, and the resulting distances can be added.

The common-prefix identity follows directly from the edit recurrence. Two matching first symbols can be matched at zero cost. The alternative steps of insertion and deletion cost one, and the triangle inequality shows that neither can cost less overall than matching the symbols first. Reversing the strings gives the common-suffix identity.

Periodic strings give a counterexample to an uncertified split. Both versions are `ab` repeated 150 times, but a change record can delete the first two bytes and insert them again at the end. Forcing the path through that alignment at offset two costs at least 4, even though the true distance is 0. The certificate finds no unique blocks in this case and passes the strings to the full distance computation.

## Implementation and baselines

Compute the distances of the individual change intervals and the upper bound first. Keep adjacent intervals in the same group wherever the split certificate fails. Common text at the ends of each group can be trimmed. The benchmark implementation uses RapidFuzz to compute distances within groups. On highly repetitive inputs, the cost of the byte comparisons can exceed the time saved. One certificate may check on the order of the interval length times the width of the offset band in possible starting positions.

Exact seed-based A* methods and sequence alignment libraries already exist. This method uses **an existing alignment between revisions** to certify splits and can reuse the original distance engine. [Exact seed alignment with A*PA](https://doi.org/10.1093/bioinformatics/btae032) · [Edlib](https://github.com/Martinsos/edlib) · [RapidFuzz C++](https://github.com/rapidfuzz/rapidfuzz-cpp)

The four baselines are full-file solves with Edlib or RapidFuzz, and a single solve with each library after trimming common text at the ends and passing the same precomputed upper bound. The proposed method's timing includes computing the bound, verifying the splits, and solving each group. The data use pinned first-parent Git histories from CPython and SQLite. For each file, take the 40 latest versions and test every nonidentical adjacent pair within the specified change limits. The limits are 16,000 bytes across change intervals and an upper bound of 2,400 on the distance. Candidate and no-candidate groups are determined by whether the run lengths and \(U\) allow a certificate, regardless of measured speeds or solver outputs.

## Measurements

All 221 revision pairs agreed with all four baselines. The table uses every eligible pair per file and reports median batch time across five runs. The baseline column uses the fastest of the four per-file median times.

| File | Revision pairs | With a safe split | Fastest baseline | Certified splits | Speedup |
|---|---:|---:|---:|---:|---:|
| CPython `configure` | 33 | 12 | 138.17 ms | 34.56 ms | 4.00× |
| CPython `Python/bytecodes.c` | 36 | 8 | 33.96 ms | 8.52 ms | 3.98× |
| CPython `Objects/unicodeobject.c` | 37 | 13 | 77.17 ms | 26.73 ms | 2.89× |
| SQLite `src/vdbe.c` | 38 | 10 | 19.61 ms | 4.48 ms | 4.37× |
| SQLite `src/select.c` | 38 | 11 | 66.83 ms | 18.22 ms | 3.67× |
| SQLite `src/where.c` | 39 | 8 | 19.52 ms | 11.79 ms | 1.66× |

Batches with candidate splits were 1.90–5.57× faster. Batches without candidates ran at 0.76–1.10× the speed of the best baseline. Producing and verifying the change intervals for every pair with Git took about 564–738 ms per file, exceeding the savings in one batch of distance computations. The observed gains therefore apply mainly when change records are already available, as in versioning tools that already have a patch. Loading the past revisions from Git is outside the timed methods. The results record patch verification time separately. A small verification suite checks 501 cases against traditional dynamic programming, with certificates found in 250 cases. [CPython measurements](cpython-results.json) · [SQLite measurements](sqlite-results.json)

## Reproduce

Lean checks the displacement bound, the intact-block count, and the split conclusion from the stated byte-uniqueness and equal-run premises. The paper proves those premises for unit-cost edit paths. The native implementation is compared separately against dynamic programming and the two distance libraries. Run `lake build CertifiedEditDistance` from the repository root. [Formal proof](CertifiedEditDistance.lean) · [LaTeX](paper.tex)

Run the commands from this directory. Both libraries are built with the same C++20 toolchain, and the data come from pinned Git revisions.

```sh
build="$(mktemp -d)"
git clone https://github.com/Martinsos/edlib.git "$build/edlib"
git -C "$build/edlib" checkout --detach 0ddc23ea06abd95ab6227442acb4c27bd7607b68
git clone https://github.com/rapidfuzz/rapidfuzz-cpp.git "$build/rapidfuzz"
git -C "$build/rapidfuzz" checkout --detach 194bcb34134a96e831e7eda2d6400e50c4390e46

"${CXX:-c++}" -std=c++20 -O3 -fPIC -shared -I"$build/rapidfuzz" -I"$build/edlib/edlib/include" \
  distance.cpp "$build/edlib/edlib/src/edlib.cpp" -o "$build/distance.so"
python3 -B benchmark.py --library "$build/distance.so"

git init -q "$build/cpython"
git -C "$build/cpython" remote add origin https://github.com/python/cpython.git
git -C "$build/cpython" fetch --depth=6000 origin a32f37ed99a37d188897b6071020007ec91cdb29
python3 -B benchmark.py --library "$build/distance.so" \
  --repo "$build/cpython" --ref FETCH_HEAD --limit 40 \
  --paths configure Python/bytecodes.c Objects/unicodeobject.c

git init -q "$build/sqlite"
git -C "$build/sqlite" remote add origin https://github.com/sqlite/sqlite.git
git -C "$build/sqlite" fetch --depth=1000 origin b50e52db7f4868c376e276b06f63f30627cbdc21
python3 -B benchmark.py --library "$build/distance.so" \
  --repo "$build/sqlite" --ref FETCH_HEAD --limit 40 --paths src/vdbe.c src/select.c src/where.c
```
