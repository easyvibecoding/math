# Incremental Multi-Keyword Search from Edit Intervals

English · [繁體中文](README.zh-TW.md)

The first study in this round starts from the observation that most revisions change only a small amount of text. For a fixed set of keywords, the search engine can reuse exact counts from the previous version and update the affected regions. Matches that overlap are counted separately.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 proof](RevisionSearch.lean)

The related [handoff replay](verified-handoff-template/README.md) follows a public Flask maintenance task through an interruption and checks whether saved test and operation receipts still apply.

Lean proves that merging edit intervals, padding them, counting batches, and falling back to a full scan produce the same result as a complete rescan. It also gives a counterexample for insufficient padding. Native tests separately check Git diff parsing and the C++ scanner.

## Why the update is exact

Let $L$ be the length of the longest keyword. Assume the two file versions have paired edit intervals and that corresponding unedited bytes are identical. First merge adjacent edit intervals separated by fewer than $2(L-1)$ unchanged bytes. Then extend each merged interval on both versions by up to $L-1$ unchanged bytes on each side. The resulting scan intervals are disjoint.

Subtract matches entirely contained in the old intervals and add matches entirely contained in the new intervals. Any match that can change or cross an insertion point has length at most $L$ and fits entirely in one of these intervals. All remaining matches lie in common text, including matches that cross an outer scan boundary. The unedited bytes correspond across the two versions, so those counts are unchanged. Empty intervals represent pure insertions or deletions. If the combined old and new scan intervals exceed the length of the new version, scan the entire new version.

The padding bound is tight for this method. Let the pattern and the old text both be the string `a` repeated $L\ge2$ times. If the last byte changes, padding on the left with only $L-2$ bytes misses the only old match. Changing the first byte gives the symmetric example for right padding.

Let $k$ be the number of ordered edit intervals, $W$ the total bytes scanned across both versions after merging, and $M_W$ the number of reported matches in those scans. Given a valid edit record and a prebuilt Aho–Corasick automaton, an update costs $O(k+W+M_W)$. Returning the full count vector takes additional time proportional to the number of keywords. Git diff conversion and byte-alignment checks are timed separately as preprocessing.

## Benchmark design

The two full-search baselines use the same native C++ library. One runs Aho–Corasick over the entire version. The other uses standard string search once per keyword. All methods return identical overlapping counts on the same batch of loaded Git blobs and reuse results for previously seen blobs. The tests cover 48 patterns for code auditing and a smaller workload consisting of the single keyword `return `.

The verifier first runs 400 differential tests for insertions, deletions, replacements, and overlapping matches, using exhaustive search as the reference. It then checks each revision of six real SQLite and CPython files. The Git history follows first parents. Preprocessing retrieves patches in one batch and verifies the bytes of every unedited span.

## Results

| Revision history | Files | Revision samples | Speedup with 48 keywords | Speedup with one keyword |
|---|---:|---:|---:|---:|
| SQLite | 3 | 196 | 35.0–42.5× | 8.2–10.4× |
| CPython | 3 | 217 | 24.1–35.7× | 5.0–6.9× |

Each number compares the median across nine passes over the full history with the fastest full-search baseline. With 48 keywords, the incremental method scans about 1.40–3.40% of the original bytes. Retrieving the Git edit records and checking the bytes adds 103–254 ms. When Git generates the diffs on demand, that cost exceeds the search savings for a single pass on all six files. The speedups apply when edit records are already available or can be reused.

[Raw SQLite results](sqlite-results.json) · [Raw CPython results](cpython-results.json)

Prior work on matching in dynamic text includes single-character replacements with fixed patterns and dynamic indexes that support splitting and concatenation. This study verifies padded counting for batches of arbitrary-length edits and measures the cost of connecting an existing scanner to revision records. [Aho and Corasick](https://doi.org/10.1145/360825.360855) · [Fixed patterns and dynamic text](https://doi.org/10.1145/1240233.1240242) · [Splitting and concatenating dynamic text](https://cs.au.dk/~gerth/papers/soda00.pdf)

## Reproduction

Run from this directory with a C++20 compiler and Python 3.12. The search code uses the Python standard library and C++20. Git commits pin the input versions, and the source files come from their public repositories.

```sh
search_build="$(mktemp -d)"
"${CXX:-c++}" -std=c++20 -O3 -fPIC -shared matcher.cpp -o "$search_build/literal.so"
python3.12 -B benchmark.py --library "$search_build/literal.so"

git init -q "$search_build/sqlite"
git -C "$search_build/sqlite" remote add origin https://github.com/sqlite/sqlite.git
git -C "$search_build/sqlite" fetch --depth=1000 origin b50e52db7f4868c376e276b06f63f30627cbdc21
python3.12 -B benchmark.py --library "$search_build/literal.so" \
  --repo "$search_build/sqlite" --ref FETCH_HEAD --paths src/vdbe.c src/select.c src/where.c

git init -q "$search_build/cpython"
git -C "$search_build/cpython" remote add origin https://github.com/python/cpython.git
git -C "$search_build/cpython" fetch --depth=6000 origin a32f37ed99a37d188897b6071020007ec91cdb29
python3.12 -B benchmark.py --library "$search_build/literal.so" \
  --repo "$search_build/cpython" --ref FETCH_HEAD \
  --paths Python/bytecodes.c Objects/unicodeobject.c Lib/test/test_typing.py
```

## Zenodo DOI

- Exact Multi-Literal Counts Across Text Revisions · [10.5281/zenodo.24682636](https://doi.org/10.5281/zenodo.24682636)
