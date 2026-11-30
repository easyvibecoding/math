# Faster SQL Equijoin Counts with Shared Cutoffs

English · [繁體中文](README.zh-TW.md)

The third study in this round counts pairs of departures and arrivals at the same station within two time windows. When the data is fixed and a dashboard draws its windows from a finite set of cutoffs, an index can answer exact counts for any combination of those cutoffs. Query cost is then independent of the number of records in the windows.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 proof](WindowJoins.lean)

Lean derives the product of bucket frequencies, the two-dimensional prefix table, and the four-corner query from pairwise counting. It also proves the single-record insertion rule for either window. Nested loops and DuckDB independently check the C++ array implementation.

## Counting formula and complexity

Partition each side into disjoint intervals using the query cutoffs. Let $a_{ik}$ count records with key $k$ in interval $i$ on the left, and $b_{jk}$ count them in interval $j$ on the right. The equijoin count in cell $(i,j)$ is

$$
C_{ij}=\sum_k a_{ik}b_{jk}.
$$

Each pair belongs to exactly one cell. A two-dimensional prefix sum of $C$ answers the original two-window query with four table lookups and additions or subtractions. If a key occurs in $s_k$ intervals on one side and $t_k$ on the other, sparse construction visits $\sum_k s_kt_k$ interval pairs. The prefix table adds time and space proportional to the grid size. For small grids, the implementation uses contiguous dense count arrays. Binary search locates the four cutoffs before the table lookup. With precomputed cutoff indices, the lookup itself takes constant time.

Two alternatives to the prefix indexes also exploit reuse. The moving-window method updates the answer by adding or subtracting the opposite side's frequency for each key inserted or removed. The arbitrary-window method rewrites each query as four prefix queries, groups the left endpoints into blocks, and scans right endpoints in order to reuse overlapping prefix corners. Moving an endpoint updates counts by the same rule. The benchmarks compare these different ways of reusing work.

## Benchmark design

The public September 2024 Divvy dataset contains 821,276 trips. Departures and arrivals are sorted by their respective timestamps. Dropping records missing a station or time on the relevant side leaves 632,126 departures and 628,326 arrivals. The tests use real records and reproducibly generated query intervals, with either station alone or station plus the local hour of day as the join key. [Divvy system data](https://divvybikes.com/system-data)

The comparison covers moving windows, reordered prefix-corner queries, and a native block prefix index with a budget of approximately 32 MiB. The grid's two-dimensional prefix table has a 16 MiB budget. Cold timings include constructing the grid and answering the batch. Warm timings reuse the constructed grid across cutoff combinations. DuckDB independently verifies 24 samples per scenario using grouped frequencies, multiplication, and a prepared statement that reuses the query plan. [DuckDB prepared statements](https://duckdb.org/docs/current/sql/query_syntax/prepared_statements)

## Results

The shared-cutoff workload uses 13 candidate cutoffs per side and a 169-cell two-dimensional prefix table. The timings cover a complete batch. The baseline column uses the fastest of the native moving-window method, reordered prefix corners, and a prepared block prefix index.

| Queries and key | Fastest baseline | Build and query | Query with the index built |
|---|---:|---:|---:|
| 768, station | 0.969 ms | 0.549 ms | 0.0131 ms |
| 768, station and hour of day | 8.171 ms | 1.320 ms | 0.0133 ms |
| 2,048, station | 2.621 ms | 0.591 ms | 0.0339 ms |
| 2,048, station and hour of day | 5.701 ms | 1.361 ms | 0.0349 ms |

Including construction, the speedup is 1.76–6.19×. With the index built, batches are approximately 74–614× faster. Reusing the index requires retaining only the cutoffs and the 1,352-byte prefix table. Moving windows perform best for rolling time windows, while the block prefix index is fastest for arbitrary cutoffs. Both workloads exceed the grid size allowed by the 16 MiB budget.

The two experiments check 192 samples against DuckDB in total. Before benchmarking, the native implementation also checks 2,660 small queries against nested loops, including new cutoff combinations answered using an existing index.

[Main Divvy experiment](divvy-results.json) · [Shared-cutoff repeat](divvy-repeat.json)

Grouping and incremental maintenance of equijoins are well studied. This study uses shared query cutoffs to measure when construction and reuse of the grid index pay off. [F-IVM](https://doi.org/10.1007/s00778-023-00817-w)

## Reproduction

Run from this directory with a C++20 compiler and the [Python benchmark environment](../../README.md). The `--duckdb` flag also runs the independent SQL checks.

```sh
join_build="$(mktemp -d)"
"${CXX:-c++}" -std=c++20 -O3 join.cpp -o "$join_build/join"
"$join_build/join"
curl -fL https://divvy-tripdata.s3.amazonaws.com/202409-divvy-tripdata.zip \
  -o "$join_build/divvy-202409.zip"
python3.12 -B benchmark.py --binary "$join_build/join" --zip "$join_build/divvy-202409.zip" \
  --work-dir "$join_build/work" --duckdb
python3.12 -B benchmark.py --binary "$join_build/join" --zip "$join_build/divvy-202409.zip" \
  --work-dir "$join_build/work" --duckdb --scenarios shared_cutoffs --queries 2048 --seed 18891
```

## Zenodo DOI

- An Exact Cutoff Index for Windowed Equijoin Counts · [10.5281/zenodo.24682685](https://doi.org/10.5281/zenodo.24682685)
