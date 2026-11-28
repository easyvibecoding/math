"""Create repeatable window equijoins over the public September 2024 Divvy trace."""

import argparse
import json
from pathlib import Path
import platform
from statistics import median
from subprocess import check_output
from time import perf_counter, perf_counter_ns
from zipfile import ZipFile

import numpy as np
import pandas as pd


URL = "https://divvy-tripdata.s3.amazonaws.com/202409-divvy-tripdata.zip"
MEMBER = "202409-divvy-tripdata.csv"
SCENARIOS = ("rolling", "independent", "shared_cutoffs")


def read_events(path):
    with ZipFile(path) as archive, archive.open(MEMBER) as source:
        rides = pd.read_csv(source, usecols=["started_at", "ended_at", "start_station_id", "end_station_id"],
                            dtype="string")
    outgoing = rides[["started_at", "start_station_id"]].dropna().sort_values("started_at", kind="stable")
    incoming = rides[["ended_at", "end_station_id"]].dropna().sort_values("ended_at", kind="stable")
    a = outgoing["start_station_id"].reset_index(drop=True)
    b = incoming["end_station_id"].reset_index(drop=True)
    t0 = outgoing["started_at"].str.slice(11, 13).reset_index(drop=True)
    t1 = incoming["ended_at"].str.slice(11, 13).reset_index(drop=True)
    return len(rides), a, b, t0, t1


def encode(a, b):
    codes, labels = pd.factorize(pd.concat([a, b], ignore_index=True), sort=False)
    if np.any(codes < 0):
        raise ValueError("null keys must be dropped before the inner join")
    return codes[:len(a)].astype(np.int32), codes[len(a):].astype(np.int32), len(labels)


def make_queries(n, m, q, scenario, seed):
    rng = np.random.default_rng(seed)

    def span(size):
        if scenario == "rolling":
            width = max(1, size // 4)
            start = np.linspace(0, size - width, q, dtype=np.int32)
            return start, start + width
        if scenario == "shared_cutoffs":
            cuts = np.linspace(0, size, 13, dtype=np.int32)
            pairs = np.array([rng.choice(cuts, 2, replace=False) for _ in range(q)])
            return np.min(pairs, axis=1), np.max(pairs, axis=1)
        width = rng.integers(max(1, size // 8), size // 2 + 1, q)
        start = rng.integers(0, size - width + 1)
        return start, start + width

    a0, a1 = span(n)
    b0, b1 = span(m)
    return np.column_stack((a0, a1, b0, b1)).astype(np.int32)


def write_input(path, a, b, keys):
    with path.open("wb") as file:
        np.asarray([len(a), len(b), keys], dtype="<i4").tofile(file)
        a.astype("<i4", copy=False).tofile(file)
        b.astype("<i4", copy=False).tofile(file)


class SqlOracle:
    def __init__(self, a, b):
        import duckdb
        self.version = duckdb.__version__
        self.db = duckdb.connect(config={"threads": "1"})
        start = perf_counter()
        for name, values in (("departures", a), ("arrivals", b)):
            frame = pd.DataFrame({"pos": np.arange(len(values), dtype=np.int32), "key_id": values})
            self.db.register("input_table", frame)
            self.db.execute(f"CREATE TABLE {name} AS SELECT * FROM input_table")
            self.db.unregister("input_table")
        self.db.execute("""
            PREPARE window_join AS
            WITH a AS (SELECT key_id, count(*) n FROM departures WHERE pos >= ? AND pos < ? GROUP BY key_id),
                 b AS (SELECT key_id, count(*) n FROM arrivals WHERE pos >= ? AND pos < ? GROUP BY key_id)
            SELECT coalesce(sum(a.n::HUGEINT * b.n), 0)
            FROM a JOIN b USING (key_id)
            """)
        self.setup_ms = (perf_counter() - start) * 1e3

    def run(self, queries, answers):
        indices = np.linspace(0, len(queries) - 1, min(24, len(queries)), dtype=int)
        timings = []
        for i in indices:
            args = ",".join(str(int(v)) for v in queries[i])
            start = perf_counter_ns()
            value = self.db.execute(f"EXECUTE window_join({args})").fetchone()[0]
            timings.append((perf_counter_ns() - start) / 1e6)
            assert value == answers[i], (queries[i], value, answers[i])
        return {"queries": len(indices), "median_ms_per_query": round(median(timings), 4)}


def benchmark(args, a, b, keys, mode):
    input_file = args.work_dir / f"{mode}.bin"
    write_input(input_file, a, b, keys)
    sql = SqlOracle(a, b) if args.duckdb else None
    results = []
    for scenario in args.scenarios:
        query = make_queries(len(a), len(b), args.queries, scenario, args.seed)
        query_file = args.work_dir / f"{scenario}.bin"
        with query_file.open("wb") as file:
            np.asarray([len(query)], dtype="<i4").tofile(file)
            query.astype("<i4", copy=False).tofile(file)
        case = json.loads(check_output([str(args.binary.resolve()), str(input_file), str(query_file)]))
        answers = case.pop("answers")
        case["workload"] = scenario
        case["distinct_queries"] = len({tuple(row) for row in query})
        if sql is not None:
            case["duckdb"] = sql.run(query, answers)
        results.append(case)
    result = {"key": mode, "cases": results}
    if sql is not None:
        result["duckdb_version"] = sql.version
        result["duckdb_setup_ms"] = round(sql.setup_ms, 3)
        sql.db.close()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--queries", type=int, default=768)
    parser.add_argument("--seed", type=int, default=7361)
    parser.add_argument("--scenarios", choices=SCENARIOS, nargs="+", default=SCENARIOS)
    parser.add_argument("--duckdb", action="store_true")
    args = parser.parse_args()
    if args.queries < 1:
        parser.error("expected a nonempty query batch")
    args.work_dir.mkdir(parents=True, exist_ok=True)
    raw, a, b, t0, t1 = read_events(args.zip)
    cases = [
        benchmark(args, *encode(a, b), "station"),
        benchmark(args, *encode(a + "|" + t0, b + "|" + t1), "station_and_clock_hour"),
    ]
    print(json.dumps({"input": URL, "trip_records": raw, "non_null_departures": len(a),
                      "non_null_arrivals": len(b), "queries_per_case": args.queries, "seed": args.seed,
                      "platform": platform.platform(), "pandas": pd.__version__, "encodings": cases}, indent=2))


if __name__ == "__main__":
    main()
