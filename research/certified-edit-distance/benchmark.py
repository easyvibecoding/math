"""Compare exact edit distances on revision pairs with validated Git edits."""

from argparse import ArgumentParser
import ctypes as ct
import importlib.util
import json
from pathlib import Path
import platform
import random
import sys
import re
from statistics import median
from time import perf_counter_ns


def revision_reader():
    """Reuse the existing revision study's Git alignment and validation."""
    path = Path(__file__).resolve().parents[1] / "revision-search" / "benchmark.py"
    spec = importlib.util.spec_from_file_location("revision_search_benchmark", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Edit(ct.Structure):
    _fields_ = [(name, ct.c_size_t) for name in ("a0", "a1", "b0", "b1")]


class Stats(ct.Structure):
    _fields_ = [(name, ct.c_size_t) for name in ("cuts", "tested_seeds", "upper", "local_bytes")]


METHODS = ("edlib_full", "rapidfuzz_full", "certified", "edlib_with_bound", "rapidfuzz_with_bound")


class Counter:
    def __init__(self, library):
        self.lib = ct.CDLL(str(library.resolve()))
        self.run = self.lib.distance_run
        self.run.restype = ct.c_int
        self.run.argtypes = [
            ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t, ct.POINTER(Edit),
            ct.c_size_t, ct.c_int, ct.c_int, ct.POINTER(Stats),
        ]

    def count(self, before, after, edits, method, bound=-1):
        stats = Stats()
        result = self.run(before, len(before), after, len(after), edits, len(edits),
                          method, bound, ct.byref(stats))
        if result < 0:
            raise ValueError(f"{METHODS[method]} failed on an edit script")
        return result, stats


def pack(edits):
    return (Edit * len(edits))(*(Edit(*e) for e in edits))


def reference(a, b):
    row = list(range(len(b) + 1))
    for i, x in enumerate(a, start=1):
        nxt = [i]
        for j, y in enumerate(b, start=1):
            nxt.append(min(row[j] + 1, nxt[-1] + 1, row[j-1] + (x != y)))
        row = nxt
    return row[-1]


def verify(counter):
    rng = random.Random(7724)
    activated = 0
    for i in range(500):
        if i < 250:
            a = bytes(rng.choices(b"abcd\0\n", k=rng.randrange(85)))
            cuts = sorted(rng.choices(range(len(a) + 1), k=2 * (i % 5)))
            replacements = [bytes(rng.choices(b"abcd\0\n", k=rng.randrange(9)))
                            for _ in cuts[::2]]
        else:
            a = rng.randbytes(180 + (i % 91))
            cuts = [0, 1, len(a) - 1, len(a)]
            replacements = [bytes([a[0] ^ 1]), bytes([a[-1] ^ 1])]
        b, edits, last = bytearray(), [], 0
        for lo, hi, value in zip(cuts[::2], cuts[1::2], replacements):
            b.extend(a[last:lo])
            edits.append((lo, hi, len(b), len(b) + len(value)))
            b.extend(value)
            last = hi
        b.extend(a[last:])
        b, edits = bytes(b), pack(edits)
        want = reference(a, b)
        got, proof = counter.count(a, b, edits, 2)
        assert got == want
        activated += proof.cuts > 0
        for j in (0, 1, 3, 4):
            assert counter.count(a, b, edits, j, proof.upper)[0] == want
    repeated = b"ab" * 150
    shifted = pack([(0, 2, 0, 0), (len(repeated), len(repeated), len(repeated)-2, len(repeated))])
    got, proof = counter.count(repeated, repeated, shifted, 2)
    assert got == 0 and proof.cuts == 0
    assert activated >= 200
    return {"oracle_cases": 501, "nontrivially_certified_cases": activated}


def offsets(text):
    result = [0, *(m.end() for m in re.finditer(b"\n", text))]
    if result[-1] != len(text):
        result.append(len(text))
    return result


def read_pairs(reader, repo, ref, path, limit, counter):
    commits = reader.git(repo, "log", "--first-parent", f"-n{limit}", "--format=%H",
                         ref, "--", path).decode("ascii").splitlines()[::-1]
    if len(commits) < 2:
        raise ValueError(f"too little history for {path}")
    versions = reader.read_versions(repo, commits, path)
    lines = [offsets(v.text) for v in versions]
    pairs = []
    omitted = {"unchanged": 0, "above_budget": 0}
    metadata_ns = 0
    for ix in range(1, len(commits)):
        a, b = versions[ix-1].text, versions[ix].text
        if a == b:
            omitted["unchanged"] += 1
            continue
        started = perf_counter_ns()
        diff = reader.git(repo, "diff", *reader.DIFF_OPTIONS, commits[ix-1], commits[ix], "--", path)
        ranges = reader.parse_edits(diff, lines[ix-1], lines[ix], a, b)
        metadata_ns += perf_counter_ns() - started
        raw_bytes = sum(max(e.old_end-e.old_start, e.new_end-e.new_start) for e in ranges)
        if raw_bytes > 16000:
            omitted["above_budget"] += 1
            continue
        edits = pack(ranges)
        answer, stats = counter.count(a, b, edits, 2)
        if stats.upper > 2400:
            omitted["above_budget"] += 1
            continue
        eligible = any((x.old_start-y.old_end)//8 >= stats.upper+1 for y, x in zip(ranges, ranges[1:]))
        pairs.append((a, b, edits, answer, stats, eligible))
    return pairs, {
        "path": path, "revisions": len(commits), "first_revision": commits[0],
        "last_revision": commits[-1], "omitted": omitted,
        "patch_validation_ms": metadata_ns / 1e6,
    }


def measure(counter, pairs, trials, rng):
    results = [[] for _ in METHODS]
    base_order = list(range(len(METHODS)))
    rng.shuffle(base_order)
    orders = []
    for trial in range(-1, trials):
        offset = trial % len(METHODS)
        methods = base_order[offset:] + base_order[:offset]
        if trial >= 0:
            orders.append([METHODS[i] for i in methods])
        for method in methods:
            started = perf_counter_ns()
            for a, b, edits, expected, stats, _ in pairs:
                got = counter.count(a, b, edits, method, stats.upper)[0]
                if got != expected:
                    raise ValueError(f"{METHODS[method]} returned {got}, expected {expected}")
            elapsed = (perf_counter_ns() - started) / 1e6
            if trial >= 0:
                results[method].append(elapsed)
    times = {method: round(median(values), 6) for method, values in zip(METHODS, results)}
    fastest = min((value, name) for name, value in times.items() if name != "certified")
    return {
        "pairs": len(pairs),
        "pairs_with_cut": sum(stats.cuts > 0 for _, _, _, _, stats, _ in pairs),
        "certified_cuts": sum(stats.cuts for _, _, _, _, stats, _ in pairs),
        "source_bytes": sum(len(a) + len(b) for a, b, *_ in pairs),
        "local_distance_bytes": sum(stats.local_bytes for _, _, _, _, stats, _ in pairs),
        "max_upper": max(p[4].upper for p in pairs),
        "median_ms": times, "fastest_full_method": fastest[1],
        "samples_ms": dict(zip(METHODS, results)),
        "mad_ms": {method: median(abs(x - median(values)) for x in values)
                   for method, values in zip(METHODS, results)},
        "timed_method_order": orders,
        "ratio_over_fastest_full": round(fastest[0] / times["certified"], 3),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--paths", nargs="+")
    parser.add_argument("--limit", type=int, default=70)
    parser.add_argument("--trials", type=int, default=5)
    args = parser.parse_args()
    counter = Counter(args.library)
    checks = verify(counter)
    if args.repo is None:
        print(json.dumps(checks))
        return
    if not args.paths or args.limit < 2 or args.trials < 1:
        parser.error("benchmarking needs --paths, --limit at least 2, and --trials at least 1")
    reader = revision_reader()
    ref = reader.git(args.repo, "rev-parse", "--verify", args.ref + "^{commit}").decode().strip()
    rng = random.Random(22471)
    results = []
    for path in args.paths:
        pairs, report = read_pairs(reader, args.repo, ref, path, args.limit, counter)
        print(f"{path}: {len(pairs)} validated pairs", file=sys.stderr, flush=True)
        cases = {
            "all_pairs": pairs,
            "distant_edits": [p for p in pairs if p[-1]],
            "no_candidate_gap": [p for p in pairs if not p[-1]],
        }
        report["cases"] = {name: measure(counter, items, args.trials, rng) for name, items in cases.items() if items}
        results.append(report)
    print(json.dumps({
        "repo": reader.git(args.repo, "remote", "get-url", "origin").decode().strip(),
        "ref": ref, "limit": args.limit, "trials": args.trials,
        "platform": platform.platform(), "python": platform.python_version(),
        "checks": checks, "files": results,
    }, indent=2))


if __name__ == "__main__":
    main()
