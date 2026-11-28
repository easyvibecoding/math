"""Exact overlapping literal counts across a line of Git revisions."""

import argparse
import ctypes as ct
from itertools import accumulate
import json
from pathlib import Path
import platform
import random
import re
from statistics import median
from subprocess import check_output
from time import perf_counter, perf_counter_ns
from typing import NamedTuple


PATTERNS = (
    b"malloc(", b"calloc(", b"realloc(", b"memcpy(", b"memmove(", b"memset(",
    b"memcmp(", b"strcpy(", b"strncpy(", b"strdup(", b"abort(", b"assert(",
    b"assert", b"return NULL", b"return -1", b"return ", b"goto ", b"/*", b"*/",
    b"//", b"TODO", b"FIXME", b"NULL", b"sizeof(", b"sizeof ", b"static ",
    b"inline ", b"unsigned ", b"volatile ", b"switch(", b"switch (", b"case ",
    b"continue;", b"break;", b"else ", b"else {", b"static inline ", b"#define ",
    b"#include ", b"#ifdef ", b"#ifndef ", b"#endif", b"->", b"==", b"!=",
    b"&&", b";\n}", b"\n}\n",
)
HUNK_RE = re.compile(rb"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.MULTILINE)
COMMIT_RE = re.compile(rb"^\x00([0-9a-f]{40,64})\n", re.MULTILINE)
DIFF_OPTIONS = ("--no-color", "--no-ext-diff", "--no-textconv", "--no-renames",
                "--diff-algorithm=myers", "--no-indent-heuristic", "--unified=0", "--text")


class Edit(NamedTuple):
    old_start: int
    old_end: int
    new_start: int
    new_end: int


class Version(NamedTuple):
    blob: str
    text: bytes


def windows(edits, old_size, new_size, context):
    """Merge edit bands separated by less than two halos, then pad each band."""
    if not edits:
        return []
    bands = [edits[0]]
    for edit in edits[1:]:
        last = bands[-1]
        if edit.old_start - last.old_end < 2 * context:
            bands[-1] = Edit(last.old_start, edit.old_end, last.new_start, edit.new_end)
        else:
            bands.append(edit)
    result = []
    for start, end, new_start, new_end in bands:
        left = min(context, start, new_start)
        right = min(context, old_size - end, new_size - new_end)
        result.append(Edit(start - left, end + right, new_start - left, new_end + right))
    return result


def validate_edits(before, after, edits):
    old, new = 0, 0
    for start, end, new_start, new_end in edits:
        if not (old <= start <= end <= len(before) and new <= new_start <= new_end <= len(after)):
            raise ValueError("edit coordinates are out of order or out of range")
        if before[old:start] != after[new:new_start]:
            raise ValueError("edit metadata omitted a changed interval")
        old, new = end, new_end
    if before[old:] != after[new:]:
        raise ValueError("edit metadata omitted a changed suffix")


class Matcher:
    def __init__(self, library, patterns):
        if not (1 <= len(patterns) <= 64) or any(not part for part in patterns):
            raise ValueError("expected 1 to 64 nonempty byte patterns")
        self.library = library
        self.size = len(patterns)
        self.context = max(map(len, patterns)) - 1
        self.array = ct.c_int64 * self.size
        offsets = (ct.c_size_t * (self.size + 1))(0, *accumulate(map(len, patterns)))
        self.handle = library.literal_create(b"".join(patterns), offsets, self.size)
        if not self.handle:
            raise RuntimeError("could not create the literal automaton")

    def close(self):
        self.library.literal_delete(self.handle)

    def count(self, text, method="aho"):
        counts = self.array()
        scan = self.library.literal_full if method == "aho" else self.library.literal_find_each
        scan(self.handle, text, len(text), counts)
        return counts

    def update(self, before, after, bands, counts):
        if bands:
            shape = ct.c_size_t * (4 * len(bands))
            coordinates = shape(*(coordinate for band in bands for coordinate in band))
            self.library.literal_delta(self.handle, before, after, coordinates, len(bands), counts)
        return counts


def native_library(path):
    library = ct.CDLL(str(path))
    pointer, text, size = ct.c_void_p, ct.c_char_p, ct.c_size_t
    indices, counts = ct.POINTER(size), ct.POINTER(ct.c_int64)
    library.literal_create.argtypes = [text, indices, size]
    library.literal_create.restype = pointer
    library.literal_delete.argtypes = [pointer]
    library.literal_delete.restype = None
    for scan in (library.literal_full, library.literal_find_each):
        scan.argtypes = [pointer, text, size, counts]
        scan.restype = None
    library.literal_delta.argtypes = [pointer, text, text, indices, size, counts]
    library.literal_delta.restype = None
    library.literal_line_offsets.argtypes = [text, size, indices]
    library.literal_line_offsets.restype = None
    return library


def brute(text, patterns):
    return tuple(sum(text.startswith(pattern, i) for i in range(len(text))) for pattern in patterns)


def verify(library):
    patterns = (b"a", b"aba", b"aa", b"aaa", b"b\na", b"\x00a", b"abcde", b"\n")
    matcher = Matcher(library, patterns)
    rng = random.Random(1159)
    for trial in range(400):
        alphabet = b"aaab\n\x00"
        before = bytes(rng.choices(alphabet, k=rng.randrange(125)))
        cuts = sorted(rng.choices(range(len(before) + 1), k=2 * (trial % 7)))
        edits, pieces, old, new = [], [], 0, 0
        for start, stop in zip(cuts[::2], cuts[1::2]):
            replacement = bytes(rng.choices(alphabet, k=rng.randrange(16)))
            pieces.extend((before[old:start], replacement))
            new += start - old
            edits.append(Edit(start, stop, new, new + len(replacement)))
            old, new = stop, new + len(replacement)
        pieces.append(before[old:])
        after = b"".join(pieces)
        validate_edits(before, after, edits)
        bands = windows(edits, len(before), len(after), matcher.context)
        expected = brute(after, patterns)
        actual = matcher.update(before, after, bands, matcher.count(before))
        assert tuple(actual) == expected == tuple(matcher.count(after)) == tuple(matcher.count(after, "find"))
    matcher.close()
    return 400


def git(repo, *args, input_bytes=None):
    return check_output(["git", "-C", str(repo), *args], input=input_bytes)


def read_versions(repo, commits, path):
    data = git(repo, "cat-file", "--batch", input_bytes=b"".join(f"{c}:{path}\n".encode() for c in commits))
    versions, offset = [], 0
    while len(versions) < len(commits):
        end = data.index(b"\n", offset)
        header = data[offset:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"expected a Git blob for {path!r}: {header!r}")
        size = int(header[2])
        offset = end + 1
        versions.append(Version(header[0].decode("ascii"), data[offset:offset + size]))
        offset += size + 1
    if offset != len(data):
        raise ValueError("malformed Git batch stream")
    return versions


def line_offsets(library, text):
    size = 1 + text.count(b"\n") + int(bool(text) and not text.endswith(b"\n"))
    offsets = (ct.c_size_t * size)()
    library.literal_line_offsets(text, len(text), offsets)
    return offsets


def parse_edits(diff, left, right, before, after):
    changes = []
    for match in HUNK_RE.finditer(diff):
        n0, c0, n1, c1 = [1 if value is None else int(value) for value in match.groups()]
        i, j = n0 - int(c0 > 0), n1 - int(c1 > 0)
        changes.append(Edit(left[i], left[i + c0], right[j], right[j + c1]))
    validate_edits(before, after, changes)
    return changes


def history_edits(repo, head, path, limit, commits, versions, library):
    stream = git(repo, "log", "--first-parent", "--diff-merges=first-parent", "-p", "--format=%x00%H",
                 "--reverse", f"-n{limit}", *DIFF_OPTIONS, head, "--", path)
    markers = list(COMMIT_RE.finditer(stream))
    offsets = [line_offsets(library, version.text) for version in versions]

    def decode(diffs):
        return [parse_edits(diff, a, b, old.text, new.text)
                for diff, a, b, old, new in zip(diffs, offsets, offsets[1:], versions, versions[1:])]

    if [match[1].decode("ascii") for match in markers] == commits:
        patch_ends = [match.start() for match in markers[2:]] + [len(stream)]
        diffs = [stream[match.end():end] for match, end in zip(markers[1:], patch_ends)]
        try:
            return decode(diffs), "batched_first_parent_patches"
        except (IndexError, ValueError):
            # History simplification can produce patches against a different parent.
            pass
    diffs = [git(repo, "diff", *DIFF_OPTIONS, a, b, "--", path) for a, b in zip(commits, commits[1:])]
    return decode(diffs), "pairwise_diffs"


def apply_history(versions, edits, matcher, method):
    cache, result = {}, []
    counts = matcher.array()
    for i, version in enumerate(versions):
        if version.blob in cache:
            answer = cache[version.blob]
            if method == "delta":
                counts = matcher.array(*answer)
        else:
            if method == "delta" and i:
                before = versions[i - 1].text
                bands = windows(edits[i - 1], len(before), len(version.text), matcher.context)
                if sum(w.old_end - w.old_start + w.new_end - w.new_start for w in bands) < len(version.text):
                    matcher.update(before, version.text, bands, counts)
                else:
                    counts = matcher.count(version.text)
            else:
                counts = matcher.count(version.text, "find" if method == "find" else "aho")
            answer = cache[version.blob] = tuple(counts)
        result.append(answer)
    return result


def traffic(versions, edits, context):
    seen, full_bytes, delta_bytes, rescans, raw_edits, merged_bands = set(), 0, 0, 0, 0, 0
    for i, version in enumerate(versions):
        if version.blob in seen:
            continue
        seen.add(version.blob)
        full_bytes += len(version.text)
        if not i:
            delta_bytes += len(version.text)
            continue
        bands = windows(edits[i - 1], len(versions[i - 1].text), len(version.text), context)
        raw_edits += len(edits[i - 1])
        merged_bands += len(bands)
        touched = sum(w.old_end - w.old_start + w.new_end - w.new_start for w in bands)
        delta_bytes += min(touched, len(version.text))
        rescans += touched >= len(version.text)
    return {"unique_blobs": len(seen), "full_bytes": full_bytes, "delta_bytes": delta_bytes,
            "edit_hunks": raw_edits, "merged_bands": merged_bands, "fallback_full_scans": rescans}


def benchmark(path, repo, head, library, limit, trials):
    start = perf_counter()
    commits = git(repo, "log", "--first-parent", "--format=%H", "--reverse", f"-n{limit}", head, "--", path).decode().split()
    history_ms = (perf_counter() - start) * 1e3
    if len(commits) < 2:
        raise ValueError(f"{path} has fewer than two revisions at the supplied depth")
    start = perf_counter()
    versions = read_versions(repo, commits, path)
    input_ms = (perf_counter() - start) * 1e3
    start = perf_counter()
    edits, strategy = history_edits(repo, head, path, limit, commits, versions, library)
    edit_ms = (perf_counter() - start) * 1e3

    cases = []
    for name, patterns in (("many_literals", PATTERNS), ("single_literal", (b"return ",))):
        start = perf_counter_ns()
        matcher = Matcher(library, patterns)
        build_us = (perf_counter_ns() - start) / 1e3
        expected = apply_history(versions, edits, matcher, "aho")
        times = {method: [] for method in ("aho", "find", "delta")}
        rng = random.Random(2221)
        for _ in range(trials):
            methods = list(times)
            rng.shuffle(methods)
            for method in methods:
                start = perf_counter_ns()
                actual = apply_history(versions, edits, matcher, method)
                times[method].append((perf_counter_ns() - start) / 1e6)
                assert actual == expected, (path, name, method)
        timings = {method: round(median(samples), 4) for method, samples in times.items()}
        full = min(timings["aho"], timings["find"])
        cases.append({"workload": name, "patterns": len(patterns), "maximum_length": matcher.context + 1,
                      "native_setup_us": round(build_us, 2), "median_total_ms": timings,
                      "speedup_over_fastest_full": round(full / timings["delta"], 3),
                      **traffic(versions, edits, matcher.context)})
        matcher.close()
    return {"path": path, "revisions": len(commits), "first_commit": commits[0],
            "last_commit": commits[-1], "git_history_list_ms": round(history_ms, 3),
            "git_blobs_ms": round(input_ms, 3), "git_edit_strategy": strategy,
            "git_edit_metadata_ms": round(edit_ms, 3), "cases": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--paths", nargs="+")
    parser.add_argument("--limit", type=int, default=120)
    parser.add_argument("--trials", type=int, default=9)
    args = parser.parse_args()
    library = native_library(args.library.resolve())
    checked = verify(library)
    if args.repo is None:
        print(json.dumps({"differential_tests": checked}))
        return
    if not args.paths or args.limit < 2 or args.trials < 1:
        parser.error("benchmarking needs --paths, --limit at least 2 and --trials at least 1")
    head = git(args.repo, "rev-parse", "--verify", args.ref + "^{commit}").decode().strip()
    results = [benchmark(path, args.repo, head, library, args.limit, args.trials) for path in args.paths]
    print(json.dumps({"repo": git(args.repo, "remote", "get-url", "origin").decode().strip(),
                      "history_head": head, "platform": platform.platform(),
                      "python": platform.python_version(), "trials": args.trials, "revision_limit": args.limit,
                      "differential_tests": checked, "files": results}, indent=2))


if __name__ == "__main__":
    main()
