#!/usr/bin/env python3
"""Exhaust two finite no-reread workload families with independent oracles."""

import argparse
from heapq import heappop, heappush
from itertools import combinations, product
import json
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pack(digits, radix):
    code = 0
    for digit in digits:
        require(0 <= digit < radix, "digit out of range")
        code = code * radix + digit
    return code


def unpack(code, length, radix):
    require(code >= 0, "negative packed code")
    values = []
    for _ in range(length):
        code, digit = divmod(code, radix)
        values.append(digit)
    require(code == 0, "oversized packed code")
    return tuple(reversed(values))


def windows(size):
    return [(start, stop) for start in range(size + 1) for stop in range(start, size + 1)]


def join_oracle(left, key_count, inserted, start, stop):
    right = tuple(range(key_count)) if inserted is None else (*range(key_count), inserted)
    return sum(a == b for a in left[start:stop] for b in right)


def join_decode(code, size, radix, inserted, start, stop):
    value = stop - start
    if inserted is not None:
        digits = unpack(code, size, radix)
        value += digits[start:stop].count(inserted)
    return value


def join_cases():
    cases = []
    checked = 0
    for size in range(1, 6):
        for key_count in range(1, 5):
            for editable_count in range(key_count + 1):
                radix = editable_count + int(editable_count < key_count)
                actions = (None, *range(editable_count))
                possible_windows = windows(size)
                signatures = set()
                full_windows = set()
                codes = set()
                for left in product(range(key_count), repeat=size):
                    code = pack((min(key, editable_count) for key in left), radix)
                    codes.add(code)
                    answers = []
                    for inserted in actions:
                        for start, stop in possible_windows:
                            answer = join_oracle(left, key_count, inserted, start, stop)
                            decoded = join_decode(code, size, radix, inserted, start, stop)
                            require(answer == decoded, "packed window join differs from pair enumeration")
                            answers.append(answer)
                            checked += 1
                    signatures.add(tuple(answers))
                    full_windows.add(tuple(join_oracle(left, key_count, k, 0, size) for k in actions))
                expected = radix**size
                histogram_count = comb(size + radix - 1, radix - 1)
                require(len(signatures) == len(codes) == expected, "wrong join response-class count")
                require(len(full_windows) == histogram_count, "wrong whole-window class count")
                cases.append({
                    "n": size,
                    "keys": key_count,
                    "editable_keys": editable_count,
                    "window_classes": expected,
                    "window_bits": (expected - 1).bit_length(),
                    "whole_window_classes": histogram_count,
                    "whole_window_bits": (histogram_count - 1).bit_length(),
                })
    return cases, checked


def distance_oracle(weights, bypass, closed):
    size = len(weights)
    graph = [[] for _ in range(2 * size + 1)]

    def add(u, v, length):
        graph[u].append((v, length))
        graph[v].append((u, length))

    for i, weight in enumerate(weights):
        if i != closed:
            add(i, i + 1, weight)
        if bypass is not None:
            extra = size + 1 + i
            add(i, extra, 1)
            add(extra, i + 1, bypass - 1)
    distances = {0: 0}
    queue = [(0, 0)]
    while queue:
        distance, vertex = heappop(queue)
        if distance != distances[vertex]:
            continue
        if vertex == size:
            return distance
        for neighbor, length in graph[vertex]:
            candidate = distance + length
            if neighbor not in distances or candidate < distances[neighbor]:
                distances[neighbor] = candidate
                heappush(queue, (candidate, neighbor))
    return None


def route_pack(weights, editable, weight_count):
    untouched = sum(weights[index] - 1 for index in range(len(weights)) if index not in editable)
    residue_count = (len(weights) - len(editable)) * (weight_count - 1) + 1
    digits = (weights[index] - 1 for index in editable)
    return pack(digits, weight_count) * residue_count + untouched


def route_decode(code, size, editable, weight_count, closed):
    residue_count = (size - len(editable)) * (weight_count - 1) + 1
    quotient, untouched = divmod(code, residue_count)
    editable_digits = unpack(quotient, len(editable), weight_count)
    baseline = size + untouched + sum(editable_digits)
    if closed is None:
        return baseline
    hidden_weight = 1 + editable_digits[editable.index(closed)]
    return baseline - hidden_weight + weight_count + 1


def route_cases():
    cases = []
    checked = 0
    for size in range(1, 5):
        for weight_count in range(1, 5):
            for editable_count in range(size + 1):
                expected = weight_count**editable_count * ((size - editable_count) * (weight_count - 1) + 1)
                path_expected = size * (weight_count - 1) + 1
                for editable in combinations(range(size), editable_count):
                    actions = (None, *editable)
                    triangle_signatures, path_signatures, codes = set(), set(), set()
                    for weights in product(range(1, weight_count + 1), repeat=size):
                        code = route_pack(weights, editable, weight_count)
                        codes.add(code)
                        triangle, path = [], []
                        for closed in actions:
                            with_detour = distance_oracle(weights, weight_count + 1, closed)
                            without_detour = distance_oracle(weights, None, closed)
                            require(with_detour == route_decode(code, size, editable, weight_count, closed),
                                    "packed triangle response differs from Dijkstra")
                            require(without_detour == (sum(weights) if closed is None else None),
                                    "plain-path response differs from Dijkstra")
                            triangle.append(with_detour)
                            path.append(without_detour)
                            checked += 2
                        triangle_signatures.add(tuple(triangle))
                        path_signatures.add(tuple(path))
                    require(len(triangle_signatures) == len(codes) == expected, "wrong detour class count")
                    require(len(path_signatures) == path_expected, "wrong path class count")
                cases.append({
                    "n": size,
                    "weight_values": weight_count,
                    "editable_direct_edges": editable_count,
                    "triangle_classes": expected,
                    "triangle_bits": (expected - 1).bit_length(),
                    "plain_path_classes": path_expected,
                    "plain_path_bits": (path_expected - 1).bit_length(),
                })
    return cases, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="compare with the recorded JSON")
    args = parser.parse_args()
    try:
        joins, join_checks = join_cases()
        routes, route_checks = route_cases()
        report = {
            "format": "finite-sparse-response-representations-v1",
            "pairwise_join_oracle_checks": join_checks,
            "dijkstra_oracle_checks": route_checks,
            "join_cases": joins,
            "route_cases": routes,
        }
        rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.check is None:
            print(rendered, end="")
        else:
            require(args.check.read_text(encoding="utf-8") == rendered, "result ledger mismatch")
            print(f"Verified {join_checks} join answers and {route_checks} Dijkstra answers.")
    except (OSError, ValueError) as error:
        parser.exit(1, f"check failed: {error}\n")


if __name__ == "__main__":
    main()
