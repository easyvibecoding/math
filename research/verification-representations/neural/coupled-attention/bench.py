"""Replay the exact examples and measure three coupled-attention experiments."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import platform
from random import Random
from statistics import median
from time import perf_counter_ns
import tracemalloc

from bounds import (Attention, EXP_BITS, EXP_ORDER, Interval, Quadratic, exp_interval,
                    exp_point, qk_logit, search, sum_intervals, verify_search)
from graphs import (Graph, in_common_log_box, instance, interval_certificate,
                    ldl_certificate, local_certificate, verify_ldl, verify_local)


DOMAIN = (Interval(Q(-1), Q(1)),) * 2
THRESHOLDS = (Q(7, 20), Q(1, 2), Q(13, 20))


def affine_circuit():
    slopes = ((2, 0), (0, 2), (2, 2), (0, 0), (1, 1))
    return Attention(tuple(Quadratic(Q(0), tuple(map(Q, slope)), ()) for slope in slopes),
                     (Q(9, 16),) * 4 + (Q(1, 4),))


def zero_sum_circuit(perturbed):
    x, y = (Q(0), Q(1), Q(0)), (Q(0), Q(0), Q(1))
    zero = (Q(0),) * 3
    query = (x, y)
    first, second = (y, x), (x, tuple(-c for c in y))
    third = tuple(tuple(-a - b - Q(perturbed, 64) * c
                        for a, b, c in zip(f, s, q))
                  for f, s, q in zip(first, second, query))
    keys = (first, second, third, (zero, zero))
    return Attention(tuple(qk_logit(query, key) for key in keys), (Q(1),) * 3 + (Q(0),))


def independent_two_values(model, domain):
    low, high = min(model.values), max(model.values)
    groups = {low: [], high: []}
    for logit, value in zip(model.logits, model.values):
        groups[value].append(exp_interval(logit.enclose(domain)))
    foreground, background = map(sum_intervals, (groups[high], groups[low]))
    return Interval(low + (high - low) * foreground.lo / (foreground.lo + background.hi),
                    low + (high - low) * foreground.hi / (foreground.hi + background.lo))


def examples():
    affine = affine_circuit()
    zero_sum = zero_sum_circuit(False)
    perturbed = zero_sum_circuit(True)
    theta = Q(3, 4)
    position = (Q(1, 16), Q(0))
    logits = tuple(logit.evaluate(position) for logit in perturbed.logits)
    assert logits == (0, Q(1, 256), Q(-65, 16384), 0)
    upper_excess = sum(r + r**2 for r in logits[:3])
    assert upper_excess == -Q(8063, 268435456)
    assert perturbed.point_residual(theta, position).hi < 0
    witness = {"verdict": "refuted", "point": [str(x) for x in position]}
    assert verify_search(perturbed, theta, DOMAIN, witness)
    assert not verify_search(perturbed, theta, DOMAIN, {**witness, "point": ["2", "0"]})
    proof = search(zero_sum, Q(1, 20), DOMAIN, "interval", 1)
    assert verify_search(zero_sum, Q(1, 20), DOMAIN, proof)
    assert not verify_search(zero_sum, Q(1, 20), DOMAIN, {**proof, "leaves": ["0"]})
    lower = Q(95, 127)
    assert lower - Q(187, 250) == Q(1, 31750)

    rows = []
    for label, model, threshold, verdict, proof in (
        ("shared_affine", affine, Q(1, 2), "proved", "sum of two squares"),
        ("zero_sum_qk", zero_sum, theta, "proved", "AM–GM"),
        ("perturbed_qk_at_3/4", perturbed, theta, "refuted", "rational point and upper bound"),
        ("perturbed_qk_at_187/250", perturbed, Q(187, 250), "proved", "Jensen and exp bound"),
    ):
        enclosed = independent_two_values(model, DOMAIN)
        assert enclosed.lo < threshold <= enclosed.hi
        rows.append({"fixture": label, "threshold": str(threshold),
                     "independent": "unknown", "independent_output": enclosed.json(),
                     "correlated": verdict, "certificate": proof})

    # The graph PSD test is sufficient on the box and exact only on the full domain.
    boundary = Graph((Q(1), Q(100)), ((0, 1, Q(101, 10)),))
    assert exp_point(Q(2)).hi < 8
    assert boundary.energy((Q(8), Q(1))) == Q(12, 5)
    assert boundary.energy((Q(10), Q(1))) == -2
    indefinite = ldl_certificate(boundary)
    assert indefinite["global_verdict"] == "indefinite" and verify_ldl(boundary, indefinite)
    assert not verify_ldl(boundary, {**indefinite, "global_verdict": "psd"})
    with localcontext() as context:
        context.prec = 60
        crosscheck = []
        for z in (Q(-8), -Q(1, 96), Q(0), Q(1, 256), Q(1, 2), Q(2), Q(8)):
            value = Q((Decimal(z.numerator) / Decimal(z.denominator)).exp())
            enclosure = exp_point(z)
            assert enclosure.lo <= value <= enclosure.hi
            crosscheck.append(str(z))
    return {"rows": rows, "point": [str(x) for x in position],
            "perturbed_qk_logits": [str(x) for x in logits],
            "upper_excess_of_foreground_mass_over_3": str(upper_excess),
            "perturbed_qk_box_lower_bound": str(lower),
            "decimal_exp_crosscheck_only": {"digits": 60, "points": crosscheck},
            "bounded_vs_global_graph": {"matrix": boundary.json(),
                                        "positive_box_polynomial_floor": "12/5",
                                        "negative_global_point": ["10", "1"],
                                        "negative_global_form": "-2"}}


def encoded(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True).encode("utf-8")


def sample_grid(operations, repeats, *, trace=True):
    names = tuple(operations)
    times = {name: [] for name in names}
    outputs = {}
    for trial in range(-1, repeats):
        if not names:
            break
        offset = trial % len(names)
        for name in names[offset:] + names[:offset]:
            exp_point.cache_clear()
            started = perf_counter_ns()
            value = operations[name]()
            elapsed = perf_counter_ns() - started
            if trial >= 0:
                times[name].append(elapsed)
            assert outputs.setdefault(name, value) == value, name

    results = {}
    for name in names:
        readings = times[name]
        middle = median(readings)
        metrics = {"sample_ns": readings, "median_ns": middle,
                   "mad_ns": median(abs(t - middle) for t in readings)}
        if trace:
            exp_point.cache_clear()
            tracemalloc.start()
            try:
                operations[name]()
                metrics["peak_bytes"] = tracemalloc.get_traced_memory()[1]
            finally:
                tracemalloc.stop()
        results[name] = outputs[name], metrics
    return results


def measured(systems, repeats, directory, prefix):
    built = sample_grid(
        {name: (lambda build=build: encoded(build())) for name, build, _ in systems}, repeats)
    certificates = {name: json.loads(pair[0]) for name, pair in built.items()}
    verification = {
        name: (lambda name=name, verify=verify: verify(json.loads(built[name][0])))
        for name, _, verify in systems
        if verify is not None and not (certificates[name].get("verdict") == "unknown"
                                       and "frontier" in certificates[name])
    }
    checked = sample_grid(verification, repeats)
    assert all(ok for ok, _ in checked.values()), prefix
    result = {}
    for name, (payload, construction) in built.items():
        if directory:
            (directory / f"{prefix}-{name}.json").write_bytes(payload + b"\n")
        result[name] = certificates[name], {
            "construct": construction, "verify": checked[name][1] if name in checked else None,
            "certificate_bytes": len(payload), "certificate_sha256": sha256(payload).hexdigest(),
        }
    return result


def graph_benchmarks(sizes, repeats, directory):
    rows = []
    for family in ("chain", "grid", "dense"):
        for n in sizes:
            for scenario in ("laplacian", "scaled", "heavier_edge"):
                graph, candidate = instance(family, n, scenario)
                energy = graph.energy(candidate)
                assert in_common_log_box(candidate)
                if scenario == "heavier_edge":
                    i, j, _ = graph.edges[len(graph.edges) // 2]
                    assert energy == -candidate[i] * candidate[j] / 16
                else:
                    assert energy == 0 and not any(graph.product(candidate))
                unweighted_balance = graph.product((Q(1),) * n)
                if scenario == "scaled":
                    assert min(unweighted_balance) < 0
                systems = (
                    ("local", lambda: local_certificate(graph, candidate),
                     lambda cert: verify_local(graph, cert)),
                    ("ldl", lambda: ldl_certificate(graph), lambda cert: verify_ldl(graph, cert)),
                    ("interval", lambda: interval_certificate(graph),
                     lambda cert: cert == interval_certificate(graph)),
                )
                row = {"family": family, "n": n, "edges": len(graph.edges), "scenario": scenario,
                       "input_bytes": len(encoded(graph.json())),
                       "input_sha256": sha256(encoded(graph.json())).hexdigest(),
                       "negative_witness_energy": str(energy) if energy < 0 else None,
                       "negative_witness": [str(x) for x in candidate] if energy < 0 else None,
                       "strictly_non_dd_rows": sum(x < 0 for x in unweighted_balance),
                       "methods": {}}
                measurements = measured(systems, repeats, directory, f"graph-{family}-{n}-{scenario}")
                for name, (cert, perf) in measurements.items():
                    if name == "ldl":
                        expected = "indefinite" if energy < 0 else "psd"
                        assert cert["global_verdict"] == expected
                        # A negative pivot is a global obstruction. The independent in-box
                        # point is what makes it a refutation on the common bounded domain.
                        perf["global_verdict"] = expected
                        perf["verdict"] = "refuted" if energy < 0 else "proved"
                        perf["factor_off_diagonal_slots"] = sum(len(entries) for _, entries in cert["steps"])
                    else:
                        expected = "unknown" if name == "interval" else ("refuted" if energy < 0 else "proved")
                        assert cert["verdict"] == expected
                        perf["verdict"] = expected
                        if name == "interval":
                            perf["output"] = cert["output"]
                    row["methods"][name] = perf
                rows.append(row)
    return rows


def seeded_attention(seed):
    rng = Random(seed)

    def affine_map():
        return tuple(tuple(Q(rng.randint(-6, 6), 8) for _ in range(3)) for _ in range(3))

    query = affine_map()
    keys = tuple(affine_map() for _ in range(5))
    values = tuple(Q(rng.randint(1, 7), 8) for _ in keys)
    logits = tuple(qk_logit(query, key) for key in keys)
    assert len(set(values)) > 1 and any(coeff != 0 for logit in logits for _, _, coeff in logit.terms)
    return Attention(logits, values), {
        "seed": seed, "query": [list(map(str, row)) for row in query],
        "keys": [[list(map(str, row)) for row in matrix] for matrix in keys],
        "values": list(map(str, values)),
    }


def qk_benchmarks(seeds, budget, repeats, directory):
    rows, weights = [], []
    for seed in seeds:
        model, parameters = seeded_attention(seed)
        weights.append(parameters)
        for threshold in THRESHOLDS:
            systems = tuple(
                (method, lambda method=method: search(model, threshold, DOMAIN, method, budget),
                 lambda certificate: verify_search(model, threshold, DOMAIN, certificate))
                for method in ("interval", "taylor")
            )
            measurements = measured(systems, repeats, directory,
                                    f"qk-{seed}-{threshold.numerator}-{threshold.denominator}")
            results = {method: {**cert, **timing} for method, (cert, timing) in measurements.items()}
            assert not {entry["verdict"] for entry in results.values()} >= {"proved", "refuted"}
            if results["interval"]["verdict"] != "unknown":
                assert results["taylor"]["verdict"] == results["interval"]["verdict"]
                assert results["taylor"]["visits"] <= results["interval"]["visits"]
            independent = [Q(x) for x in results["interval"]["root"]["residual"]]
            taylor = [Q(x) for x in results["taylor"]["root"]["residual"]]
            assert independent[0] <= taylor[0] <= taylor[1] <= independent[1]
            rows.append({"seed": seed, "threshold": str(threshold), "methods": results})
    totals = {method: dict(Counter(row["methods"][method]["verdict"] for row in rows))
              for method in ("interval", "taylor")}
    return {"budget": budget, "weights": weights, "queries": rows, "totals": totals}


def deterministic_fields(value):
    if isinstance(value, dict):
        return {key: deterministic_fields(entry) for key, entry in value.items()
                if key not in ("environment", "construct", "verify")}
    if isinstance(value, list):
        return [deterministic_fields(entry) for entry in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples-only", action="store_true")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--budget", type=int, default=127)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--check", type=Path, help="check deterministic fields against a saved receipt")
    args = parser.parse_args()
    if args.budget < 1 or args.repeats < 1:
        parser.error("--budget and --repeats must be positive")
    receipt = {"examples": examples()}
    if not args.examples_only:
        if args.certificates:
            args.certificates.mkdir(parents=True, exist_ok=True)
        receipt["environment"] = {
            "python": platform.python_version(), "system": platform.platform(),
            "graph_logit_domain": [-1, 1], "qk_input_box": [x.json() for x in DOMAIN],
            "exp_bits": EXP_BITS, "exp_taylor_order": EXP_ORDER,
            "timing_repeats": args.repeats, "timer": "perf_counter_ns",
            "method_order": "one per-method warmup, then cyclic rotations within each build or check phase",
            "memory": "separate tracemalloc peak, excluding prebuilt inputs",
        }
        receipt["graph"] = graph_benchmarks((16,) if args.quick else (16, 36, 64),
                                            args.repeats, args.certificates)
        receipt["qk"] = qk_benchmarks(range(2) if args.quick else range(12),
                                      args.budget, args.repeats, args.certificates)
    if args.check:
        recorded = json.loads(args.check.read_bytes())
        if deterministic_fields(receipt) != deterministic_fields(recorded):
            raise AssertionError("deterministic receipt differs; timing fields were ignored")
    print(json.dumps(receipt, indent=2, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
