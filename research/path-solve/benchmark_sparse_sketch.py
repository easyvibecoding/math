"""Sample port and decrement errors on resistor-only IBM PG topologies."""

import argparse
import json
from pathlib import Path
import platform

import numpy as np
import scipy
from scipy.linalg import eigh
from scipy.sparse import coo_matrix, triu
from scipy.sparse.linalg import splu

from benchmark_scenarios import resistor_topology
from path_solver import grounded_laplacian


def moments(matrix, factor, u, v):
    gram = np.empty((len(u), len(u)))
    for start in range(0, len(u), 12):
        stop = min(start + 12, len(u))
        cols = np.arange(stop - start)
        rhs = np.zeros((matrix.shape[0], len(cols)), order="F")
        rhs[u[start:stop], cols] = 1.0
        rhs[v[start:stop], cols] = -1.0
        state = factor.solve(rhs)
        gram[:, start:stop] = state[u, :] - state[v, :]
    return (gram + gram.T) / 2


def decrement(gram, coupling, support, strengths):
    roots = np.sqrt(strengths)
    system = np.eye(len(support)) + gram[np.ix_(support, support)] * np.outer(roots, roots)
    response = roots * coupling[support]
    return float(response @ np.linalg.solve(system, response))


def direct_voltage(matrix, load, port, u, v, strengths):
    rows = np.r_[u, u, v, v]
    cols = np.r_[u, v, u, v]
    updates = coo_matrix((np.r_[strengths, -strengths, -strengths, strengths], (rows, cols)),
                         shape=matrix.shape).tocsc()
    return float(splu(matrix + updates).solve(load)[port])


def summarize(values):
    return {"median": float(np.median(values)), "p95": float(np.quantile(values, 0.95)),
            "max": float(np.max(values))}


def evaluate(path, seed, queries):
    rng = np.random.default_rng(seed)
    adjacency, topology = resistor_topology(path)
    branches = triu(adjacency, k=1, format="coo")
    ground = 0.015 * float(np.median(branches.data))
    matrix = grounded_laplacian(adjacency, ground).tocsc()
    factor = splu(matrix)
    port = int(np.argmax(np.diff(adjacency.indptr)))
    load = np.zeros(matrix.shape[0])
    load[port] = 1.0
    potential = factor.solve(load)
    baseline = float(potential[port])
    scores = abs(potential[branches.row] - potential[branches.col]) * np.sqrt(branches.data)
    candidates = np.argsort(-scores, kind="stable")[:256]
    u, v, weight = branches.row[candidates], branches.col[candidates], branches.data[candidates]
    coupling = potential[u] - potential[v]
    gram = moments(matrix, factor, u, v)
    port_gram = np.outer(coupling, coupling) / baseline
    values, vectors = eigh(gram - port_gram)
    assert values.min() > -1e-9 * values.max()
    residual_columns = np.sqrt(np.maximum(values, 0))[:, None] * vectors.T

    dims = (17, 33, 65, 129)
    approximations = {}
    for d in dims:
        residual = rng.standard_normal((d-1, len(u))) @ residual_columns / np.sqrt(d-1)
        approximations[d] = residual.T @ residual + port_gram

    errors, summaries, references = {}, {}, {}
    for k in (2, 8):
        case_errors = []
        direct_diffs = []
        for q in range(queries):
            support = np.sort(rng.choice(len(u), k, replace=False))
            strengths = weight[support] * np.exp(rng.uniform(np.log(1e-3), np.log(1e6), k))
            exact = decrement(gram, coupling, support, strengths)
            voltage_exact = baseline - exact
            assert exact > 0 and voltage_exact > 0
            if q < 3:
                direct = direct_voltage(matrix, load, port, u[support], v[support], strengths)
                direct_diffs.append(abs(voltage_exact - direct) / direct)
            errors_by_dimension = {}
            for d, approx in approximations.items():
                predicted = decrement(approx, coupling, support, strengths)
                delta = predicted - exact
                errors_by_dimension[d] = [abs(delta) / voltage_exact, abs(delta) / exact]
            case_errors.append(errors_by_dimension)
        errors[k] = case_errors
        summaries[k] = {d: {"voltage": summarize([case[d][0] for case in case_errors]),
                            "decrement": summarize([case[d][1] for case in case_errors])} for d in dims}
        references[k] = max(direct_diffs)
        assert references[k] < 1e-8

    return {"netlist": path.name, "resistor_extraction": topology, "resistor_nodes": matrix.shape[0],
            "branches": len(branches.data), "ground_per_node": ground, "selected_port": port,
            "editable_branches": len(candidates), "direct_reference_checks": 6,
            "max_reference_relative_errors": references, "sketch_summaries": summaries,
            "sample_absolute_relative_errors": errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("netlist", type=Path, nargs="+")
    parser.add_argument("--seed", type=int, default=38177)
    parser.add_argument("--queries", type=int, default=256, help="queries per edit budget and netlist")
    args = parser.parse_args()
    results = {"seed": args.seed, "queries_per_budget": args.queries, "python": platform.python_version(),
               "os": platform.platform(), "machine": platform.machine(), "numpy": np.__version__,
               "scipy": scipy.__version__, "netlists": [evaluate(p, args.seed, args.queries) for p in args.netlist]}
    print(json.dumps(results, separators=(",", ":")))


if __name__ == "__main__":
    main()
