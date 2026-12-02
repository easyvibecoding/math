"""Compare a periodic Green lookup and FFT with fresh sparse LU on the same edited torus."""

import argparse
import json
import math
import os
import platform
from dataclasses import dataclass
from fractions import Fraction
from statistics import median
from time import perf_counter_ns

import numpy as np
import scipy
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import splu

from selected_certificate import SelectedVoltageVerifier
from verify_exact import Torus as RationalTorus
from verify_exact import direct_solve, edited_matrix


@dataclass(frozen=True)
class Torus:
    side: int
    grounds: float = 0.25
    conductances: tuple = (1.0, 0.75)

    @property
    def order(self):
        return self.side**2

    def edges(self):
        grid = np.arange(self.order).reshape(self.side, self.side)
        start = np.tile(grid.ravel(), 2)
        end = np.concatenate((np.roll(grid, -1, axis=0).ravel(),
                              np.roll(grid, -1, axis=1).ravel()))
        weights = np.repeat(self.conductances, self.order)
        return start, end, weights


@dataclass(frozen=True)
class Request:
    edited: np.ndarray
    replacements: np.ndarray
    sources: np.ndarray
    currents: np.ndarray
    targets: np.ndarray


class PeriodicGreen:
    def __init__(self, network):
        self.network = network
        side = network.side
        freq_x = np.arange(side)
        freq_y = np.arange(side // 2 + 1)
        gx, gy = network.conductances
        lam_x = 4 * gx * np.sin(np.pi * freq_x / side) ** 2
        lam_y = 4 * gy * np.sin(np.pi * freq_y / side) ** 2
        self.inverse_modes = 1 / (network.grounds + lam_x[:, None] + lam_y)
        # Every edge incidence column annihilates the constant mode. Keep its
        # voltage contribution separate to preserve small bond differences.
        self.inverse_modes[0, 0] = 0.0
        self.kernel = np.fft.irfft2(self.inverse_modes, s=(side, side), axes=(0, 1))

    def lookup(self, rows, cols, kernel):
        side = self.network.side
        row_x, row_y = np.divmod(rows, side)
        col_x, col_y = np.divmod(cols, side)
        return kernel[(row_x[:, None] - col_x) % side, (row_y[:, None] - col_y) % side]

    def constant_voltage(self, request):
        return math.fsum(request.currents) / (self.network.order * self.network.grounds)

    def defect_currents(self, request, start, end, delta, kernel):
        if not len(delta):
            return np.empty(0)
        gram = (self.lookup(start, start, kernel) - self.lookup(start, end, kernel)
                - self.lookup(end, start, kernel) + self.lookup(end, end, kernel))
        drive = (self.lookup(start, request.sources, kernel)
                 - self.lookup(end, request.sources, kernel)) @ request.currents
        reduced = delta[:, None] * gram
        reduced.flat[::len(delta) + 1] += 1
        return np.linalg.solve(reduced, delta * drive)

    def selected(self, request, start, end, delta):
        coefficient = self.defect_currents(request, start, end, delta, self.kernel)
        base = self.lookup(request.targets, request.sources, self.kernel) @ request.currents
        response = self.lookup(request.targets, start, self.kernel) - self.lookup(
            request.targets, end, self.kernel
        )
        return self.constant_voltage(request) + base - response @ coefficient, coefficient

    def full(self, request, start, end, delta, rhs):
        coefficient = self.defect_currents(request, start, end, delta, self.kernel)
        corrected = rhs.copy()
        np.add.at(corrected, start, -coefficient)
        np.add.at(corrected, end, coefficient)
        side = self.network.side
        modes = np.fft.rfft2(corrected.reshape(side, side)) * self.inverse_modes
        field = np.fft.irfft2(modes, s=(side, side), axes=(0, 1)).ravel()
        return field + self.constant_voltage(request)


def local_requests(network, edit_count, trials, rng):
    side = network.side
    width = min(side, max(2, math.ceil((1 + math.sqrt(1 + 2 * edit_count)) / 2)))
    for _ in range(trials):
        origin_x, origin_y = rng.integers(side, size=2)
        axis = np.arange(width)
        patch = ((origin_x + axis[:, None]) % side) * side + (origin_y + axis) % side
        if width == side:
            allowed = np.arange(2 * network.order)
        else:
            allowed = np.concatenate((patch[:-1, :].ravel(),
                                      network.order + patch[:, :-1].ravel()))
        edited = np.sort(rng.choice(allowed, size=edit_count, replace=False))
        # Absolute conductances include deletions, increases and decreases.
        replacements = rng.choice([0.0, 0.25, 0.5, 1.5, 2.0], size=edit_count)
        sources = rng.choice(network.order, size=8, replace=False)
        currents = rng.integers(-8, 9, size=8).astype(float) / 8
        if not np.any(currents):
            currents[0] = 1
        targets = rng.choice(network.order, size=8, replace=False)
        yield Request(edited, replacements, sources, currents, targets), width


def assemble(network, start, end, weights):
    order = network.order
    diagonal = (network.grounds + np.bincount(start, weights, minlength=order)
                + np.bincount(end, weights, minlength=order))
    vertices = np.arange(order)
    return csc_matrix((np.concatenate((-weights, -weights, diagonal)),
                       (np.concatenate((start, end, vertices)),
                        np.concatenate((end, start, vertices)))), shape=(order, order))


def right_hand_side(network, request):
    return np.bincount(request.sources, request.currents, minlength=network.order)


def sparse_storage(matrix):
    return matrix.data.nbytes + matrix.indices.nbytes + matrix.indptr.nbytes


def absolute_inf(values):
    return float(np.max(np.abs(values)))


def run_case(network, edit_count, trials, rng, green, verifier, edges):
    start, end, weights = edges
    times = {label: [] for label in ("fft_selected", "fft_full", "sparse_assembly",
                                      "sparse_factorization", "sparse_solve", "sparse_direct")}
    max_error = {name: 0.0 for name in ("selected_absolute_inf", "full_absolute_inf",
                                         "selected_scaled_inf", "full_relative_inf",
                                         "full_residual_inf_divided_by_rhs_inf")}
    factor_storage = []
    factor_nonzeros = []
    for index, (request, width) in enumerate(local_requests(network, edit_count, trials + 1, rng)):
        rhs = right_hand_side(network, request)
        # Query descriptors and RHS construction are shared across methods.
        elapsed = {}
        methods = ("sparse_direct", "fft_selected", "fft_full")
        offset = (index - 1) % len(methods)
        for method in methods[offset:] + methods[:offset]:
            t0 = perf_counter_ns()
            if method == "sparse_direct":
                revised = weights.copy()
                revised[request.edited] = request.replacements
                matrix = assemble(network, start, end, revised)
                t1 = perf_counter_ns()
                factor = splu(matrix, permc_spec="MMD_AT_PLUS_A")
                t2 = perf_counter_ns()
                direct = factor.solve(rhs)
                t3 = perf_counter_ns()
                elapsed["sparse_assembly"] = t1 - t0
                elapsed["sparse_factorization"] = t2 - t1
                elapsed["sparse_solve"] = t3 - t2
                elapsed["sparse_direct"] = t3 - t0
            else:
                edited_start, edited_end = start[request.edited], end[request.edited]
                delta = request.replacements - weights[request.edited]
                if method == "fft_selected":
                    selected, coefficients = green.selected(request, edited_start, edited_end, delta)
                else:
                    full = green.full(request, edited_start, edited_end, delta, rhs)
                elapsed[method] = perf_counter_ns() - t0

        observed_direct = direct[request.targets]
        selected_difference = absolute_inf(selected - observed_direct)
        full_difference = absolute_inf(full - direct)
        errors = {
            "selected_absolute_inf": selected_difference,
            "full_absolute_inf": full_difference,
            "selected_scaled_inf": selected_difference / max(1.0, absolute_inf(observed_direct)),
            "full_relative_inf": full_difference / absolute_inf(direct),
            "full_residual_inf_divided_by_rhs_inf": absolute_inf(matrix @ full - rhs) / absolute_inf(rhs),
        }
        np.testing.assert_allclose(selected, observed_direct, rtol=1e-10, atol=2e-12)
        np.testing.assert_allclose(full, direct, rtol=1e-10, atol=2e-12)
        assert errors["full_residual_inf_divided_by_rhs_inf"] < 1e-10
        if index == 1:
            checks = []
            for trial in range(-1, 3):
                certificate_start = perf_counter_ns()
                bound, sources, inspected = verifier.query(
                    request.sources, request.currents, edited_start, edited_end,
                    weights[request.edited], request.replacements, coefficients, request.targets, selected,
                )
                elapsed_check = (perf_counter_ns() - certificate_start) / 1000
                if trial >= 0:
                    checks.append(elapsed_check)
            certificate_elapsed = median(checks)
            assert bound < Fraction(1, 10**10)
            certificate = {
                "selected_inf_absolute_error_upper_bound_exact": str(bound),
                "selected_inf_absolute_error_upper_bound": float(bound),
                "check_us": certificate_elapsed,
                "check_us_samples": checks,
                "check_us_mad": median(abs(x - certificate_elapsed) for x in checks),
                "corrected_source_support": sources,
                "inspected_output_and_endpoint_vertices": inspected,
            }
        if index > 0:
            for label, value in elapsed.items():
                times[label].append(value / 1000)
            for label, value in errors.items():
                max_error[label] = max(max_error[label], value)
            lower, upper = factor.L, factor.U
            factor_storage.append(sparse_storage(lower) + sparse_storage(upper))
            factor_nonzeros.append(lower.nnz + upper.nnz)

    medians = {label: median(values) for label, values in times.items()}
    return {
        "side": network.side,
        "vertices": network.order,
        "modified_edges": edit_count,
        "patch_side": width,
        "timed_requests": trials,
        "median_us": medians,
        "samples_us": times,
        "mad_us": {name: median(abs(x - medians[name]) for x in values)
                   for name, values in times.items()},
        "speedup_selected_vs_sparse_direct": medians["sparse_direct"] / medians["fft_selected"],
        "speedup_full_vs_sparse_direct": medians["sparse_direct"] / medians["fft_full"],
        "max_error": max_error,
        "fft_persistent_bytes": green.kernel.nbytes + green.inverse_modes.nbytes,
        "one_dense_defect_matrix_bytes": 8 * edit_count**2,
        "median_sparse_factor_nonzeros": median(factor_nonzeros),
        "median_sparse_factor_bytes": median(factor_storage),
        "first_timed_request_exact_residual_certificate": certificate,
    }


def weak_ground_check():
    network = Torus(4, grounds=2.0**-58)
    green = PeriodicGreen(network)
    start, end, weights = network.edges()
    request = Request(np.array([0]), np.array([0.0]), np.array([0, 1]),
                      np.array([1.0, -1.0]), np.array([0, 1, 5, 8]))
    a, b = start[request.edited], end[request.edited]
    delta = request.replacements - weights[request.edited]
    stable, _ = green.selected(request, a, b, delta)
    literal_kernel = green.kernel + 1 / (network.order * network.grounds)
    c = green.defect_currents(request, a, b, delta, literal_kernel)
    literal = (green.lookup(request.targets, request.sources, literal_kernel) @ request.currents
               - (green.lookup(request.targets, a, literal_kernel)
                  - green.lookup(request.targets, b, literal_kernel)) @ c)
    rhs = right_hand_side(network, request)
    full = green.full(request, a, b, delta, rhs)
    revised = weights.copy()
    revised[request.edited] = request.replacements
    # Apply the physical equation as edge differences to preserve the shunt.
    flows = revised * (full[start] - full[end])
    operator_full = (network.grounds * full + np.bincount(start, flows, minlength=network.order)
                     - np.bincount(end, flows, minlength=network.order))
    residual = absolute_inf(operator_full - rhs)
    exact_network = RationalTorus(network.side, network.side, *map(Fraction, network.conductances),
                                  Fraction(network.grounds))
    exact_matrix = edited_matrix(exact_network, [(int(a[0]), int(b[0]), Fraction(delta[0]))])
    exact_full = direct_solve(exact_matrix, list(map(Fraction, rhs)))
    exact_selected = [exact_full[target] for target in request.targets]
    exact_floats = np.asarray(exact_selected, dtype=float)
    np.testing.assert_allclose(stable, full[request.targets], atol=1e-12, rtol=0)
    np.testing.assert_allclose(stable, exact_floats, atol=1e-12, rtol=0)
    assert residual < 1e-12
    assert absolute_inf(literal - exact_floats) > 0.1
    return {
        "side": network.side,
        "uniform_shunt": network.grounds,
        "deleted_edge": [int(a[0]), int(b[0])],
        "sources": request.sources.tolist(),
        "currents": request.currents.tolist(),
        "targets": request.targets.tolist(),
        "exact_rational_voltages": [str(value) for value in exact_selected],
        "constant_mode_separated_voltages": stable.tolist(),
        "literal_green_table_voltages": literal.tolist(),
        "separated_absolute_error_inf": absolute_inf(stable - exact_floats),
        "literal_absolute_error_inf": absolute_inf(literal - exact_floats),
        "mean_zero_fft_equation_residual_inf": residual,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=41932)
    parser.add_argument("--trials", type=int, default=10)
    parser.add_argument("--sides", type=int, nargs="+", default=[16, 48, 96])
    parser.add_argument("--edits", type=int, nargs="+", default=[1, 8, 32, 256])
    args = parser.parse_args()
    if args.trials < 1 or min(args.sides) < 3 or min(args.edits) < 0:
        parser.error("Need trials ≥ 1, sides ≥ 3 and edits ≥ 0.")
    if max(args.edits) > 2 * min(args.sides)**2:
        parser.error("The smallest grid must have enough edges for all edit counts.")

    rng = np.random.default_rng(args.seed)
    setup, cases = [], []
    for side in args.sides:
        network = Torus(side)
        t0 = perf_counter_ns()
        edges = network.edges()
        t1 = perf_counter_ns()
        green = PeriodicGreen(network)
        t2 = perf_counter_ns()
        verifier = SelectedVoltageVerifier(green.kernel.ravel(), network.side,
                                           network.conductances, network.grounds)
        t3 = perf_counter_ns()
        setup.append({"side": side, "shared_edges_us": (t1 - t0) / 1000,
                      "fft_green_us": (t2 - t1) / 1000,
                      "verify_translated_green_columns_us": (t3 - t2) / 1000,
                      "one_column_exact_residual_inf": str(verifier.kernel_residual)})
        cases.extend(run_case(network, edit_count, args.trials, rng, green, verifier, edges)
                     for edit_count in args.edits)
    print(json.dumps({
        "environment": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "thread_settings": {key: os.environ.get(key) for key in
                                ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")},
        },
        "parameters": {
            "seed": args.seed,
            "trials_per_case_after_one_warmup": args.trials,
            "method_order": "shared warmup request, then cyclic rotations of sparse direct, selected FFT, full FFT",
            "sides": args.sides,
            "edit_counts": args.edits,
            "baseline_axis_conductances": Torus(3).conductances,
            "uniform_ground": Torus(3).grounds,
            "source_count": 8,
            "selected_output_count": 8,
            "sparse_column_ordering": "MMD_AT_PLUS_A",
        },
        "preprocessing": setup,
        "cases": cases,
        "weak_ground": weak_ground_check(),
    }, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
