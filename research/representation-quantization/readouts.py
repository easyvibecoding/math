"""Fit affine and Gaussian readouts with the same global slope budget."""

from dataclasses import dataclass

import numpy as np


BANDWIDTHS = (0.65, 1.3)


@dataclass(frozen=True)
class Readout:
    weights: np.ndarray
    intercept: float
    lipschitz_bound: float
    objective: float
    gap: float
    iterations: int

    def score(self, design):
        """Evaluate the learned logit on a matching design matrix."""
        return design @ self.weights + self.intercept


def choose_centers(x, count=48, seed=20261202):
    """Select frozen basis centers from continuous training features."""
    x = np.asarray(x, dtype=np.float64)
    if x.ndim != 2 or len(x) == 0 or count < 1:
        raise ValueError("center selection requires training rows and a positive count")
    indices = np.random.default_rng(seed).choice(len(x), min(count, len(x)), replace=False)
    return x[np.sort(indices)].copy()


def design_matrix(x, centers=None):
    """Return affine features followed by the optional Gaussian basis."""
    x = np.asarray(x, dtype=np.float64)
    if x.ndim != 2:
        raise ValueError("features must be a matrix")
    if centers is None:
        return x
    centers = np.asarray(centers, dtype=np.float64)
    if centers.ndim != 2 or centers.shape[1] != x.shape[1]:
        raise ValueError("center dimensions must match features")
    distances_squared = (np.sum(x * x, axis=1, keepdims=True)
                         + np.sum(centers * centers, axis=1)
                         - 2 * (x @ centers.T))
    np.maximum(distances_squared, 0, out=distances_squared)
    # The global slope of bw * exp(-||x - c||^2 / (2 bw^2)) is at most
    # exp(-1/2), so budgeting each basis coefficient at unit slope is safe.
    basis = [bw * np.exp(-distances_squared / (2 * bw**2)) for bw in BANDWIDTHS]
    return np.concatenate((x, *basis), axis=1)


def _budget(weights, input_dim):
    return float(np.linalg.norm(weights[:input_dim]) + np.sum(np.abs(weights[input_dim:])))


def _project(weights, input_dim, cap):
    """Euclidean projection onto the mixed l2/l1 budget ball."""
    if cap == 0:
        return np.zeros_like(weights)
    linear = weights[:input_dim]
    kernel = weights[input_dim:]
    norm = np.linalg.norm(linear)
    magnitudes = np.concatenate(([norm], np.abs(kernel)))
    if magnitudes.sum() <= cap:
        return weights.copy()

    # At fixed affine-vector norm, its closest orientation is the
    # original orientation. The remaining projection is onto a simplex.
    largest = np.max(magnitudes)
    distances = largest - magnitudes
    ordered = np.sort(distances)
    levels = (cap + np.cumsum(ordered)) / np.arange(1, len(ordered) + 1)
    active = np.flatnonzero(ordered < levels)
    projected_magnitudes = np.maximum(levels[active[-1]] - distances, 0)
    projected = np.empty_like(weights)
    projected[:input_dim] = (linear / norm) * projected_magnitudes[0] if norm else 0
    projected[input_dim:] = np.sign(kernel) * projected_magnitudes[1:]

    measured_budget = _budget(projected, input_dim)
    if measured_budget > cap:
        projected *= np.nextafter(cap / measured_budget, 0.0)
    return projected


def _gap(weights, gradient, input_dim, cap):
    """A Frank–Wolfe upper bound on objective suboptimality."""
    dual = max(np.linalg.norm(gradient[:input_dim]),
               np.max(np.abs(gradient[input_dim:]), initial=0.0))
    gap = float(gradient @ weights + cap * dual)
    return max(gap, 0.0)


def _solve_quadratic(hessian, target, input_dim, cap, gap_tolerance, max_iterations):
    unconstrained = np.linalg.solve(hessian, target)
    if _budget(unconstrained, input_dim) <= cap:
        return unconstrained, 0
    if cap == 0:
        return np.zeros_like(target), 0

    smallest, largest = np.linalg.eigvalsh(hessian)[[0, -1]]
    step = 1.0 / largest
    momentum = (np.sqrt(largest) - np.sqrt(smallest)) / (np.sqrt(largest) + np.sqrt(smallest))
    weights = _project(unconstrained, input_dim, cap)
    extrapolated = weights
    for iteration in range(1, max_iterations + 1):
        updated = _project(extrapolated - step * (hessian @ extrapolated - target), input_dim, cap)
        gradient = hessian @ updated - target
        if _gap(updated, gradient, input_dim, cap) <= gap_tolerance:
            return updated, iteration
        extrapolated = updated + momentum * (updated - weights)
        weights = updated
    gap = _gap(weights, hessian @ weights - target, input_dim, cap)
    raise ArithmeticError(f"readout did not converge to gap {gap_tolerance:g} in "
                          f"{max_iterations} iterations, final gap {gap:g}")


def fit(design, labels, input_dim, cap=6.0, ridge=0.001, *, gap_tolerance=1e-7,
        max_iterations=20000):
    """Minimize half mean squared error plus half ridge times weight norm squared.

    The targets are -1 and +1. The intercept is unpenalized. Both readout
    families have global Euclidean Lipschitz constant at most the budget cap.
    """
    design = np.asarray(design, dtype=np.float64)
    labels = np.asarray(labels)
    if design.ndim != 2 or design.shape[0] == 0 or not 1 <= input_dim <= design.shape[1]:
        raise ValueError("nonempty design must contain its affine feature columns")
    if labels.shape != (len(design),) or not np.isin(labels, (0, 1)).all():
        raise ValueError("each row needs one binary label")
    params = np.array((cap, ridge, gap_tolerance), dtype=np.float64)
    if not np.isfinite(params).all() or cap < 0 or ridge <= 0 or gap_tolerance <= 0 or max_iterations < 1:
        raise ValueError("invalid slope budget, regularization or solver limits")
    if not np.isfinite(design).all():
        raise ValueError("design contains a nonfinite feature")

    targets = 2 * labels.astype(np.float64) - 1
    target_mean = targets.mean()
    feature_mean = design.mean(axis=0)
    centered = design - feature_mean
    centered_targets = targets - target_mean
    count, width = design.shape
    hessian = centered.T @ centered / count
    hessian.flat[::width + 1] += ridge
    target = centered.T @ centered_targets / count

    weights, iterations = _solve_quadratic(hessian, target, input_dim, cap, gap_tolerance,
                                           max_iterations)
    bound = _budget(weights, input_dim)
    gap = _gap(weights, hessian @ weights - target, input_dim, cap)
    if not np.isfinite(bound) or bound > cap + 1e-12 or not np.isfinite(gap) or gap > gap_tolerance:
        raise ArithmeticError(f"readout validation failed, budget {bound:g}/{cap:g}, gap {gap:g}")
    intercept = float(target_mean - feature_mean @ weights)
    residual = design @ weights + intercept - targets
    objective = float((residual @ residual / count + ridge * (weights @ weights)) / 2)
    return Readout(weights, intercept, bound, objective, gap, iterations)
