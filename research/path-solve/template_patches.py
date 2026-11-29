"""Use a shared conductance multiplier with a few absolute edge overrides."""

import warnings

import numpy as np
from scipy.linalg import LinAlgError, LinAlgWarning, eigh, solve

from patch_scenarios import apply_difference
from path_solver import _vertex_indices


class TemplatePatch:
    """Prepare a symmetric pencil on an existing branching patch.

    A query scales one registered group of edges and may override individual
    conductances. Sources and observations use a fixed pool of patch vertices.
    """

    def __init__(self, patch, scaled_edges, instruments):
        self.patch = patch
        self.scaled_edges = np.unique(_vertex_indices(scaled_edges, len(patch.weights)))
        largest_scaled_weight = np.max(patch.weights[self.scaled_edges], initial=1.0)
        self.max_scale = np.finfo(float).max / largest_scaled_weight
        self.instruments = np.unique(_vertex_indices(instruments, len(patch.vertices)))
        self.instrument_index = np.full(len(patch.vertices), -1, dtype=np.intp)
        self.instrument_index[self.instruments] = np.arange(len(self.instruments))
        # Assemble the zero-scale reference from absolute nonnegative weights.
        floor = patch.weights.copy()
        floor[self.scaled_edges] = 0
        lower = patch._lower(floor)
        zero_scale = (lower + lower.T).toarray()
        np.fill_diagonal(zero_scale, lower.diagonal())
        ends = patch.index[patch.edit_edges]
        scale_matrix = apply_difference(
            patch.lower * 0, ends[self.scaled_edges], patch.weights[self.scaled_edges]
        )
        self.eigenvalues, basis = eigh(scale_matrix.toarray(), zero_scale, check_finite=False)
        self.instrument_modes = np.ascontiguousarray(basis[self.instruments])
        self.edge_modes = np.ascontiguousarray(basis[ends[:, 0]] - basis[ends[:, 1]])
        self.is_scaled = np.zeros(len(patch.weights), dtype=bool)
        self.is_scaled[self.scaled_edges] = True

    @property
    def table_bytes(self):
        return sum(array.nbytes for array in (self.eigenvalues, self.instrument_modes, self.edge_modes))

    def _absolute_weights(self, scale, changed, replacements):
        weights = self.patch.weights.copy()
        weights[self.scaled_edges] *= scale
        weights[changed] = replacements
        return weights

    def _refactor(self, scale, changed, replacements, sources, values, targets):
        weights = self._absolute_weights(scale, changed, replacements)
        return self.patch._solve_weights(weights, sources, values, targets), "refactor"

    def _solve(self, scale, changed, replacements, sources, values, targets):
        source_modes = self.instrument_modes[self.instrument_index[sources]]
        target_modes = self.instrument_modes[self.instrument_index[targets]]
        diagonal = 1.0 + scale * self.eigenvalues
        before = self.patch.weights[changed] * np.where(self.is_scaled[changed], scale, 1.0)
        delta = replacements - before
        # Fall back to assembling absolute weights when the eigensystem or a
        # signed subtraction may be poorly conditioned in floating point.
        if (not np.isfinite(diagonal).all() or diagonal.min() <= 1e-8 * diagonal.max()
                or np.any((replacements > 0) & (replacements < 0.25 * before))):
            return self._refactor(scale, changed, replacements, sources, values, targets)
        weighted_state = (source_modes.T @ values) / diagonal
        active = delta != 0
        if active.any():
            gain = np.sqrt(np.abs(delta[active]))
            rows = self.edge_modes[changed[active]] * gain[:, None]
            scaled = rows / diagonal
            small = rows @ scaled.T
            small.flat[::len(rows) + 1] += np.sign(delta[active])
            try:
                with warnings.catch_warnings():
                    warnings.simplefilter("error", LinAlgWarning)
                    correction = solve(small, rows @ weighted_state, assume_a="sym", check_finite=False)
                weighted_state -= scaled.T @ correction
            except (LinAlgWarning, LinAlgError):
                return self._refactor(scale, changed, replacements, sources, values, targets)
        result = target_modes @ weighted_state
        if not np.isfinite(result).all():
            return self._refactor(scale, changed, replacements, sources, values, targets)
        return result, "template"

    def solve(self, scale, changed, replacements, sources, values, targets):
        """Return selected voltages and the method used. Vertex IDs are global."""
        scale = float(scale)
        changed = _vertex_indices(changed, len(self.patch.weights))
        replacements = np.asarray(replacements, dtype=np.float64)
        values = np.asarray(values, dtype=np.float64)
        sources = self.patch.index[_vertex_indices(sources, len(self.patch.index))]
        targets = self.patch.index[_vertex_indices(targets, len(self.patch.index))]
        if not np.isfinite(scale) or not 0 <= scale <= self.max_scale:
            raise ValueError("expected a representable nonnegative multiplier")
        if (replacements.shape != changed.shape or np.unique(changed).size != changed.size
                or np.any(replacements < 0) or not np.isfinite(replacements).all()):
            raise ValueError("expected distinct patch edges and finite nonnegative replacements")
        if (np.any(sources < 0) or np.any(targets < 0) or values.shape != sources.shape
                or not np.isfinite(values).all() or np.any(self.instrument_index[sources] < 0)
                or np.any(self.instrument_index[targets] < 0)):
            raise ValueError("expected registered sources and observations with finite currents")
        return self._solve(scale, changed, replacements, sources, values, targets)
