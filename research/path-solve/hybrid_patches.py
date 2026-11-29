"""Select a prepared conductance reference or refactor the absolute patch."""

from dataclasses import dataclass

import numpy as np

from benchmark_scenarios import CholmodUpdates
from patch_decisions import NativeReferenceRouter
from path_solver import _vertex_indices


def family_references(scenarios):
    """Return the coordinatewise minimum and most frequent weight in each column."""
    scenarios = np.asarray(scenarios, dtype=np.float64)
    if (scenarios.ndim != 2 or not len(scenarios)
            or not np.isfinite(scenarios).all() or np.any(scenarios < 0)):
        raise ValueError("expected a nonempty table of finite nonnegative conductances")

    def mode(column):
        options, counts = np.unique(column, return_counts=True)
        return options[counts.argmax()]

    modal = np.fromiter((mode(column) for column in scenarios.T), dtype=np.float64,
                       count=scenarios.shape[1])
    return scenarios.min(axis=0), modal


@dataclass(frozen=True)
class Update:
    reference: str
    indices: np.ndarray
    delta: np.ndarray


class HybridPatch:
    """Solve independent scenarios using a patch and optional named references.

    A floor is eligible only when every proposed weight is at least that floor.
    The nominal and modal references can take signed changes. A cheap guard
    rejects large relative subtractions on positive targets.
    """

    def __init__(self, patch, library, *, floor=None, modal=None):
        self.patch = patch
        self.references = {}
        self.factors = {}
        self.nominal_distances = {}
        try:
            for name, weights in (("nominal", patch.weights), ("floor", floor), ("modal", modal)):
                if weights is None:
                    continue
                weights = np.array(weights, dtype=np.float64, copy=True)
                if (weights.shape != patch.weights.shape
                        or not np.isfinite(weights).all() or np.any(weights < 0)):
                    raise ValueError("expected one finite nonnegative reference weight per patch edge")
                weights.flags.writeable = False
                factor = CholmodUpdates(library, patch._lower(weights))
                factor.u = np.ascontiguousarray(patch._u, dtype=np.int32)
                factor.v = np.ascontiguousarray(patch._v, dtype=np.int32)
                self.references[name] = weights
                self.factors[name] = factor
                self.nominal_distances[name] = int(np.count_nonzero(weights != patch.weights))
            self._nominal_weights = self.references["nominal"]
            handle = self.factors["nominal"].lib
            self.native_router = (NativeReferenceRouter(handle, self._nominal_weights, self.references)
                                  if hasattr(handle, "cs_route_patch") else None)
        except Exception:
            self.close()
            raise

    def close(self):
        for factor in self.factors.values():
            factor.close()
        self.factors.clear()
        self.references.clear()
        self.nominal_distances.clear()
        self.native_router = None

    def absolute_weights(self, indices, replacements):
        weights = self._nominal_weights.copy()
        weights[indices] = replacements
        return weights

    def choose(self, weights, cutoff, references, *, edit_bound=None):
        """Select the eligible reference with fewest changes within the cutoff."""
        best = None
        for name in references:
            limit = cutoff if best is None else len(best.indices) - 1
            if edit_bound is not None and self.nominal_distances[name] - edit_bound > limit:
                continue
            before = self.references[name]
            indices = np.flatnonzero(weights != before)
            if len(indices) > limit:
                continue
            target = weights[indices]
            base = before[indices]
            delta = target - base
            if name == "floor":
                if np.any(delta < 0):
                    continue
            elif np.any((target > 0) & (base * 0.25 > target)):
                continue
            best = Update(name, indices, delta)
            if not len(indices):
                break
        return best

    def _apply_update(self, sources, values, targets, update):
        if update is not None:
            factor = self.factors[update.reference]
            try:
                if len(update.indices):
                    answer = factor.solve(update.indices, update.delta, sources, values, targets)
                else:
                    answer = factor.solve_prepared(sources, values, targets)
                if np.isfinite(answer).all():
                    return answer, update.reference
            except RuntimeError:
                pass
        return None

    def apply(self, weights, sources, values, targets, update):
        result = self._apply_update(sources, values, targets, update)
        if result is not None:
            return result
        return self.patch._solve_weights(weights, sources, values, targets), "refactor"

    def _solve_packed(self, changed, replacements, sources, values, targets, cutoff):
        if self.native_router:
            plan = self.native_router.choose(changed, replacements, cutoff)
            update = Update(*plan) if plan is not None else None
            result = self._apply_update(sources, values, targets, update)
            if result is not None:
                return result
            weights = self.absolute_weights(changed, replacements)
            return self.patch._solve_weights(weights, sources, values, targets), "refactor"
        weights = self.absolute_weights(changed, replacements)
        references = tuple(name for name in ("floor", "modal", "nominal") if name in self.references)
        update = self.choose(weights, cutoff, references, edit_bound=len(changed))
        return self.apply(weights, sources, values, targets, update)

    def solve(self, changed, replacements, sources, values, targets, *, cutoff):
        """Return selected voltages and the method used. Vertex IDs are global."""
        changed = _vertex_indices(changed, len(self.patch.weights))
        replacements = np.asarray(replacements, dtype=np.float64)
        if (replacements.shape != changed.shape or np.unique(changed).size != changed.size
                or not np.isfinite(replacements).all() or np.any(replacements < 0)):
            raise ValueError("expected distinct edge indices and finite nonnegative replacements")
        sources = self.patch.index[_vertex_indices(sources, len(self.patch.index))]
        targets = self.patch.index[_vertex_indices(targets, len(self.patch.index))]
        values = np.asarray(values, dtype=np.float64)
        if (np.any(sources < 0) or np.any(targets < 0)
                or values.shape != sources.shape or not np.isfinite(values).all()):
            raise ValueError("expected registered vertices and one finite current per source")
        return self._solve_packed(changed, replacements, sources, values, targets, cutoff)
