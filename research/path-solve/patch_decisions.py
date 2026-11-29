"""Native dispatch and threshold screening for packed patch requests."""

import ctypes as ct

import numpy as np

INT = ct.c_int
PTR = ct.c_void_p
REAL = ct.c_double


def _address(array):
    return array.__array_interface__["data"][0]


class NativeReferenceRouter:
    """Reuse the route buffers within one solver instance."""

    def __init__(self, library, nominal, references):
        self._route = library.cs_route_patch
        self._route.argtypes = (INT, PTR, INT, PTR, PTR, PTR, INT, INT, PTR,
                                PTR, INT, PTR, PTR, PTR, PTR)
        self._route.restype = INT
        self.names = tuple(name for name in ("floor", "modal", "nominal") if name in references)
        self.nominal = np.ascontiguousarray(nominal)
        self.bank = np.stack([references[name] for name in self.names])
        distances = np.count_nonzero(self.bank != self.nominal, axis=1)
        initial_unsafe = [
            np.count_nonzero(self.nominal < row if name == "floor"
                             else (self.nominal > 0) & (row * 0.25 > self.nominal))
            for name, row in zip(self.names, self.bank)
        ]
        self.distances = np.asarray(distances, dtype=np.int32)
        self.unsafe = np.asarray(initial_unsafe, dtype=np.int32)
        self.floor_slot = self.names.index("floor") if "floor" in self.names else -1
        self.indices = np.empty(len(nominal), dtype=np.int32)
        self.delta = np.empty_like(nominal)
        self.scratch = np.empty_like(nominal)
        self.count = INT()
        self._inputs = (len(nominal), _address(self.nominal), len(self.names), _address(self.bank),
                        _address(self.distances), _address(self.unsafe), self.floor_slot)
        self._outputs = (_address(self.indices), _address(self.delta), ct.byref(self.count),
                         _address(self.scratch))

    def choose(self, indices, changed, cutoff):
        """Return a plan whose output buffers are valid until the next call."""
        indices = np.ascontiguousarray(indices, dtype=np.int64)
        changed = np.ascontiguousarray(changed, dtype=np.float64)
        if indices.ndim != 1 or indices.shape != changed.shape:
            raise ValueError("expected one replacement for each packed edge index")
        selected = self._route(*self._inputs, len(indices), _address(indices), _address(changed),
                               max(-1, min(int(cutoff), len(self.nominal))), *self._outputs)
        if selected < 0:
            return None
        count = self.count.value
        return self.names[selected], self.indices[:count], self.delta[:count]


class NativeVoltageScreen:
    """Classify packed requests with prepared instrument-space inverse bounds."""

    def __init__(self, library, floor, ceiling, centre, radius, position):
        self._screen = library.cs_screen_patch
        self._screen.argtypes = (INT, PTR, PTR, INT, PTR, PTR, INT, PTR, INT, PTR,
                                 PTR, INT, PTR, PTR, INT, PTR, REAL, REAL)
        self._screen.restype = INT
        self.arrays = tuple(np.ascontiguousarray(array, dtype=np.float64)
                            for array in (floor, ceiling, centre, radius))
        self.position = np.ascontiguousarray(position, dtype=np.int64)
        floors, ceilings, mid, radii = self.arrays
        if (floors.ndim != 1 or floors.shape != ceilings.shape or mid.ndim != 2
                or mid.shape != (len(mid), len(mid)) or mid.shape != radii.shape
                or self.position.ndim != 1):
            raise ValueError("invalid conductance box or instrument matrices")
        a, b, c, d = map(_address, self.arrays)
        self._inputs = (len(floors), a, b, len(mid), c, d, len(self.position), _address(self.position))

    def classify(self, ids, revised, sources, currents, targets, threshold, margin):
        ids = np.ascontiguousarray(ids, dtype=np.int64)
        sources = np.ascontiguousarray(sources, dtype=np.int64)
        targets = np.ascontiguousarray(targets, dtype=np.int64)
        revised = np.ascontiguousarray(revised, dtype=np.float64)
        currents = np.ascontiguousarray(currents, dtype=np.float64)
        if (ids.ndim != 1 or ids.shape != revised.shape or sources.ndim != 1
                or sources.shape != currents.shape or targets.ndim != 1):
            raise ValueError("invalid packed screening request")
        status = self._screen(*self._inputs, len(ids), _address(ids), _address(revised),
                              len(sources), _address(sources), _address(currents),
                              len(targets), _address(targets), threshold, margin)
        return ("needs_solve", "above_limit", "within_limit", "outside_box")[status]
