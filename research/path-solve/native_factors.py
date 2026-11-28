"""Review benchmark bindings for native CHOLMOD and sequential MUMPS."""

import ctypes as ct

import numpy as np
from scipy.sparse import tril

from path_solver import _vertex_indices


ARRAY_INT = np.ctypeslib.ndpointer(dtype=np.int32, ndim=1, flags="C_CONTIGUOUS")
ARRAY_REAL = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags="C_CONTIGUOUS")
INT, POINTER = ct.c_int, ct.c_void_p


class NativeFactors:
    def __init__(self, library):
        self.lib = ct.CDLL(str(library))
        signatures = {
            "ps_cholmod_factor": (POINTER, INT, ARRAY_INT, ARRAY_INT, ARRAY_REAL, INT),
            "ps_cholmod_solve": (INT, POINTER, INT, ARRAY_INT, ARRAY_REAL, INT, ARRAY_INT, ARRAY_REAL),
            "ps_cholmod_free": (None, POINTER),
            "ps_mumps_factor": (POINTER, INT, INT, ARRAY_INT, ARRAY_INT, ARRAY_REAL, ct.POINTER(INT)),
            "ps_mumps_solve": (INT, POINTER, INT, ARRAY_INT, ARRAY_REAL, INT, ARRAY_INT, ARRAY_REAL),
            "ps_mumps_inverse": (INT, POINTER, INT, ARRAY_INT, ARRAY_INT, ARRAY_REAL),
            "ps_mumps_free": (None, POINTER),
            "ps_cholmod_version": (None, ARRAY_INT),
            "ps_mumps_version": (ct.c_char_p,),
        }
        for name, (result, *args) in signatures.items():
            function = getattr(self.lib, name)
            function.restype, function.argtypes = result, args

    def versions(self):
        version = np.empty(3, np.int32)
        self.lib.ps_cholmod_version(version)
        return {
            "cholmod": ".".join(str(part) for part in version),
            "mumps": self.lib.ps_mumps_version().decode("ascii"),
        }

    def cholmod(self, matrix, *, selected):
        return CholmodFactor(self.lib, matrix, selected)

    def mumps(self, matrix):
        return MumpsFactor(self.lib, matrix)


def lower_triangle(matrix):
    if max(matrix.shape[0], matrix.nnz) >= np.iinfo(np.int32).max:
        raise ValueError("native benchmark factors require 32-bit sparse indices")
    lower = tril(matrix, format="csc")
    lower.sort_indices()
    return lower


class Factor:
    def query_arrays(self, sources, values, targets):
        sources = _vertex_indices(sources, self.size).astype(np.int32, copy=False)
        targets = _vertex_indices(targets, self.size).astype(np.int32, copy=False)
        values = np.ascontiguousarray(values, dtype=np.float64)
        if values.shape != sources.shape or not np.isfinite(values).all():
            raise ValueError("expected one finite injection per source")
        return sources, values, targets

    def close(self):
        if getattr(self, "state", None) is not None:
            self.release(self.state)
            self.state = None

    def __del__(self):
        self.close()


class CholmodFactor(Factor):
    def __init__(self, library, matrix, selected):
        self.size = matrix.shape[0]
        self.release = library.ps_cholmod_free
        self.solve = library.ps_cholmod_solve
        lower = lower_triangle(matrix)
        self.state = library.ps_cholmod_factor(
            self.size, lower.indptr.astype(np.int32, copy=False), lower.indices.astype(np.int32, copy=False),
            np.asarray(lower.data, dtype=np.float64), int(selected),
        )
        if not self.state:
            raise RuntimeError("CHOLMOD factorization failed")

    def solve_selected(self, sources, values, targets):
        sources, values, targets = self.query_arrays(sources, values, targets)
        if not len(sources) or not len(targets):
            return np.zeros(len(targets))
        answer = np.empty(len(targets))
        if not self.solve(self.state, len(sources), sources, values, len(targets), targets, answer):
            raise RuntimeError("CHOLMOD solve failed")
        return answer


class MumpsFactor(Factor):
    def __init__(self, library, matrix):
        self.size = matrix.shape[0]
        self.release = library.ps_mumps_free
        self.solve = library.ps_mumps_solve
        self.inverse = library.ps_mumps_inverse
        lower = lower_triangle(matrix)
        rows = lower.indices.astype(np.int32, copy=False) + 1
        columns = np.repeat(np.arange(1, self.size + 1, dtype=np.int32), np.diff(lower.indptr))
        self.entries = (rows, columns, np.asarray(lower.data, dtype=np.float64))
        status = INT()
        self.state = library.ps_mumps_factor(self.size, lower.nnz, *self.entries, ct.byref(status))
        if not self.state:
            raise RuntimeError(f"MUMPS factorization returned INFOG(1)={status.value}")

    def solve_selected(self, sources, values, targets):
        sources, values, targets = self.query_arrays(sources, values, targets)
        if not len(sources) or not len(targets):
            return np.zeros(len(targets))
        rows, inverse = np.unique(sources + 1, return_inverse=True)
        rhs = np.bincount(inverse, weights=values, minlength=len(rows))
        answer = np.empty(len(targets))
        status = self.solve(self.state, len(rows), rows, rhs, len(targets), targets, answer)
        if status < 0:
            raise RuntimeError(f"MUMPS sparse right-hand-side solve returned INFOG(1)={status}")
        return answer

    def solve_with_inverse_entries(self, sources, values, targets):
        sources, values, targets = self.query_arrays(sources, values, targets)
        if not len(sources) or not len(targets):
            return np.zeros(len(targets))
        columns, inverse = np.unique(sources, return_inverse=True)
        weights = np.bincount(inverse, weights=values, minlength=len(columns))
        entries = len(columns) * len(targets)
        if entries >= np.iinfo(np.int32).max:
            raise ValueError("too many selected inverse entries")
        pointers = np.zeros(self.size + 1, dtype=np.int32)
        pointers[columns + 1] = len(targets)
        np.cumsum(pointers, out=pointers)
        pointers += 1
        rows = np.tile(targets + 1, len(columns))
        selected = np.empty(entries)
        status = self.inverse(self.state, entries, pointers, rows, selected)
        if status < 0:
            raise RuntimeError(f"MUMPS selected inversion returned INFOG(1)={status}")
        return weights @ selected.reshape(len(columns), len(targets))
