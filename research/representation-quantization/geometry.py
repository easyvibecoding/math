"""Train-fitted representations and exact code-collision measurements."""

from math import isqrt

import numpy as np


FINEST_BITS = 16
DEFAULT_BOUND = 3.0
DISTANCE_BLOCK_BYTES = 8 * 1024**2


def _feature_matrix(values):
    matrix = np.asarray(values, dtype=np.float64)
    if matrix.ndim != 2 or matrix.shape[1] == 0 or not np.all(np.isfinite(matrix)):
        raise ValueError("expected a finite feature matrix with at least one column")
    return matrix


def _labels(values, size):
    labels = np.asarray(values)
    if labels.shape != (size,) or not np.all((labels == 0) | (labels == 1)):
        raise ValueError("expected one binary label per feature row")
    return labels.astype(bool, copy=False)


def _scale(training_rows):
    # Keep a constant training coordinate in the native space, with unit scale.
    deviations = training_rows.std(axis=0)
    deviations[deviations == 0.0] = 1.0
    return deviations


def representations(features, fit_mask, dimensions=(2, 4)):
    """Fit normalization and raw-feature PCA using training rows only.

    Returns representation arrays and separate transform metadata, indexed by
    native/pca{dimension}. Native reconstruction is z * scale + mean.
    """
    features = _feature_matrix(features)
    fit_mask = np.asarray(fit_mask)
    if fit_mask.shape != (len(features),) or fit_mask.dtype.kind != "b" or not fit_mask.any():
        raise ValueError("expected a nonempty training-row boolean mask")
    dimensions = tuple(dimensions)
    training = features[fit_mask]
    if any(type(dimension) is not int or not 1 <= dimension <= min(training.shape)
           for dimension in dimensions):
        raise ValueError("PCA dimension exceeds the training matrix shape")

    mean = training.mean(axis=0)
    centered = features - mean
    native_scale = _scale(training)
    spaces = {"native": centered / native_scale}
    transforms = {"native": {"mean": mean, "scale": native_scale,
                             "components": None, "variance_retained": 1.0}}
    if not dimensions:
        return spaces, transforms

    _, singular_values, components = np.linalg.svd(centered[fit_mask], full_matrices=False)
    components = components[:max(dimensions)].copy()
    # Fix the orientation of each axis using its largest absolute loading.
    pivot = np.abs(components).argmax(axis=1)
    components *= np.sign(components[np.arange(len(components)), pivot])[:, None]
    scores = centered @ components.T
    scales = _scale(scores[fit_mask])
    variances = singular_values**2
    total_variance = variances.sum()
    for dimension in dimensions:
        name = f"pca{dimension}"
        spaces[name] = scores[:, :dimension] / scales[:dimension]
        transforms[name] = {
            "mean": mean,
            "scale": scales[:dimension],
            "components": components[:dimension],
            "variance_retained": float(variances[:dimension].sum() / total_variance)
            if total_variance > 0 else 0.0,
        }
    return spaces, transforms


def _check_bound(bound):
    if not np.isfinite(bound) or bound <= 0 or not np.isfinite(2 * bound):
        raise ValueError("clipping bound must be positive and finite")


def clip_features(z, bound=DEFAULT_BOUND):
    """Apply the fixed coordinate range used by the quantized conditions."""
    _check_bound(bound)
    return np.clip(_feature_matrix(z), -bound, bound)


def clipping_counts(z, bound=DEFAULT_BOUND):
    """Count values and sample rows outside the fixed coordinate range."""
    _check_bound(bound)
    outside = np.abs(_feature_matrix(z)) > bound
    return {"entries": int(outside.sum()), "rows": int(outside.any(axis=1).sum())}


def quantize(z, bits, bound=DEFAULT_BOUND):
    """Return nested integer codes and bin midpoints for 1 through 16 bits."""
    _check_bound(bound)
    if type(bits) is not int or not 1 <= bits <= FINEST_BITS:
        raise ValueError(f"bit depth must be an integer from 1 to {FINEST_BITS}")
    z = _feature_matrix(z)
    # Interior edges and side=right define half-open cells without dropping an
    # immediately preceding float into the upper cell through subtract/scale.
    edges = np.linspace(-bound, bound, (1 << FINEST_BITS) + 1)[1:-1]
    fine = np.searchsorted(edges, z, side="right").astype(np.uint16)
    codes = fine >> (FINEST_BITS - bits)
    step = (2 * bound) / (1 << bits)
    midpoints = -bound + (codes.astype(np.float64) + 0.5) * step
    return codes, midpoints


def collision_counts(keys, labels, ids):
    """Count exact mixed-label cells and their held-out empirical error floor."""
    keys = np.asarray(keys)
    if (keys.ndim != 2 or keys.shape[1] == 0 or keys.dtype.kind not in "fiu"
            or not np.all(np.isfinite(keys))):
        raise ValueError("expected a finite matrix of floating or integer collision keys")
    labels = _labels(labels, len(keys))
    ids = np.asarray(ids)
    if ids.shape != (len(keys),):
        raise ValueError("expected one identifier per feature row")

    distinct, inverse = np.unique(keys, axis=0, return_inverse=True)
    inverse = inverse.reshape(-1)
    negative = np.bincount(inverse[~labels], minlength=len(distinct))
    positive = np.bincount(inverse[labels], minlength=len(distinct))
    mixed = (negative > 0) & (positive > 0)
    occupied_mixed = np.flatnonzero(mixed)
    witness = None
    if len(occupied_mixed):
        in_cell = inverse == occupied_mixed[0]
        witness = {
            "negative_id": min(map(str, ids[in_cell & ~labels])),
            "positive_id": min(map(str, ids[in_cell & labels])),
        }
    return {
        "occupied": len(distinct),
        "mixed": int(mixed.sum()),
        "mixed_rows": int((negative[mixed] + positive[mixed]).sum()),
        "opposite_pairs": int((negative * positive).sum()),
        "error_floor": int(np.minimum(negative, positive).sum()),
        "witness": witness,
    }


def cross_label_distances(z, labels):
    """Summarize each row's distance to its nearest opposite-label row."""
    z = _feature_matrix(z)
    labels = _labels(labels, len(z))
    negative, positive = z[~labels], z[labels]
    if not len(negative) or not len(positive):
        raise ValueError("distance measurement requires both labels")

    nearest_negative = np.full(len(negative), np.inf)
    nearest_positive = np.full(len(positive), np.inf)
    block = max(1, isqrt(DISTANCE_BLOCK_BYTES // (z.shape[1] * z.itemsize)))
    for i in range(0, len(negative), block):
        for j in range(0, len(positive), block):
            delta = negative[i:i + block, None, :] - positive[None, j:j + block, :]
            squared = np.einsum("ijk,ijk->ij", delta, delta)
            lo = nearest_negative[i:i + block]
            hi = nearest_positive[j:j + block]
            np.minimum(lo, squared.min(axis=1), out=lo)
            np.minimum(hi, squared.min(axis=0), out=hi)
    nearest = np.sqrt(np.concatenate((nearest_negative, nearest_positive)))
    return {"minimum": float(nearest.min()), "median": float(np.median(nearest))}
