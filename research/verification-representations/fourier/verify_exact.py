"""Exact small Fourier and signed-update fixtures for periodic circuits."""

from dataclasses import dataclass
from fractions import Fraction
import json


COSINES = {
    3: (Fraction(1), Fraction(-1, 2), Fraction(-1, 2)),
    4: (Fraction(1), Fraction(0), Fraction(-1), Fraction(0)),
}


@dataclass(frozen=True)
class Torus:
    width: int
    height: int
    horizontal: Fraction
    vertical: Fraction
    ground: Fraction

    @property
    def order(self):
        return self.width * self.height

    def index(self, x, y):
        return (x % self.width) * self.height + y % self.height

    def edges(self):
        weights = {}
        for site in range(self.order):
            x, y = divmod(site, self.height)
            for neighbor, weight in (
                (self.index(x + 1, y), self.horizontal),
                (self.index(x, y + 1), self.vertical),
            ):
                edge = tuple(sorted((site, neighbor)))
                assert edge not in weights
                weights[edge] = weight
        return weights


def cosine(period, mode):
    # Pair k with -k on each axis to use real characters in the kernel.
    return COSINES[period][mode % period]


def fourier_kernel(torus):
    modes = []
    for k in range(torus.width):
        for ell in range(torus.height):
            eigenvalue = torus.ground
            eigenvalue += 2 * torus.horizontal * (1 - cosine(torus.width, k))
            eigenvalue += 2 * torus.vertical * (1 - cosine(torus.height, ell))
            if eigenvalue:
                modes.append((k, ell, 1 / eigenvalue))
            else:
                assert (k, ell) == (0, 0)

    return [
        sum(
            inverse_eigenvalue * cosine(torus.width, k * x) * cosine(torus.height, ell * y)
            for k, ell, inverse_eigenvalue in modes
        ) / torus.order
        for x in range(torus.width)
        for y in range(torus.height)
    ]


def green_entry(torus, kernel, target, source):
    target_x, target_y = divmod(target, torus.height)
    source_x, source_y = divmod(source, torus.height)
    return kernel[torus.index(target_x - source_x, target_y - source_y)]


def assemble(order, weights, shunts):
    matrix = [[Fraction(0) for _ in range(order)] for _ in range(order)]
    for site, shunt in enumerate(shunts):
        matrix[site][site] = shunt
    for (u, v), weight in weights.items():
        matrix[u][u] += weight
        matrix[v][v] += weight
        matrix[u][v] -= weight
        matrix[v][u] -= weight
    return matrix


def edited_matrix(torus, edits):
    """Apply absolute physical weight totals before assembling the reference."""
    weights = torus.edges()
    shunts = [torus.ground] * torus.order
    for u, v, delta in edits:
        if v is None:
            shunts[u] += delta
        else:
            weights[tuple(sorted((u, v)))] += delta
    assert all(weight >= 0 for weight in weights.values())
    assert all(shunt >= 0 for shunt in shunts)
    return assemble(torus.order, weights, shunts)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def direct_solve(matrix, force):
    """Eliminate the given rational system with exact row pivoting."""
    order = len(force)
    rows = [row + [value] for row, value in zip(matrix, force, strict=True)]
    for column in range(order):
        pivot = next((i for i in range(column, order) if rows[i][column]), None)
        if pivot is None:
            raise ValueError("singular exact system")
        rows[pivot], rows[column] = rows[column], rows[pivot]
        for i in range(column + 1, order):
            multiplier = rows[i][column] / rows[column][column]
            for j in range(column, order + 1):
                rows[i][j] -= multiplier * rows[column][j]
    solution = [Fraction(0)] * order
    for row in range(order - 1, -1, -1):
        remainder = dot(rows[row][row + 1:order], solution[row + 1:])
        solution[row] = (rows[row][-1] - remainder) / rows[row][row]
    return solution


def response(torus, kernel, edits, force):
    """Solve with I + DK, so all signed edit columns including zeroes are valid."""
    def entry(target, source):
        return green_entry(torus, kernel, target, source)

    active_sources = [(i, value) for i, value in enumerate(force) if value]
    base = [
        sum(value * entry(i, j) for j, value in active_sources)
        for i in range(torus.order)
    ]
    columns = [
        [entry(i, u) - (entry(i, v) if v is not None else 0) for i in range(torus.order)]
        for u, v, _ in edits
    ]
    local = [
        [Fraction(row == col) + delta * (values[u] - (values[v] if v is not None else 0))
         for col, values in enumerate(columns)]
        for row, (u, v, delta) in enumerate(edits)
    ]
    projected = [delta * (base[u] - (base[v] if v is not None else 0))
                 for u, v, delta in edits]
    correction = direct_solve(local, projected)
    return [value - sum(z * column[i] for z, column in zip(correction, columns, strict=True))
            for i, value in enumerate(base)]


def check_inverse(torus, kernel):
    """Check every shifted column against the independent physical stencil."""
    matrix = edited_matrix(torus, [])
    shift = Fraction(1, torus.order) if torus.ground == 0 else 0
    for source in range(torus.order):
        column = [green_entry(torus, kernel, target, source) for target in range(torus.order)]
        assert matvec(matrix, column) == [Fraction(i == source) - shift for i in range(torus.order)]
        assert sum(column) == (1 / torus.ground if torus.ground else 0)


def grounded_checks():
    results = []
    for width, height in ((3, 4), (4, 4)):
        torus = Torus(width, height, Fraction(5, 4), Fraction(3, 2), Fraction(1, 3))
        origin = torus.index(0, 0)
        across_boundary = torus.index(-1, 0)
        mid = torus.index(1, 1)
        north = torus.index(1, 2)
        east = torus.index(0, 1)
        opposite = torus.index(-1, -1)
        force = [Fraction(0)] * torus.order
        force[origin], force[mid], force[opposite] = Fraction(3, 2), Fraction(-2, 5), Fraction(1, 7)
        fixtures = [
            ("baseline", []),
            ("mixed_sign_and_edge_deletion", [
                (origin, across_boundary, -torus.horizontal),
                (mid, north, Fraction(1, 2)),
                (east, None, -torus.ground),
                (origin, None, Fraction(1, 5)),
            ]),
            ("reversed_repeated_and_zero_edits", [
                (origin, across_boundary, Fraction(-1, 4)),
                (across_boundary, origin, Fraction(1, 3)),
                (mid, north, Fraction(1, 7)),
                (north, mid, Fraction(-1, 7)),
                (opposite, None, Fraction(0)),
            ]),
        ]
        kernel = fourier_kernel(torus)
        check_inverse(torus, kernel)
        cases = []
        for name, edits in fixtures:
            matrix = edited_matrix(torus, edits)
            expected = direct_solve(matrix, force)
            observed = response(torus, kernel, edits, force)
            assert observed == expected
            assert matvec(matrix, observed) == force
            cases.append({
                "case": name,
                "reduced_order": len(edits),
                "voltage_at_origin": str(observed[origin]),
                "all_voltages_match_exactly": True,
            })
        results.append({
            "shape": [width, height],
            "edge_count": len(torus.edges()),
            "shunt_count": torus.order,
            "horizontal_weight": str(torus.horizontal),
            "vertical_weight": str(torus.vertical),
            "ground_weight": str(torus.ground),
            "base_entries_checked": torus.order**2,
            "cases": cases,
        })
    return results


def ungauged_checks():
    torus = Torus(3, 4, Fraction(5, 4), Fraction(3, 2), Fraction(0))
    kernel = fourier_kernel(torus)
    check_inverse(torus, kernel)
    force = [Fraction(0)] * torus.order
    force[0], force[torus.index(1, 0)] = Fraction(1), Fraction(-1)
    balanced_removal = [(0, torus.index(1, 0), -torus.horizontal)]
    matrix = edited_matrix(torus, balanced_removal)
    gauge = Fraction(1, torus.order)
    expected = direct_solve([[weight + gauge for weight in row] for row in matrix], force)
    observed = response(torus, kernel, balanced_removal, force)
    assert observed == expected and sum(observed) == 0
    assert matvec(matrix, observed) == force

    isolated = [(u, v, -w) for (u, v), w in torus.edges().items() if 0 in (u, v)]
    isolated_matrix = edited_matrix(torus, isolated)
    null_vector = [Fraction(torus.order - 1)] + [Fraction(-1)] * (torus.order - 1)
    assert sum(force) == sum(null_vector) == 0
    assert matvec(isolated_matrix, null_vector) == [0] * torus.order
    assert dot(null_vector, force) == torus.order
    try:
        response(torus, kernel, isolated, force)
    except ValueError as error:
        assert str(error) == "singular exact system"
    else:
        raise AssertionError("isolating a vertex must make the reduced system singular")

    return {
        "shape": [torus.width, torus.height],
        "projected_base_entries_checked": torus.order**2,
        "connected_deletion_mean_zero_matches_exactly": True,
        "connected_deletion_voltage_at_origin": str(observed[0]),
        "isolating_edit_count": len(isolated),
        "isolated_component_net_current": str(force[0]),
        "isolated_update_reduced_system_singular": True,
    }


if __name__ == "__main__":
    print(json.dumps({"grounded": grounded_checks(), "ungauged": ungauged_checks()}, indent=2))
