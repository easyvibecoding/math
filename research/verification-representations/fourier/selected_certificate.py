"""Check selected floating-point voltages against the physical circuit over Q."""

from collections import defaultdict
from fractions import Fraction


class SelectedVoltageVerifier:
    """Reuse one exactly checked Green-column residual for all grid translations."""

    def __init__(self, kernel, grid_side, axis_conductances, uniform_shunt):
        self.side = grid_side
        self.order = grid_side**2
        self.shunt = Fraction(uniform_shunt)
        self.kernel = tuple(Fraction(float(value)) for value in kernel)
        if grid_side < 3 or len(self.kernel) != self.order:
            raise ValueError("The certificate needs one full kernel column on a torus of side at least 3.")
        horizontal, vertical = map(Fraction, axis_conductances)
        if self.shunt <= 0 or min(horizontal, vertical) < 0:
            raise ValueError("The certificate requires positive grounding and nonnegative conductances.")
        residual = []
        for site, center in enumerate(self.kernel):
            x, y = divmod(site, self.side)
            across_x = self.kernel[self.index(x - 1, y)] + self.kernel[self.index(x + 1, y)]
            across_y = self.kernel[self.index(x, y - 1)] + self.kernel[self.index(x, y + 1)]
            applied = self.shunt * center + horizontal * (2 * center - across_x)
            applied += vertical * (2 * center - across_y)
            residual.append(Fraction(site == 0) - Fraction(1, self.order) - applied)
        self.kernel_residual = max(map(abs, residual))

    def index(self, x, y):
        return (x % self.side) * self.side + y % self.side

    def query(self, sources, currents, starts, ends, baseline, replacements, coefficients, targets, output):
        """Check distinct bond replacements using their conductances in the reference grid.

        Each pair in starts and ends must identify a reference bond. The given
        baseline values must be the corresponding weights in that grid. Compute
        each change exactly from the two provided weights to include any
        subtraction error from the floating-point solve.
        """
        rhs = defaultdict(Fraction)
        for site, current in zip(sources, currents, strict=True):
            rhs[int(site)] += Fraction(float(current))
        constant = sum(rhs.values()) / (self.shunt * self.order)
        defects = []
        for u, v, before, after, coefficient in zip(
                starts, ends, baseline, replacements, coefficients, strict=True):
            if after < 0:
                raise ValueError("The certificate requires nonnegative edited conductances.")
            delta = Fraction(float(after)) - Fraction(float(before))
            current = Fraction(float(coefficient))
            rhs[int(u)] -= current
            rhs[int(v)] += current
            defects.append((int(u), int(v), delta, current))
        sources = [(divmod(site, self.side), value) for site, value in rhs.items() if value]
        needed_sites = {site for u, v, _, _ in defects for site in (u, v)} | set(map(int, targets))
        voltages = {}
        for site in needed_sites:
            x, y = divmod(site, self.side)
            voltages[site] = constant + sum(
                current * self.kernel[self.index(x - sx, y - sy)]
                for (sx, sy), current in sources
            )

        local = defaultdict(Fraction)
        for u, v, delta, current in defects:
            inconsistency = current - delta * (voltages[u] - voltages[v])
            local[u] += inconsistency
            local[v] -= inconsistency
        residual = self.kernel_residual * sum(abs(value) for _, value in sources)
        residual += max(map(abs, local.values()), default=0)
        rounding = max((abs(Fraction(float(value)) - voltages[int(site)])
                        for value, site in zip(output, targets, strict=True)), default=0)
        return rounding + residual / self.shunt, len(sources), len(needed_sites)
