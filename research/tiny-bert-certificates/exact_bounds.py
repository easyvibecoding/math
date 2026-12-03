"""Integer intervals and one-variable Taylor enclosures for the checker."""
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt

import numpy as np


BITS = 56
S = 1 << BITS
LIMIT = 1 << 59
STORE_LIMIT = 1 << 112
CTX = Context(prec=92)
DOWN = Context(prec=92, rounding=ROUND_FLOOR)
UP = Context(prec=92, rounding=ROUND_CEILING)


class BoundFailure(ArithmeticError):
    """The enclosure is too wide for a primitive to produce a result."""


def peak(a):
    a = np.asarray(a)
    return max(abs(int(a.max())), abs(int(a.min())))


def grid(a):
    a = np.asarray(a)
    p = peak(a)
    if p >= STORE_LIMIT:
        raise BoundFailure("grid magnitude cap")
    return np.asarray(a, dtype=np.int64 if p < LIMIT else object)


def raw_product(a, b, *, matrix=False):
    a, b = np.asarray(a), np.asarray(b)
    count = a.shape[-1] if matrix else 1
    wide = peak(a) * peak(b) * count >= LIMIT
    if wide:
        a, b = a.astype(object), b.astype(object)
    return np.asarray(a @ b if matrix else a * b, dtype=object if wide else np.int64)


def floor(n, d):
    return n // d


def ceil(n, d):
    return -((-n) // d)


@dataclass(frozen=True)
class I:
    lo: np.ndarray
    hi: np.ndarray

    def __post_init__(self):
        lo, hi = grid(self.lo), grid(self.hi)
        if lo.shape != hi.shape or np.any(lo > hi):
            raise ValueError("invalid interval")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    @staticmethod
    def constant(a):
        return I(a, a)

    @staticmethod
    def rational(n, d=1):
        return I(floor(n * S, d), ceil(n * S, d))

    @staticmethod
    def binary32(a):
        # Multiplication by a power of two in binary64 is exact for all
        # bounded, finite binary32 inputs. Extracts the enclosing dyadic grid.
        if a.dtype != np.dtype('<f4') or not np.all(np.isfinite(a)):
            raise ValueError("expected finite binary32 checkpoint data")
        scaled = a.astype(np.float64) * S
        if np.any(np.abs(scaled) >= 2**62):
            raise ValueError("checkpoint coefficient outside input cap")
        return I(np.floor(scaled).astype(np.int64), np.ceil(scaled).astype(np.int64))

    @property
    def mag(self):
        return np.asarray(np.maximum(np.abs(self.lo), np.abs(self.hi)))

    @property
    def mid(self):
        return (self.lo + self.hi) // 2

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = np.stack([raw_product(a, b) for a in (self.lo, self.hi)
                             for b in (other.lo, other.hi)])
        return I(floor(products.min(axis=0), S), ceil(products.max(axis=0), S))

    def __matmul__(self, other):
        cm, dm = self.mid, other.mid
        cr, dr = self.hi - cm, other.hi - dm
        center = raw_product(cm, dm, matrix=True).astype(object)
        radius = mm_envelope(np.abs(cm), cr, np.abs(dm), dr)
        return I(floor(center - radius, S), ceil(center + radius, S))

    def square(self):
        min_abs = np.where((self.lo <= 0) & (self.hi >= 0), 0,
                           np.minimum(np.abs(self.lo), np.abs(self.hi)))
        return I(floor(raw_product(min_abs, min_abs), S),
                 ceil(raw_product(self.mag, self.mag), S))

    def sum(self, axis, keepdims=False):
        mode = object if peak(self.mag) * self.lo.shape[axis] >= LIMIT else np.int64
        return I(self.lo.sum(axis, keepdims=keepdims, dtype=mode),
                 self.hi.sum(axis, keepdims=keepdims, dtype=mode))

    def divide_int(self, n):
        return I(floor(self.lo, n), ceil(self.hi, n))

    def reciprocal(self):
        if np.any(self.lo <= 0):
            raise BoundFailure("denominator interval includes zero")
        return I(floor(S * S, self.hi.astype(object)), ceil(S * S, self.lo.astype(object)))

    def sqrt(self):
        if np.any(self.lo < 0):
            raise BoundFailure("square-root interval includes negative values")
        lo = unary_int(self.lo, lambda x: isqrt(x * S))
        hi = unary_int(self.hi, lambda x: isqrt(x * S - 1) + 1 if x else 0)
        return I(lo, hi)

    def __getitem__(self, key):
        return I(self.lo[key], self.hi[key])

    def reshape(self, *shape):
        return I(self.lo.reshape(*shape), self.hi.reshape(*shape))

    def transpose(self, *axes):
        return I(self.lo.transpose(*axes), self.hi.transpose(*axes))


def unary_int(a, f):
    values = [f(int(x)) for x in a.flat]
    return grid(np.asarray(values, dtype=object)).reshape(a.shape)


def mm_envelope(x, ex, y, ey):
    # Radius at scale S². Use Python integers for the sum.
    return (raw_product(x, ey, matrix=True).astype(object) +
            raw_product(ex, y, matrix=True).astype(object) +
            raw_product(ex, ey, matrix=True).astype(object))


@dataclass(frozen=True)
class T:
    """For the common variable u in [-1,1], value ∈ c + a*u + [-r,r]."""
    c: I
    a: I
    r: np.ndarray

    def __post_init__(self):
        r = grid(self.r)
        if r.shape != self.c.lo.shape or self.a.lo.shape != self.c.lo.shape or np.any(r < 0):
            raise ValueError("invalid Taylor enclosure")
        object.__setattr__(self, 'r', r)

    @staticmethod
    def const(i):
        z = np.zeros_like(i.lo)
        return T(i, I.constant(z), z)

    @property
    def hull(self):
        width = self.a.mag + self.r
        return I(self.c.lo - width, self.c.hi + width)

    @property
    def varying(self):
        return bool(np.any(self.a.mag) or np.any(self.r))

    def __add__(self, other):
        return T(self.c + other.c, self.a + other.a, self.r + other.r)

    def __neg__(self):
        return T(-self.c, -self.a, self.r)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not self.varying and not other.varying:
            return T.const(self.c * other.c)
        e = (raw_product(self.c.mag, other.r).astype(object) +
             raw_product(self.r, other.c.mag).astype(object) +
             raw_product(self.a.mag + self.r, other.a.mag + other.r).astype(object))
        return T(self.c * other.c, self.c * other.a + self.a * other.c, ceil(e, S))

    def __matmul__(self, other):
        if not self.varying and not other.varying:
            return T.const(self.c @ other.c)
        e = (raw_product(self.c.mag, other.r, matrix=True).astype(object) +
             raw_product(self.r, other.c.mag, matrix=True).astype(object) +
             raw_product(self.a.mag + self.r, other.a.mag + other.r, matrix=True).astype(object))
        return T(self.c @ other.c, self.c @ other.a + self.a @ other.c, ceil(e, S))

    def sum(self, axis, keepdims=False):
        mode = object if peak(self.r) * self.r.shape[axis] >= LIMIT else np.int64
        return T(self.c.sum(axis, keepdims), self.a.sum(axis, keepdims),
                 self.r.sum(axis, keepdims=keepdims, dtype=mode))

    def divide_int(self, n):
        return T(self.c.divide_int(n), self.a.divide_int(n), ceil(self.r, n))

    def square(self):
        return self * self if self.varying else T.const(self.c.square())

    def __getitem__(self, key):
        return T(self.c[key], self.a[key], self.r[key])

    def reshape(self, *shape):
        return T(self.c.reshape(*shape), self.a.reshape(*shape), self.r.reshape(*shape))

    def transpose(self, *axes):
        return T(self.c.transpose(*axes), self.a.transpose(*axes), self.r.transpose(*axes))

    def nonlinear(self, fn, grad, curvature):
        if not self.varying:
            return T.const(fn(self.c))
        derivative = grad(self.c)
        width = (self.a.mag + self.r).astype(object)
        rem = ceil(2 * S * derivative.mag.astype(object) * self.r +
                   curvature(self.hull).astype(object) * width * width, 2*S*S)
        return T(fn(self.c), derivative * self.a, rem)


def const(n, d=1):
    return T.const(I.rational(n, d))


def decimal_grid(n):
    return CTX.divide(Decimal(n), Decimal(S))


def dec_to_grid(x, *, upper):
    ctx = UP if upper else DOWN
    return int(ctx.to_integral_value(ctx.multiply(x, Decimal(S))))


@lru_cache(maxsize=32768)
def exp_point(n):
    if n <= -BITS * S:
        return 0, 1  # e > 2, hence exp(-BITS) < 2**(-BITS).
    if n >= 20*S:
        raise BoundFailure("exponential range cap")
    y = CTX.exp(decimal_grid(n))
    result = (dec_to_grid(CTX.next_minus(y), upper=False), dec_to_grid(CTX.next_plus(y), upper=True))
    if result[1] >= STORE_LIMIT:
        raise BoundFailure("exponential grid cap")
    return result


def monotone(x, point):
    return I(unary_int(x.lo, lambda n: point(n)[0]), unary_int(x.hi, lambda n: point(n)[1]))


def exp_i(x):
    return monotone(x, exp_point)


def exp(x):
    return x.nonlinear(exp_i, exp_i, lambda h: exp_i(h).hi)


def inv(x):
    f = I.reciprocal
    return x.nonlinear(f, lambda c: -f(c).square(),
                       lambda h: (I.rational(2) * f(h) * f(h).square()).hi)


def invsqrt(x):
    def f(i):
        return i.sqrt().reciprocal()
    def d(i):
        return -(f(i) * f(i).square()).divide_int(2)
    def curv(h):
        y = f(h)
        return (I.rational(3, 4) * y * y.square().square()).hi
    return x.nonlinear(f, d, curv)


@lru_cache(maxsize=32768)
def tanh_point(n):
    if n == 0:
        return 0, 0
    l, h = exp_point(-2 * abs(n))
    lo, hi = floor(S * (S-h), S+h), ceil(S * (S-l), S+l)
    return (-hi, -lo) if n < 0 else (lo, hi)


def tanh(x):
    f = lambda i: monotone(i, tanh_point)
    return x.nonlinear(f, lambda i: I.rational(1) - f(i).square(),
                       lambda h: np.full_like(h.lo, 2*S))


def atan_bounds(q, terms):
    partial = sum((Fraction((-1)**j, (2*j + 1)*q**(2*j+1)) for j in range(terms)), Fraction())
    adjacent = partial + Fraction((-1)**terms, (2*terms + 1)*q**(2*terms+1))
    return min(partial, adjacent), max(partial, adjacent)


def normalizer():
    a, b = atan_bounds(5, 52), atan_bounds(239, 20)
    pi_l, pi_h = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
    dl = DOWN.divide(Decimal(2*pi_l.numerator), Decimal(pi_l.denominator))
    du = UP.divide(Decimal(2*pi_h.numerator), Decimal(pi_h.denominator))
    return (DOWN.divide(Decimal(1), CTX.next_plus(CTX.sqrt(du))),
            UP.divide(Decimal(1), CTX.next_minus(CTX.sqrt(dl))))


PHI_COEFF = normalizer()
HALF = Decimal('0.5')
ONE = Decimal(1)
SMALL_TERM = Decimal('1e-21')
TAIL_FACTOR = sum((Fraction(50**k, factorial(k)) for k in range(88)), Fraction())
TAIL_GRID = ceil(S * TAIL_FACTOR.denominator, 10 * TAIL_FACTOR.numerator)


@lru_cache(maxsize=32768)
def cdf_point(n):
    if n == 0:
        return S // 2, S // 2
    if abs(n) >= 10*S:
        # Gaussian tail bound: 1-Phi(10) <= phi(10)/10.
        # The positive Taylor terms give a rational lower bound for exp(50).
        return (0, TAIL_GRID) if n < 0 else (S-TAIL_GRID, S)
    x = decimal_grid(abs(n))
    u_lo = DOWN.divide(DOWN.multiply(x, x), Decimal(2))
    u_hi = UP.divide(UP.multiply(x, x), Decimal(2))
    lo = hi = term_lo = term_hi = x
    for k in range(1, 250):
        term_lo = DOWN.divide(DOWN.multiply(term_lo, u_lo), Decimal(k))
        term_hi = UP.divide(UP.multiply(term_hi, u_hi), Decimal(k))
        lower = DOWN.divide(term_lo, Decimal(2*k + 1))
        upper = UP.divide(term_hi, Decimal(2*k + 1))
        if k >= 50 and upper < SMALL_TERM:
            # This next term has the sign of, and bounds, the remaining tail.
            if k % 2:
                lo = DOWN.subtract(lo, upper)
            else:
                hi = UP.add(hi, upper)
            break
        if k % 2:
            lo, hi = DOWN.subtract(lo, upper), UP.subtract(hi, lower)
        else:
            lo, hi = DOWN.add(lo, lower), UP.add(hi, upper)
    else:
        raise BoundFailure("normal CDF Taylor cap")
    lo = max(Decimal(0), lo)
    lo = DOWN.add(HALF, DOWN.multiply(PHI_COEFF[0], lo))
    hi = UP.add(HALF, UP.multiply(PHI_COEFF[1], hi))
    if n < 0:
        lo, hi = DOWN.subtract(ONE, hi), UP.subtract(ONE, lo)
    return max(0, dec_to_grid(lo, upper=False)), min(S, dec_to_grid(hi, upper=True))


def gelu(x):
    def cdf(i):
        return monotone(i, cdf_point)
    def derivative(i):
        coef = I(dec_to_grid(PHI_COEFF[0], upper=False), dec_to_grid(PHI_COEFF[1], upper=True))
        return cdf(i) + i * coef * exp_i((-i.square()).divide_int(2))
    return x.nonlinear(lambda i: i * cdf(i), derivative, lambda h: np.full_like(h.lo, S))
