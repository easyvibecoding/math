"""Exact real and rational realization certificates for the Perles graph."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
import json

@dataclass(frozen=True)
class Q5:
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Q5) else Q5(Fraction(x))

    def __add__(self, other):
        other = self.lift(other)
        return Q5(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return self.lift(other) - self

    def __mul__(self, other):
        other = self.lift(other)
        return Q5(self.a * other.a + 5 * self.b * other.b,
                  self.a * other.b + self.b * other.a)

    def __truediv__(self, other):
        other = self.lift(other)
        denom = other.a**2 - 5 * other.b**2
        if denom == 0:
            raise ZeroDivisionError
        return self * Q5(other.a / denom, -other.b / denom)

    def __bool__(self):
        return bool(self.a or self.b)

    def sign(self):
        a, b = self.a, self.b
        if not a:
            return (b > 0) - (b < 0)
        if not b or (a > 0) == (b > 0):
            return (a > 0) - (a < 0)
        return ((a > 0) - (a < 0)) * ((a*a > 5*b*b) - (a*a < 5*b*b))

    __radd__ = __add__
    __rmul__ = __mul__


POINTS = tuple('123456789')
LINE_NAMES = ('1234', '167', '159', '269', '258', '379', '368', '478', '456')


def perles_points():
    t = Q5(Fraction(-1, 2), Fraction(1, 2))
    return dict(zip(POINTS, (
        (1, t, 0), (1, 0, 0), (1, -1, 0), (0, 1, 0), (0, 0, 1),
        (0, 1, 1), (1, 1+t, 1), (1, 0, 1), (1+t, 1, 1)
    ), strict=True))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return tuple(a[(i+1) % 3] * b[(i+2) % 3] - a[(i+2) % 3] * b[(i+1) % 3]
                 for i in range(3))


def lines_of(points):
    return {word: cross(points[word[0]], points[word[1]]) for word in LINE_NAMES}


def matches_to_graph(matches):
    line_vertex = {line: point for point, line in matches}
    vertices = POINTS + tuple(line for line in LINE_NAMES if line not in line_vertex)
    edges = {tuple(sorted((p, line_vertex.get(word, word)))) for word in LINE_NAMES for p in word}
    assert all(a != b for a, b in edges)
    return vertices, edges


def check_exact(vectors, edges, *, faithful=True):
    assert all(any(a) for a in vectors.values())
    for (a, x), (b, y) in combinations(vectors.items(), 2):
        assert any(cross(x, y)), f'collision {a} {b}'
        required = tuple(sorted((a, b))) in edges
        perpendicular = not dot(x, y)
        assert not required or perpendicular, f'missing edge {a} {b}'
        assert not faithful or required == perpendicular, f'extra edge {a} {b}'


def number(x):
    x = Q5.lift(x)
    return [str(x.a), str(x.b)]


MERGES = (('1', '368'), ('2', '456'), ('3', '167'), ('4', '269'), ('6', '1234'))


def vertices13():
    points = perles_points()
    t = points['1'][1]
    return points | {
        '159': (1, -2, -1), '258': (0, 2, 1),
        '379': (1+t, -t, -1-t), '478': (1+t, -1, -1)
    }


def witness_13():
    vectors = vertices13()
    names, edges = matches_to_graph(MERGES)
    assert len(edges) == 22 and len(names) == 13 and set(names) == vectors.keys()
    t = vectors['1'][1]
    assert not t*t+t-1
    assert t.sign() == 1

    def apply_form(v):
        x, y, z = v
        return t*x, y-z, 2*z-y

    for p, line in MERGES:
        assert p not in line
        assert not any(cross(apply_form(vectors[p]), lines_of(perles_points())[line]))
    assert all(any(a) for a in vectors.values())
    for (a, x), (b, y) in combinations(vectors.items(), 2):
        assert any(cross(x, y)), f'collision {a} {b}'
        assert (not dot(x, apply_form(y))) == (tuple(sorted((a, b))) in edges)
    return vectors, edges


def witness_18():
    names, edges = matches_to_graph(())
    points = perles_points()
    normals = lines_of(points)
    for u, v, w in product(range(5), repeat=3):
        ps = {i: (x+u*y+v*z, y+w*z, z) for i, (x,y,z) in points.items()}
        ns = {i: (a, b-u*a, (u*w-v)*a-w*b+c) for i, (a,b,c) in normals.items()}
        try:
            check_exact(ps | ns, edges)
        except AssertionError:
            continue
        assert set(ps | ns) == set(names)
        return (u,v,w), ps | ns, edges
    raise ValueError('no faithful shear in the finite candidate list')


def peel(names, edges):
    todo = set(names)
    order = []
    while todo:
        for v in sorted(todo):
            if sum(v in e and all(u in todo for u in e) for e in edges) <= 2:
                order.append(v)
                todo.remove(v)
                break
        else:
            raise ValueError('nonempty 3-core')
    return order


def primitive(v):
    scale = lcm(*(Fraction(x).denominator for x in v))
    integers = tuple(int(scale*x) for x in v)
    divisor = gcd(*integers)
    assert divisor > 0
    return tuple(x // divisor for x in integers)


def rationalize(vectors, edges, order):
    q = Fraction('2.23606797749979')
    r = Fraction('0.786151377757423')

    def rounded(x):
        x = Q5.lift(x)
        return x.a + x.b*q

    parameters = {}
    for v, (x, y, z) in vectors.items():
        x, y, z = map(rounded, (x, y, z))
        parameters[v] = (r*x, y-z, z)
    placed = {}
    for v in reversed(order):
        earlier = [placed[u] for u in placed if tuple(sorted((u,v))) in edges]
        seed = list(parameters[v])
        if len(earlier) == 2:
            seed = cross(*earlier)
        elif len(earlier) == 1:
            n = earlier[0]
            j = max(range(3), key=lambda k: abs(n[k]))
            seed[j] = -sum(n[k]*seed[k] for k in range(3) if k != j)/n[j]
        else:
            assert not earlier
        placed[v] = primitive(seed)
    check_exact(placed, edges)
    return placed


def verify_deletions(vectors, edges, exceptional):
    certificates = {}
    for v in sorted(vectors):
        names = vectors.keys() - {v}
        remaining = {e for e in edges if v not in e}
        if v == '6':
            assert set(exceptional) == names
            check_exact(exceptional, remaining)
            certificates[v] = {'vectors': exceptional}
        else:
            order = peel(names, remaining)
            placed = rationalize(vectors, remaining, order)
            assert set(placed) == names
            certificates[v] = {'peeling_order': order, 'vectors': placed}
    return certificates


def verify_edge_deletions(vectors, edges, exceptional):
    names = tuple(sorted(vectors))
    permutations = (
        names,
        ('1','8','2','5','3','7','4','9','258','6','379','159','478'),
        ('4','478','3','379','2','258','1','159','7','6','5','9','8'),
        ('4','9','3','7','2','5','1','8','379','6','258','478','159'),
    )
    certs = {}
    for order in permutations:
        assert set(order) == set(names)
        sigma = dict(zip(names, order, strict=True))
        assert {tuple(sorted((sigma[a], sigma[b]))) for a,b in edges} == edges
        for original, coordinates in exceptional.items():
            deleted = tuple(sorted(sigma[v] for v in original.split('-')))
            candidate = {sigma[v]: c for v,c in coordinates.items()}
            assert deleted in edges and candidate.keys() == vectors.keys()
            check_exact(candidate, edges-{deleted})
            certs['-'.join(deleted)] = {'vectors': candidate, 'transported_from': original}
    for e in sorted(edges):
        tag = '-'.join(e)
        if tag not in certs:
            order = peel(names, edges-{e})
            certs[tag] = {'vectors': rationalize(vectors, edges-{e}, order), 'peeling_order': order}
    assert len(certs) == len(edges)
    return certs


def encode(vectors):
    return {v: [number(x) for x in xs] for v, xs in vectors.items()}


if __name__ == '__main__':
    from pathlib import Path
    here = Path(__file__).resolve().parent
    special = json.loads((here / 'deleted-six.json').read_text())['vectors']
    thirteen, edges13 = witness_13()
    params, eighteen, edges18 = witness_18()
    cert = verify_deletions(thirteen, edges13, special)
    core = json.loads((here / 'core-edge-deletions.json').read_text())
    edge_certs = verify_edge_deletions(thirteen, edges13, core)
    print(json.dumps(
        {"polar_vertices": len(thirteen), "polar_edges": sorted(edges13),
         "polar_preimage_vectors": encode(thirteen),
         "polar_field": "Q(r), r>0, r^4+r^2-1=0, via A(x,y,z)=(rx,y-z,z)",
         "bipartite_vertices": len(eighteen), "bipartite_edges": sorted(edges18),
         "bipartite_faithful_shear": params, "bipartite_vectors": encode(eighteen),
         "vertex_deletions": cert, "edge_deletions": edge_certs}, indent=2, sort_keys=True))
