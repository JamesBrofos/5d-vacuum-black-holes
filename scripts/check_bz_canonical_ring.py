"""Exact canonical spectral frames for a doubly and a singly spinning balanced ring."""

from typing import NamedTuple

from itertools import combinations_with_replacement
from math import prod
from flint import ctx, fmpq as Q, fmpq_series as S
import sympy as sp
from check_bz_frames import dressed_frame
from check_bz_ring_limits import (
    ORIGINS,
    C1,
    C2,
    C3,
    entries,
    diagonal,
    adjugate,
    square_root,
)

CHANGE = entries(
    [[1, Q(24, 121), Q(6, 11)], [0, Q(37, 35), Q(-12, 35)], [0, Q(-12, 35), Q(37, 35)]]
)


class Ring(NamedTuple):
    origins: tuple
    polarizations: tuple
    basis: object


TWO_SPINS = Ring(ORIGINS, (C1, C2, C3), CHANGE)
ONE_SPIN = Ring(
    tuple(Q(i, 32) for i in (-15, -3, 3, 9)), (1, 0, 0), diagonal([1, 1, 1])
)


def dressing_polynomials(h, T, p, lam, ring):
    """Raw CHT numerator and denominator with p=h*p_phys, T=h²*t, lam=h*lambda."""
    C1, C2, C3 = ring.polarizations
    a, b, c, d = p
    rows = entries(
        [
            [-C1 * (d - a) * (b - a), h * (c - a), 0],
            [0, C2 * (T + d * b) * (c - b), d * (d - b) * (a - b)],
            [-(T + d * c) * (b - c), 0, h * C3 * d * (a - c)],
        ]
    )
    g = diagonal([h * a * c * d, -a * b * d * d, -T * b * c])
    seed = diagonal(
        [
            h * d * (a - lam) * (c - lam),
            -d * (a - lam) * (b - lam) * (d - lam),
            -(b - lam) * (c - lam) * (T + d * lam),
        ]
    )
    factor = {
        (i, j): T + p[i] * p[j] for i, j in combinations_with_replacement(range(3), 2)
    }
    inner = rows @ g @ rows.T
    gamma = entries(
        [
            [
                inner[i, j]
                * prod(q for ij, q in factor.items() if ij != tuple(sorted((i, j))))
                for j in range(3)
            ]
            for i in range(3)
        ]
    )
    adj = adjugate(gamma)
    det = sum(gamma[0, i] * adj[i, 0] for i in range(3))
    base = det * a * b * c
    row_factors = entries(
        [
            [-h * d * (c - lam), d * (b - lam) * (d - lam), 0],
            [0, d * (a - lam) * (d - lam), (c - lam) * (T + d * lam)],
            [-h * d * (a - lam), 0, (b - lam) * (T + d * lam)],
        ]
    )
    correction = (
        g @ rows.T @ diagonal([b * c, a * c, a * b]) @ adj @ (rows * row_factors)
    )
    num = entries(
        [
            [
                prod(factor.values()) * correction[i, j] + base * seed[i, j]
                for j in range(3)
            ]
            for i in range(3)
        ]
    )
    return num, h * base * (d - lam) * (T + d * lam)


def extract(num, den):
    """Extract the common quotient limit using coefficients within precision."""
    v = den.valuation()
    assert v >= 0

    def value(e):
        assert e.prec > v and all(e[i] == 0 for i in range(v)), (e.valuation(), v)
        return e[v] / den[v]

    return sp.Matrix(3, 3, lambda i, j: sp.Rational(str(value(num[i, j]))))


class Jet:
    """First t derivative with coefficients in a rational power series ring."""

    def __init__(self, value, dot=0):
        self.value, self.dot = value, dot

    def __add__(self, other):
        other = asjet(other)
        return Jet(self.value + other.value, self.dot + other.dot)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, -self.dot)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = asjet(other)
        return Jet(
            self.value * other.value, self.dot * other.value + self.value * other.dot
        )

    __rmul__ = __mul__


def asjet(item):
    return item if isinstance(item, Jet) else Jet(item)


def left_axis(k, ring):
    """Differentiate once at t=0 before taking the positive end of −z."""
    ctx.cap = 24
    h = S([0, 1])
    T = Jet(h * 0, h * h)

    def lift(a):
        return Jet(2 * (1 + h * a), h * h / (2 * (1 + h * a)))

    p = tuple(lift(j) for j in ring.origins)
    lam = lift(k)
    num, den = dressing_polynomials(Jet(h), T, p, lam, ring)
    pre = diagonal([-1, -1, h / (2 * (1 + h * k))])
    num = (
        pre
        @ ring.basis.T
        @ entries([[asjet(num[i, j]).dot for j in range(3)] for i in range(3)])
        @ ring.basis
    )
    assert den.value.valuation() == -1
    return extract(num, den.dot)


def spatial_ray(k, cosine, ring):
    """Flat comparison (198) on the nonzero sheet along an oblique spatial ray."""
    ctx.cap = 24
    h = S([0, 1])
    T = 1 - cosine**2

    def lift(j):
        d = h * j - cosine
        return d + square_root(d * d + T)

    p = tuple(lift(j) for j in ring.origins)
    if cosine < 0:
        lam = lift(k)
        pre = diagonal([-1, -2 / (1 - cosine), h / 2])
    else:
        d = h * k - cosine
        lam = d - square_root(d * d + T)
        pre = diagonal([-1, -h / 2, -2 / (1 + cosine)])
    num, den = dressing_polynomials(h, T, p, lam, ring)
    num = pre @ ring.basis.T @ num @ ring.basis
    return extract(num, den)


def exterior_matrices(k, ring):
    origin = sp.Rational(str(ring.origins[3]))
    left, right = [], []
    for a in (2, 3, 4, 5):
        left_value = left_axis(Q(a), ring)
        assert (
            left_value
            == spatial_ray(Q(a), Q(-3, 5), ring)
            == spatial_ray(Q(a), Q(-5, 13), ring)
        )
        right_value = spatial_ray(Q(a), Q(3, 5), ring)
        assert right_value == spatial_ray(Q(a), Q(5, 13), ring)
        left.append((a, (a - origin) * left_value))
        right.append((a, (a - origin) * right_value))

    def reconstruct(data):
        num = sp.Matrix(
            3, 3, lambda i, j: sp.interpolate([(a, V[i, j]) for a, V in data[:3]], k)
        )
        assert num.subs(k, 5) == data[3][1]
        return (num / (k - origin)).applyfunc(sp.factor)

    return reconstruct(left), reconstruct(right)


def check_frame(ring, t, z, poles):
    lam, k = sp.symbols("lambda k")
    left, right = exterior_matrices(k, ring)
    origins = [sp.Rational(str(value)) for value in ring.origins]
    raw_det_factor = (
        2 * prod(k - origin for origin in origins[:3]) / (k - origins[3]) ** 2
    )
    assert sp.factor(left.det() - raw_det_factor) == 0
    assert sp.factor(right.det() - raw_det_factor) == 0
    assert all(q * q - t == 2 * (origin - z) * q for q, origin in zip(poles, origins))
    c1, c2, c3 = [sp.Rational(str(value)) for value in ring.polarizations]
    a, b, c, d = poles
    rows = sp.Matrix(
        [
            [-c1 * (d - a) / (c - a), 1 / (b - a), 0],
            [0, c2 * (t / d + b) / (a - b), (d - b) / (c - b)],
            [-(t / d + c) / (a - c), 0, c3 / (b - c)],
        ]
    )
    seed = sp.diag(
        (a - lam) * (c - lam) / ((d - lam) * (t / d + lam)),
        -(a - lam) * (b - lam) / (t / d + lam),
        -(b - lam) * (c - lam) / (d - lam),
    )
    change = sp.Matrix(3, 3, lambda i, j: sp.Rational(str(ring.basis[i, j])))
    raw = (change.T * dressed_frame(seed, lam, poles[:3], rows, t) * change).applyfunc(
        sp.cancel
    )
    projected = z + (lam**2 - t) / (2 * lam)
    can = (raw * left.inv().applyfunc(sp.factor).subs(k, projected)).applyfunc(
        sp.cancel
    )
    assert sp.factor(can.det() - lam) == 0
    assert can.subs(lam, 0).rank() == 2
    assert can.applyfunc(lambda e: sp.limit(e / lam, lam, sp.oo)) == sp.diag(0, 0, 1)
    physical_poles = sp.prod(lam + t / p for p in poles[1:])
    assert all(sp.cancel(entry * physical_poles).is_polynomial(lam) for entry in can)
    for p in poles[1:]:
        residue = (can * (lam + t / p)).applyfunc(sp.cancel).subs(lam, -t / p)
        assert residue.rank() == 1
    for q in (a, -t / a):
        assert can.subs(lam, q).det() == q
    bilinear = (raw.subs(lam, -t / lam).T * raw.subs(lam, 0).inv() * raw).applyfunc(
        sp.cancel
    )
    exterior = (right.T * sp.diag(-1, 1, -1) * left).subs(k, projected)
    assert (bilinear - exterior).applyfunc(sp.cancel) == sp.zeros(3)


def main():
    q = sp.Rational
    check_frame(
        TWO_SPINS,
        q(41330471, 9605960100),
        q(3995173, 17249760),
        [q(161, 49005), q(637, 98010), q(64883, 4312440), q(14651, 49005)],
    )
    check_frame(
        ONE_SPIN, q(35, 324), q(-11, 288), [q(1, 9), q(5, 18), q(35, 72), q(7, 9)]
    )
    print(
        "PASS: doubly and singly spinning ring gauges, both infinities, pairing, physical poles and phantom"
    )


if __name__ == "__main__":
    main()
