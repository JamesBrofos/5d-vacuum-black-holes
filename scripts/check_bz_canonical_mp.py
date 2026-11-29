"""Exact all-parameter Myers–Perry left normalization in horizon half-length units."""

from itertools import combinations

import sympy as sp
from flint import fmpq_mpoly_ctx

from check_bz_frames import prolate_rod_limits, zero


def main():
    r, s, x, y, lam, k = sp.symbols("r s x y lambda k")
    t = (x**2 - 1) * (1 - y**2)
    pa, pb, qa, qb = (
        (x - 1) * (1 - y),
        (x + 1) * (1 - y),
        -(x + 1) * (1 + y),
        -(x - 1) * (1 + y),
    )
    delta = 1 - r * r * s * s
    w = (x - 1) * delta + 2 + r * r * (1 - y) + s * s * (1 + y)
    v = sp.Matrix([[r, -s], [0, -(x + 1)], [x + 1, 0]])
    j = sp.Matrix(
        [
            [(x + 1 + s * s * (1 + y)) * (x + y), -r * s * (x * x - y * y)],
            [-r * s * (x * x - y * y), (x + 1 + r * r * (1 - y)) * (x - y)],
        ]
    )
    rows = sp.Matrix([[r * (1 - y), 0, 1], [s * (1 + y), 1, 0]])
    basis = sp.Matrix([[-1, 2 * s, 2 * r], [0, 1, -r * s], [0, -r * s, 1]])
    # The omitted left/right factors diag(1,c,c), c²=1/delta, give a
    # constant similarity on the canonically normalized frame.
    products = 2 * v * j * sp.diag(lam - qb, lam - pa) * rows
    products += (lam - pa) * (lam - qb) * (x + 1) * w * sp.eye(3)
    raw = (
        basis.T
        * products
        * sp.diag(1, lam - qa, pb - lam)
        * basis
        / ((x + 1) * w * (pb - lam) * (lam - qb))
    )
    H = 1 + 2 * r * r + r * r * s * s
    f = (k * delta + H) / ((k - 1) * delta)
    b = -4 * r * (1 + r * r) * (1 + s * s) / ((k - 1) * delta)
    left = sp.Matrix(
        [
            [f, 0, b],
            [-2 * s * f, 2 * (k + 1) * delta, -2 * s * b],
            [r / (k - 1), 0, (k * delta - H) / (k - 1)],
        ]
    )

    def exterior(side):
        frame = raw.subs({y: side, lam: 2 * (k - x * side)}).applyfunc(sp.factor)
        normalize = (
            sp.diag(-1, -1, 1 / (2 * (k + x)))
            if side == -1
            else sp.diag(-1, 1 / (2 * (k - x)), -1)
        )
        return (normalize * frame).applyfunc(
            lambda e: sp.factor(sp.limit(sp.cancel(e), x, sp.oo))
        )

    zero(left - exterior(-1))
    right = exterior(1)
    assert sp.factor(left.det() / delta**2 - 2 * (k + 1) ** 2 / (k - 1)) == 0
    projected = x * y + (lam**2 - t) / (2 * lam)
    denominator = (lam - qa) * (lam - qb) * w * delta**2
    can = (raw * left.inv().applyfunc(sp.factor).subs(k, projected)).applyfunc(
        sp.cancel
    )
    numer = (can * denominator).applyfunc(sp.cancel)
    gens = (r, s, x, y, lam)
    ctx = fmpq_mpoly_ctx.get([str(name) for name in gens])

    def exact_poly(expression):
        return ctx.from_dict(
            {
                key: int(value)
                for key, value in sp.Poly(expression, *gens, domain=sp.ZZ).terms()
            }
        )

    # A polynomial determinant identity verifies det(can)=lambda with all four
    # physical variables, and lambda, still indeterminate.
    a, b, c, d, e, f, g, h, i = [exact_poly(entry) for entry in numer]
    assert (
        a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
        == exact_poly(lam) * exact_poly(denominator) ** 3
    )
    for row in range(3):
        for col in range(3):
            leader = sp.Poly(numer[row, col], lam).nth(3)
            assert (
                sp.cancel(leader - (w * delta**2 if (row, col) == (2, 2) else 0)) == 0
            )
            assert sp.degree(numer[row, col], lam) <= 3
    for pole in [qa, qb]:
        value = [exact_poly(entry.subs(lam, pole)) for entry in numer]
        for a, b in combinations(range(3), 2):
            for c, d in combinations(range(3), 2):
                assert (
                    value[3 * a + c] * value[3 * b + d]
                    == value[3 * a + d] * value[3 * b + c]
                )
    prolate_rod_limits(can, x, y, lam)
    # The bilinear is constant on the physical cover. Evaluate both sheets
    # at x=3,y=0, still with arbitrary spin parameters and arbitrary spectrum.
    raw_test = raw.subs({x: 3, y: 0}).applyfunc(sp.cancel)
    pairing = raw_test.subs(lam, -8 / lam).T * raw_test.subs(lam, 0).inv() * raw_test
    metric_sign = sp.diag(-1, 1 / delta, -1 / delta)
    zero(pairing - (right.T * metric_sign * left).subs(k, (lam**2 - 8) / (2 * lam)))
    print(
        "PASS: all-parameter Myers–Perry gauges, determinant, spectral poles, all rod matches, infinity pairing"
    )


if __name__ == "__main__":
    main()
