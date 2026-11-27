"""Exact checks of the three exceptional n=1 fibers in notes/n1-exceptional.md."""

import sympy as sp

from lens_system import (
    balance, denominator, f0, f1, horizon_rod_length, j1, j2, lam_d,
    moduli_equations, n, w1, w2,
)
from residues import residues


def check_identities():
    a, b, s, w = sp.symbols("a b s w")
    d, f, A = lam_d, w - a, 1 - s
    u = f + s * a
    S, R = j1 + j2, 1 + j2 * (a - b)
    h = R - w * S
    algebra = {n: 1, f0: f, f1: -s * d, w1: w, w2: f + b}
    B = A * (1 + d) - (u + A * b) * j2
    equation = moduli_equations()[0].subs(algebra)
    assert sp.cancel((2 * (h + d) * residues()["R-"].subs(algebra)) - B) == 0
    assert sp.expand(a * B - A * S + j2 - s * S + u * R + equation) == 0
    assert sp.expand(B * (1 - w * a) - A * (h + d) - w * (A * S - j2 - a * B)) == 0


def check_t_zero():
    w, tau, B = sp.symbols("w tau B", nonzero=True)
    q = tau * w**2
    x = 1 + (q - w**2) / B
    f, h, d = w - 1 / w, tau * (1 - w**2), (q - 1) * (1 + x)
    physical = {
        n: 1, w1: w, w2: f + x / w, f0: f, f1: -d, lam_d: d,
        j1: tau * w + B / w, j2: -B / w,
    }
    for e in moduli_equations():
        assert sp.cancel(e.subs(physical)) == 0
    expressions = [
        (denominator(), tau * d), (horizon_rod_length(), h),
        (-2 * h * (h + d) * residues()["L+"], (1 - q) * (h + d + h * B / q)),
        (balance(), d * (h + 1 - q - B + 2 * d)),
    ]
    for e, value in expressions:
        assert sp.cancel(e.subs(physical) - value) == 0


def check_r_zero():
    a, f = sp.symbols("a f")
    d, w = lam_d, a + f
    divisor = f - a * (f**2 + d)
    equation = d * (f**2 + d - f * w**2 * a) - f * (1 - a * w * d) * divisor
    x = d / divisor
    physical = {
        n: 1, w1: w, w2: f + a + 1 / x, f0: f, f1: 0, j2: x, j1: a * (d - w * x),
    }
    h = horizon_rod_length()
    eqs = [*moduli_equations(), balance() - denominator() - d * (h + 1 - w1 * j1 + d)]
    for e in eqs:
        num, _ = sp.cancel(e.subs(physical)).as_numer_denom()
        assert sp.rem(num, equation, d) == 0

    rational = {a: sp.Rational(8, 17), f: -sp.Rational(1, 8), d: sp.Rational(289, 1984)}
    assert equation.subs(rational) == 0
    assert h.subs(physical).subs(rational) == sp.Rational(2585, 13888)
    assert balance().subs(physical).subs(rational) == sp.Rational(1511181, 1860496)
    values = [r.subs(physical).subs(rational) for r in residues().values()]
    assert [sp.sign(r) for r in values] == [-1, -1, 1, 1, -1, 1]


def check_a_zero():
    s, tau, w = sp.symbols("s tau w")
    F = 1 + (1 - 2 * s) * tau
    y = (1 - s * tau) / (tau * F)
    d = (1 - s) / ((1 - 2 * s) * F)
    b = w * (1 + (1 - s) * tau) / (1 - s * tau * y)
    h = tau * (s - y)
    physical = {
        n: 1, w1: w, w2: w + b, f0: w, f1: -s * d, lam_d: d,
        j1: s * tau * w, j2: (1 - s) * tau * w,
    }
    signed_left = h * (1 - w1 * j1) + j2 * f0 + f1 * (w1 * (j1 + j2) - 1)
    expressions = [
        *((e, 0) for e in moduli_equations()),
        (denominator(), tau * d), (horizon_rod_length(), h),
        (signed_left, s * tau * (1 - s)**2 / (1 - 2 * s)),
        (s * balance(), d * (h + d) * (s**2 - s + 1)),
    ]
    for e, value in expressions:
        num, _ = sp.cancel(e.subs(physical) - value).as_numer_denom()
        assert sp.cancel(sp.rem(num, w**2 - y, w)) == 0


def check_ring():
    point = {
        n: 0, lam_d: sp.Rational(9, 7), w1: sp.Rational(1, 2), j1: sp.Rational(8, 7),
        w2: 0, j2: 0, f0: 0, f1: 0,
    }
    assert all(e.subs(point) == 0 for e in [*moduli_equations(), balance()])
    assert horizon_rod_length().subs(point) > 0
    assert [sp.sign(r.subs(point)) for r in residues().values()] == [-1, -1, 1, 1, -1, 1]


if __name__ == "__main__":
    check_identities()
    check_t_zero()
    check_r_zero()
    check_a_zero()
    check_ring()
    print("All three exceptional reconstructions, balance identities and ring control agree.")
