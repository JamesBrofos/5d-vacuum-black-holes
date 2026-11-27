"""Finite-endpoint residues for the black lens, in units 8M/(3π) = 1.

Run with ``uv run python scripts/residues.py``. See notes/residues.md.
"""

import sympy as sp

from lens_system import (
    balance,
    denominator,
    f0,
    f1,
    horizon_rod_length,
    j1,
    j2,
    lam_d,
    moduli_equations,
    n,
    w1,
    w2,
)


def horizon_numerator(q: sp.Expr, h: sp.Expr, d: sp.Expr) -> sp.Expr:
    """Return G(q), where q measures distance from the upper horizon endpoint in 2k."""
    delta = w1 - n * w2
    b = f0 + f1 * delta
    k = w2 * (1 - w1 * j1) - f0 - w1 * f1
    return (
        (q + d) * (1 - w1 * (w1 - n * f0 + (q + d) * delta))
        - (b + q * w2)
        * (k + h * w2 + w1 * (2 * n * d + n**2 * f1 - w1 * j2) + q * (n * w1 - w2))
    )


def finite_axis_numerator(x: sp.Expr, h: sp.Expr, d: sp.Expr) -> sp.Expr:
    """Return V(x) directly from the finite rod transfer at x=h or x=h+d."""
    p = j2 + n * j1
    return (
        x * (x + w2 * p)
        + (w2 - f0) * p
        + ((n**2 - 1) * f1 - j1 * w2 - j2 * w1 + n * (h + 2 * d - x)) * (w1 * p + n * x)
    )


def residues() -> dict[str, sp.Expr]:
    """Return the six reduced residues in (19)–(20), in units 8M/(3π)=1."""
    h, d = horizon_rod_length(), lam_d
    p = j2 + n * j1
    a = (d + n * f1) * (1 - w2 * j2 + d) + f1 * w1 * j2
    return {
        "L+": -(h * (1 - w1 * j1) + j2 * f0 + f1 * (w1 * p - n)) / (2 * h * (h + d)),
        "H-": -horizon_numerator(h, h, d) / (2 * h * (h + d)),
        "H+": horizon_numerator(0, h, d) / (2 * h * d),
        "D-": denominator() / (2 * h * d),
        "D+": -(balance() + a) / (2 * d * (h + d)),
        "R-": a / (2 * d * (h + d)),
    }


def matrix_residues(
    h: sp.Expr, d: sp.Expr, *, printed_2021_order: bool = False
) -> dict[str, sp.Expr]:
    """Take residues of (10)–(11), independently of the reduced scalar formulas.

    The default uses the transition from continuity, 2020 (106). The alternate
    order reproduces the discrepancy in 2021 (12) at a known static solution.
    """
    identity = sp.eye(3)
    bases = [
        identity,
        sp.Matrix([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -n, 1]]),
        sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
    ]
    rows = [basis.inv()[2, :] for basis in bases]
    endpoints = [0, h, h + d]
    potentials = [
        ((w2 - f0, -w2 * j1 - f1), (0, 0)),
        ((j1, j2), (0, 0)),
        ((f0, f1), (n * f0 - w1, w1 * j2 - n * (d + n * f1))),
    ]
    infinity_matrix = sp.diag(-1, 1, -1)
    entries = [
        ("L+", 0, 0), ("H-", 1, 0), ("H+", 1, 1),
        ("D-", 2, 1), ("D+", 2, 2), ("R-", 3, 2),
    ]
    result = {}
    for endpoint, x in enumerate(endpoints):
        forward = []
        backward = []
        for j, (a, b) in enumerate(potentials):
            y = x - endpoints[j]
            left_block = bases[j] * sp.Matrix([*a, 1 + y]) * rows[j]
            right_block = bases[j + 1] * sp.Matrix([*b, 1 + y]) * rows[j + 1]
            if printed_2021_order:
                forward.append((left_block - identity) * (right_block - y * identity))
                backward.append((right_block - identity) * (left_block - y * identity))
            else:
                forward.append((left_block - y * identity) * (right_block - identity))
                backward.append((right_block - y * identity) * (left_block - identity))
        other_factors = sp.prod(x - z for i, z in enumerate(endpoints) if i != endpoint)
        for label, rod, pole in entries:
            if pole != endpoint:
                continue
            left, right = rows[rod], rows[rod]
            for transfer in reversed(backward[:rod]):
                left = (left * transfer).applyfunc(sp.factor_terms)
            for transfer in forward[rod:]:
                right = (right * transfer).applyfunc(sp.factor_terms)
            result[label] = -(left * infinity_matrix * right.T)[0] / (2 * other_factors)
    return result


def assert_equal(actual: sp.Expr, expected: sp.Expr) -> None:
    """Check equality in the rational function field, including constant cases."""
    difference = sp.cancel(actual - expected)
    assert difference == 0, difference


def check_transfers() -> None:
    h, d = sp.Symbol("h", real=True), lam_d
    matrix = matrix_residues(h, d)
    assert_equal(2 * h * d * matrix["D-"], finite_axis_numerator(h, h, d))
    assert_equal(-2 * d * (h + d) * matrix["D+"], finite_axis_numerator(h + d, h, d))
    assert_equal(-2 * h * (h + d) * matrix["H-"], horizon_numerator(h, h, d))
    assert_equal(2 * h * d * matrix["H+"], horizon_numerator(0, h, d))

    length = horizon_rod_length()
    for label, reduced in residues().items():
        assert_equal(matrix[label].subs(h, length), reduced)
    assert_equal((2 * h * d * matrix["D-"]).subs(h, length), denominator())
    assert_equal((-2 * d * (h + d) * (matrix["D+"] + matrix["R-"])).subs(h, length), balance())
    print("Six matrix residues and the general D and C polynomial identities agree exactly.")

    static = {n: 1, d: 1, f1: -sp.Rational(1, 3), f0: 0, j1: 0, j2: 0, w1: 0, w2: 0}
    literal = matrix_residues(1, 1, printed_2021_order=True)
    assert_equal(literal["D-"].subs(static), 0)
    assert_equal(denominator().subs(static), 3)
    assert_equal(matrix["D-"].subs(h, 1).subs(static), sp.Rational(3, 2))
    print("At n=1, t=2 the transfer order in 2021 (12) gives 0 and continuity gives 3/2.")


def check_printed_axis_residues() -> None:
    r = residues()
    t, v = sp.symbols("t v", real=True)
    d = lam_d
    static = {j1: 0, j2: 0, w1: 0, w2: 0, f0: 0, f1: -n / (t**2 - n**2),
              d: (t + n**2) / (t**2 - n**2)}
    assert_equal(r["D+"].subs(static), -(t + 1) / 2)  # (46)
    assert_equal(r["D-"].subs(static), (t + n**2) / 2)
    assert_equal(r["R-"].subs(static), t / (2 * (t + n**2)))

    # Equations (53)–(60), keeping d independent until square roots cancel.
    u = -v / sp.sqrt(1 + d)
    first_spin = {
        j1: -(1 + d) * u, j2: 0, w1: (n * f1 - 1) * u,
        w2: f1 * u, f0: f1 * u,
    }
    printed_d = ((1 - u**2 * (1 + d))**2 - n**2) * (1 - n * f1) + n**2 * (1 + d)
    assert_equal(denominator().subs(first_spin, simultaneous=True) - printed_d, n**2 * d)
    f1_value = -n * d / (t + n**2)
    d_value = (t + n**2) * (1 - v**2)**2 / (t**2 - n**2 * (1 - v**2)**2)
    expected = {
        "D-": (t + n**2) / (2 * horizon_rod_length()),
        "D+": -(t / (1 - v**2) + 1) / 2,
        "R-": t * (1 + d) / (2 * (t + n**2) * (horizon_rod_length() + d)),
    }
    for label, printed in expected.items():  # (62)
        difference = (r[label] - printed).subs(first_spin, simultaneous=True)
        difference = sp.cancel(difference.subs(f1, f1_value))
        assert_equal(difference.subs(d, d_value), 0)
    assert_equal(r["R-"].subs({j2: 0, f1: -d / n}), 0)  # footnote before (55)

    # On j2=-n j1 the definition of P in (68) suffices for (81).
    p = 1 + 2 * n**2 * d + (n**2 - 1) * (n * f1 + w1 * j1)
    other_spin = r["D+"].subs(j2, -n * j1)
    assert_equal(-2 * d * other_spin, p - (n**2 - 1) * d)
    t_value = n * d / (p - n**2 * d)  # (74)
    assert_equal(other_spin, -(n + t_value) / (2 * t_value))
    print("Static (46), singly spinning (62), (81), and the discarded zero residue agree exactly.")


def check_black_ring() -> None:
    # Equations (60), (64) with n=0, parameterized by the signed w=ω₁.
    w = sp.Symbol("w", real=True, nonzero=True)
    h = (1 - w**2) / (2 - w**2)
    point = {
        n: 0, lam_d: (1 - w**2)**2 / (w**2 * (2 - w**2)),
        w1: w, j1: 1 / (w * (2 - w**2)), j2: 0, w2: 0, f0: 0, f1: 0,
    }
    for equation in [*moduli_equations(), balance()]:
        assert_equal(equation.subs(point), 0)
    assert_equal(horizon_rod_length().subs(point), h)
    expected = {
        "L+": -(1 - 2 * h) / (2 * (1 - h)), "H-": -h / (2 * (1 - h)),
        "H+": sp.Rational(1, 2), "D-": (1 - 2 * h) / (2 * h),
        "D+": -(1 - h) / (2 * h), "R-": (1 - h) / (2 * h),
    }
    rational_values = [-sp.Rational(1, 8), -sp.Rational(3, 8), sp.Rational(1, 2),
                       sp.Rational(1, 6), -sp.Rational(2, 3), sp.Rational(2, 3)]
    reduced = residues()
    for (label, ring_residue), value in zip(expected.items(), rational_values, strict=True):
        assert_equal(reduced[label].subs(point), ring_residue)
        assert_equal(ring_residue.subs(w, sp.Rational(1, 2)), value)
    print("Balanced n=0 black rings satisfy all four equations, C=0, and the six residue formulas.")


def check_myers_perry_residues() -> None:
    # Test the leading coefficients conditional on the expansions of §3.4.
    # Leave the bounded correction coefficients a,b free in each limit.
    q, h, eps, a, b = sp.symbols("q h eps a b", real=True)
    d = lam_d
    den = 1 - w1**2 * w2**2
    mp_h = (1 - w1**2) * (1 - w2**2) / den
    mp = {j1: w1 * (1 - w2**2) / den, j2: w2 * (1 - w1**2) / den, h: mp_h}
    g = horizon_numerator(q, h, d)

    large_n = {n: 1 / eps, f0: a * eps, f1: -d * eps + b * eps**2}
    polynomial = sp.Poly(sp.expand(g.subs(large_n, simultaneous=True)), eps)
    leading = polynomial.nth(0)
    assert_equal(leading.subs(q, h).subs(mp), mp_h * (mp_h + d) * (1 - w1**2))
    assert_equal(leading.subs(q, 0).subs(mp), mp_h * d * (1 - w2**2))

    short_rod = {f0: w2 * d + a * d**2, f1: b * d**2}
    short_minus = g.subs(q, h).subs(short_rod)
    short_plus = sp.Poly(g.subs(q, 0).subs(short_rod), d)
    assert_equal(short_minus.subs(d, 0).subs(mp), mp_h**2 * (1 - w1**2))
    assert_equal(short_plus.nth(0), 0)
    assert_equal(short_plus.nth(1).subs(mp), mp_h * (1 - w2**2))
    print("Both Myers–Perry limits give the exact leading horizon coefficients (86).")


if __name__ == "__main__":
    check_transfers()
    check_printed_axis_residues()
    check_black_ring()
    check_myers_perry_residues()
