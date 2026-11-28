"""Joint corner identity for n=1, j2=0 and a full-signature off-shell test."""

import sympy as sp

from five_rod_system import five


def check():
    d, e, j, w, v, f, x, g, t = sp.symbols("d e j w v f x g t")
    h = 1 - j * w
    X = d + x
    sys = five(1, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    inner, outer = sys.balance()
    N = (
        X * (X + t) * ((d + 2 * e + 1) * t - e * (4 * d + 2 * e + 2 * h + 1))
        + e * X * ((d + h) * (3 * d + h) + e * (3 * d + 2 * h))
        + t * ((d + e) * (d + h) * (d + 2 * e + h) - e**2)
    )
    lhs = 2 * d * e * (d + h) * X * inner + 2 * e * (d + e) * (d + e + h) * (X + t) * outer
    assert sp.cancel(lhs - N) == 0
    # The two time Ernst potentials enter the gaps only in K=j(f+g-h*v).
    b1, b2 = inner, outer
    for b, coef in [(b1, -(X + t) / (2 * d * e * (d + h))), (b2, X / (2 * e * (d + e) * (d + e + h)))]:
        assert sp.cancel(b - b.subs({f: 0, g: 0, v: 0}) - coef * j * (f + g - h * v)) == 0

    # This point deliberately fails spectral symmetry. The signature alone
    # does not control the sign of the other gap on the outer balance equation.
    R = sp.Rational
    sys = five(1, R(1), R(1), R(1), R(0), R(1, 4), R(-1, 4), R(-3, 4), R(1, 2), R(109, 24), R(1, 4))
    assert list(sys.balance()) == [R(-1, 84), 0]
    assert list(sys.endpoint_residues()) == [
        -R(1, 154),
        -R(267325, 66528),
        R(20255, 3456),
        R(2, 9),
        -R(103, 168),
        R(5, 8),
        -R(51, 88),
        R(51, 88),
    ]
    assert sys.symmetry()[0] == R(1455, 154)
    s = sp.symbols("s")
    poles = sys.z
    for i, res in enumerate(sys.diagonal_spectral_residues()):
        left = (poles[i - 1] if i else poles[0]) - poles
        right = [R(-1 if i == 0 else 1)] * 4 if i in (0, 4) else poles[i] - poles
        numerator = sum(
            r * sp.prod(a * (1 - s) + b * s for k, (a, b) in enumerate(zip(left, right)) if k != j)
            for j, r in enumerate(res)
        )
        poly = sp.Poly(numerator, s)
        assert poly.count_roots(0, 1) == 0
        assert poly.eval(R(1, 2)) * (-1) ** (4 - i) * (-1 if i == 1 else 1) > 0
    print("Joint n=1, j2=0 identity and coefficients of K hold identically.")
    print("All determinant signs and B_ER=0 alone allow B_DE=-1/84; spectral symmetry fails.")


if __name__ == "__main__":
    check()
