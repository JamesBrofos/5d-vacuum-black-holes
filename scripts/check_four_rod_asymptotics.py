"""Recover (25) before substituting the asymptotic moduli in the four-rod matrices."""

import sympy as sp

import independent_reduction_check as reference


def rod_coefficient(basis, lower, upper, potentials, k):
    """k^(-1) coefficient of X(lower,k) X(upper,k)^(-1), by (146)–(147)."""
    def block(z, jump):
        return sp.Matrix([[-1, 0, jump[0]], [0, -1, jump[1]], [0, 0, 2 * (k - z)]])

    core = sp.zeros(3)
    core[:, 2] = sp.Matrix([-potentials[0] / 2, -potentials[1] / 2, upper - lower])
    quotient = block(lower, (0, 0)) * block(upper, potentials).inv()
    assert ((k - upper) * (quotient - sp.eye(3)) - core).applyfunc(sp.cancel).is_zero_matrix
    return basis * core * basis.inv()


def main():
    n, d, h = reference.n, reference.lam_d, reference.lam_h
    j1, j2, w1, w2 = reference.j1, reference.j2, reference.w1, reference.w2
    f0, f1, k = reference.f0, reference.f1, reference.k
    chi1, chi2 = sp.symbols("chi1 chi2")
    horizon_basis = sp.Matrix([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]])
    disc_basis = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -n, 1]])
    horizon = rod_coefficient(horizon_basis, 0, h / 2, (chi1, chi2), k)
    disc = rod_coefficient(disc_basis, h / 2, (h + d) / 2, (f0, f1), k)
    S = horizon + disc
    # In mass units 8M/(3π)=1, (207) gives 2 S00=1 and -2 Si0=ji.
    assert sp.expand(2*S[0, 0] - (h + w1*chi1 + w2*chi2)) == 0
    assert -2*S[1, 0] == chi1 and -2*S[2, 0] == chi2
    subs = {h: 1-w1*j1-w2*j2, chi1: j1, chi2: j2}
    left = (2*S[0, 2], 2*S[1, 2])      # (214)
    right = (-2*S[0, 1], -2*S[2, 1])   # (207), (212)
    expected = (w2-f0, -w2*j1-f1, -w1+n*f0, w1*j2-n*(d+n*f1))
    actual = tuple(sp.expand(item.subs(subs)) for item in (*left, *right))
    assert all(sp.expand(a-b) == 0 for a, b in zip(actual, expected, strict=True))
    # Independent controls: the static witness and the balanced ring in the reference script.
    for point, target in ((reference.STATIC, (0, sp.Rational(1, 3), 0, -sp.Rational(2, 3))),
                          (reference.RING, (0, 0, -sp.Rational(1, 2), 0))):
        assert tuple(value.subs(point) for value in actual) == target
    print("The two rod factors reproduce the mass, both twists and all four constants of (25).")
    print("The static n=1 witness and the n=0 balanced ring reproduce their asymptotic constants.")


if __name__ == "__main__":
    main()
