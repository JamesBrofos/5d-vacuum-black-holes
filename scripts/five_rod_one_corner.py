"""Exact n=3 static boundary data with B_DE=0, B_ER>0 and all open-rod signs."""

from math import comb

import sympy as sp

from five_rod_system import five


def check():
    x, d, t = sp.symbols("x d t")
    rational = sp.Rational
    zero = rational(0)
    e = rational(1, 8)
    offshell = five(3, d, e, zero, zero, zero, zero, zero, x, zero, t)
    # Reproduce the elimination in Q[x,d,t]. Clearing denominators is used
    # only to obtain a seed. All of the original fractions are checked below.
    equations = [
        sp.cancel(v).as_numer_denom()[0]
        for v in [*offshell.lower_gauges(), offshell.balance()[0]]
        if v != 0
    ]
    polys = [p.as_expr() for p in sp.groebner(equations, x, d, t, order="grevlex").fglm("lex").polys]
    polynomial = next(q for q, m in sp.factor_list(polys[-1])[1] if sp.degree(q, t) == 8)
    p = sp.Poly(polynomial, t)
    assert p.is_irreducible
    field = sp.QQ.alg_field_from_poly(p, alias="theta")
    term = field.unit

    def image(expr):
        value = field.zero
        for c in sp.Poly(expr, t).all_coeffs():
            value = value * term + field.convert(c)
        return value

    f, length = [
        image(sp.rem(-row.subs(var, 0) / row.coeff(var), polynomial, t))
        for row, var in zip(polys[:2], (x, d))
    ]
    theta = 8 * term
    assert (
        225 * theta**8
        + 1140 * theta**7
        + 2124 * theta**6
        + 2196 * theta**5
        + 454 * theta**4
        - 4 * theta**3
        - 52 * theta**2
        - 4 * theta
        + 1
    ) == field.zero
    assert f == -(21 * theta**4 + 38 * theta**3 + 44 * theta**2 + 2 * theta - 1) / (
        48 * theta**2 * (theta - 2)
    )
    assert length == (15 * theta**4 + 30 * theta**3 + 42 * theta**2 + 2 * theta - 1) / (
        16 * theta**2 * (theta - 2)
    )
    # Isolate the chosen real embedding and use exact rational Horner bounds.
    coarse = (rational(14, 1000), rational(15, 1000))
    assert p.count_roots(*coarse) == 1
    narrow = next(
        interval
        for interval, mult in p.intervals(eps=rational(1, 10**25))
        if coarse[0] < interval[0] < interval[1] < coarse[1]
    )

    def bounds(value):
        lo = hi = sp.S.Zero
        for c in field.convert(value).to_list():
            rr = sp.Rational(c.numerator, c.denominator)
            products = [a * b for a in (lo, hi) for b in narrow]
            lo, hi = min(products) + rr, max(products) + rr
        return lo, hi

    def positive(v):
        return bounds(v)[0] > 0

    z = field.zero
    system = five(3, length, field.convert(e), z, z, z, z, z, f, z, term)
    assert positive(length)
    assert all(v == z for v in system.symmetry())
    assert all(v == z for v in system.lower_gauges())
    r = system.endpoint_residues()
    assert all(positive(sign * q) for sign, q in zip((-1, -1, 1, 1, -1, 1, -1, 1), r))
    first, second = system.balance()
    assert first == z and positive(second - 3) and positive(4 - second)

    # Numerator after clearing all four poles, homogenized onto an interval.
    # The affine factors have endpoint values start[j],end[j]. On a half-line
    # use y=Z +/- s/(1-s) and remove the positive powers of 1-s.
    spectral = system.diagonal_spectral_residues()
    endpoints = system.z
    for i, row in enumerate(spectral):
        start = [(endpoints[i - 1] if i else endpoints[0]) - v for v in endpoints]
        end = (
            [field.convert(-1 if i == 0 else 1)] * 4
            if i in (0, 4)
            else [endpoints[i] - v for v in endpoints]
        )
        coefficients = [field.zero] * 4
        for j, residue in enumerate(row):
            factors = [residue]
            for k in range(4):
                if j != k:
                    factors = [
                        a + b
                        for a, b in zip(
                            [c * start[k] for c in factors] + [z], [z] + [c * end[k] for c in factors]
                        )
                    ]
            coefficients = [a + b for a, b in zip(coefficients, factors)]
        sign = (-1) ** (4 - i) * (-1 if i == 1 else 1)
        assert all(positive(sign * c / comb(3, j)) for j, c in enumerate(coefficients))
    print("Exact n=3 static data with all 12 symmetry and 6 gauge equations, eight endpoint signs,")
    print("strict determinant signs on all five open rods, B_DE = 0, and 3 < B_ER < 4.")
    print(
        "For display only: f1^E, lambda_D, f1^D, B_ER =",
        *(float(bounds(q)[0]) for q in (term, length, f, second)),
    )


if __name__ == "__main__":
    check()
