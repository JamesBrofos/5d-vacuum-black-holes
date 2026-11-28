"""Exact limiting corner residues for four fixed-spin, fixed-survivor-length paths.

The input is a first-order perturbation of each four-rod control. The twelve
skew residues are regular in the external data and the rescaled collapsing
jump, by the separated finite-rod factorization (2020, 143–147).
"""

import sympy as sp

from five_rod_system import five


Q = sp.Rational
z = sp.Symbol("z")
w, v, f, g, a, b = variables = sp.symbols("w v f g a b")


def taylor(expr, degree=0):
    """Constant or linear coefficient at zero, including removable singularities."""
    num, den = sp.fraction(sp.together(expr))
    order = 0
    while den.subs(z, 0) == 0:
        den = sp.cancel(den / z)
        coeff = sp.diff(num, z, order).subs(z, 0)
        assert sp.expand(coeff) == 0
        order += 1
    den0 = den.subs(z, 0)
    value = sp.diff(num, z, order).subs(z, 0) / (sp.factorial(order) * den0)
    if degree == 0:
        return sp.factor(value)
    assert degree == 1
    num1 = sp.diff(num, z, order + 1).subs(z, 0) / sp.factorial(order + 1)
    return sp.factor((num1 - value * sp.diff(den, z).subs(z, 0)) / den0)


def control(ring, inner):
    m, length, j, w0, g0 = (
        (0, Q(9, 7), Q(8, 7), Q(1, 2), Q(0))
        if ring else (1, Q(1), Q(0), Q(0), -Q(1, 3))
    )
    survivor = (z * f, g0 + z * g)
    collapsing = (z * a, z * b)
    lengths = (z, length) if inner else (length, z)
    jumps = (*collapsing, *survivor) if inner else (*survivor, *collapsing)
    return five(m + int(inner), *lengths, j, Q(0), w0 + z * w, z * v, *jumps)


def outer(ring):
    model = control(ring, False)
    skew = model.symmetry()
    assert all(taylor(x) == 0 for x in skew)
    eqs = [taylor(x, 1) for x in skew]
    basis = sp.groebner(eqs, *variables, domain=sp.QQ)
    reference = (
        [w + Q(7, 64), v, f - Q(7, 64), g + Q(1, 2), a + Q(7, 64), b - Q(1, 2)]
        if ring else [w, v, f, 9 * g + 5 * b + 4, a, 7 * b**2 + 4 * b - 2]
    )
    assert basis == sp.groebner(reference, *variables, domain=sp.QQ)
    limits = [basis.reduce(taylor(entry))[1] for entry in model.endpoint_residues()]
    expected = (
        [-Q(1, 8), -Q(3, 8), Q(1, 2), Q(1, 6), -Q(1, 3), Q(4, 3), -Q(4, 3), Q(1, 3)]
        if ring else [-Q(1, 3), -Q(1, 2), Q(1, 2), Q(3, 2), -3*b/2, (7*b+4)/6,
                      -(7*b+11)/6, (1-b)/3]
    )
    assert all(sp.expand(x - y) == 0 for x, y in zip(limits, expected))
    if ring:
        assert relative(limits) == (-Q(3, 5), Q(3, 5))
    else:
        positive = (-2 + 3 * sp.sqrt(2)) / 7
        values = [sp.sympify(x).subs(b, positive) for x in limits]
        assert 0 < positive < 1 and all(x.is_positive for x in [-values[4], values[5], -values[6], values[7]])
        assert all((x - y).simplify() == 0 for x, y in zip(
            relative(limits), ((2*b-4)/(16*b+4), (9*b+9)/(5*b+13))))
    print("shrink E to", "ring" if ring else "static lens", "corner residues:", limits[4:])


def relative(r):
    return tuple(sp.factor(-(r[k] + r[k+1]) / (-r[k] + r[k+1])) for k in (4, 6))


def inner(ring):
    model = control(ring, True)
    # At D collapse the first corner has a pole of order one in the rod length.
    r = model.endpoint_residues()
    scaled = [taylor(z*r[i]) for i in (3, 4, 5)]
    outer_pair = [taylor(r[i]) for i in (6, 7)]
    magnitude = Q(3, 2) if ring else Q(1, 6)
    assert scaled == [magnitude, -magnitude, 0]
    assert outer_pair == ([-Q(2, 3), Q(2, 3)] if ring else [-Q(3, 2), Q(1, 3)])
    print("shrink D to", "ring" if ring else "static lens", "scaled residues:", scaled,
          "outer pair:", outer_pair)


if __name__ == "__main__":
    for is_ring in (True, False):
        inner(is_ring)
        outer(is_ring)
