"""Exact controls for the sign of N on the n=1, j2=0 boundary equations."""

from itertools import product
from math import comb

import sympy as sp

from five_rod_rotating_corner import Interval, ZERO
from five_rod_system import C, five


Q = sp.Rational


def polynomial_N(d, e, h, X, t):
    return (
        X * (X + t) * ((d + 2 * e + 1) * t - e * (4 * d + 2 * e + 2 * h + 1))
        + e * X * ((d + h) * (3 * d + h) + e * (3 * d + 2 * h))
        + t * ((d + e) * (d + h) * (d + 2 * e + h) - e**2)
    )


def encloser(variables, centres, radius):
    box = [Interval(c - radius, c + radius) for c in centres]
    powers = [[Interval(Q(1), Q(1))] for _ in variables]

    def polynomial(expr):
        total = ZERO
        for powers_needed, coefficient in sp.Poly(expr, *variables).terms():
            term = Interval(coefficient, coefficient)
            for i, power in enumerate(powers_needed):
                while len(powers[i]) <= power:
                    powers[i].append(powers[i][-1].times(box[i]))
                term = term.times(powers[i][power])
            total = total.plus(term)
        return total

    def enclose(expr):
        num, den = sp.cancel(expr).as_numer_denom()
        return polynomial(num).times(polynomial(den).reciprocal())

    return enclose


def negative_point():
    d, e, j = Q(1, 100), Q(9, 7), Q(29, 25)
    q = sp.symbols("w v f x g t")
    w, v, f, x, g, t = q
    centre = list(map(Q, (
        ".51033719575472392506092639594911544730",
        ".000303512502046905605567473219499971015",
        ".005047836700585779447983023204871514506",
        "-.009990085184328704890507911041922222362",
        "-.004744324198538873842415549985371543491",
        ".009483214626751834935233259500932255042",
    )))
    radius = Q(1, 10**21)
    enclose = encloser(q, centre, radius)
    sys = five(1, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    S = sys.symmetry().reshape(4, 3)
    selected = [S[0, 1], S[0, 2], S[1, 0], S[1, 1], S[2, 1], S[2, 2]]
    fractions = [sp.cancel(expr).as_numer_denom() for expr in selected]
    P = sp.Matrix([num for num, den in fractions])
    at_c = dict(zip(q, centre, strict=True))
    J = P.jacobian(q)
    A = J.subs(at_c).inv().applyfunc(lambda u: sp.floor(u * 10**25) / 10**25)
    assert A.det() != 0
    residual = A * P.subs(at_c)
    bounds = [[enclose(J[i, k]) for k in range(6)] for i in range(6)]
    norm = 0
    for i in range(6):
        row = 0
        for k in range(6):
            one = sp.Integer(i == k)
            element = Interval(one, one)
            for m in range(6):
                element = element.plus(bounds[m][k].scale(-A[i, m]))
            row += element.sup()
        assert abs(residual[i]) + radius * row < radius
        norm = max(norm, row)
    assert norm < Q(1, 1000)
    for _, den in fractions:
        enclose(den).reciprocal()

    # The selected skew equations imply all twelve. Each spectral residue has
    # rank at most one. The nonzero pivots and the two sum identities give the
    # same reconstruction as at the certified outer-balance point.
    assert all(sp.cancel(sum(S[:, pair])) == 0 for pair in (1, 2))
    for i, pivot in enumerate((2, 0, 2, 2)):
        residue = -C @ sys.adapted(0, sys.z[i], i).T @ C
        enclose(residue[pivot, pivot]).reciprocal()
    assert enclose(sys.h).lo > 0
    for expression, sign in zip(sys.endpoint_residues(), (-1, -1, 1, 1, -1, 1, -1, 1), strict=True):
        assert enclose(expression).scale(sign).lo > 0
    # The coefficients after affine substitution in Bernstein form are sums
    # of products of the left and right endpoint values of the linear factors.
    for rod, row in enumerate(sys.diagonal_spectral_residues()):
        left = (sys.z[rod - 1] if rod else sys.z[0]) - sys.z
        right = [-1 if rod == 0 else 1] * 4 if rod in (0, 4) else sys.z[rod] - sys.z
        coefficients = [ZERO] * 4
        for pole, residue in enumerate(row):
            others = [v for v in range(4) if v != pole]
            for choices in product((0, 1), repeat=3):
                val = enclose(residue)
                for idx, side in zip(others, choices, strict=True):
                    val = val.times(enclose(right[idx] if side else left[idx]))
                number = sum(choices)
                coefficients[number] = coefficients[number].plus(val)
        sign = (-1)**(4 - rod) * (-1 if rod == 1 else 1)
        assert all(c.scale(Q(sign, comb(3, k))).lo > 0 for k, c in enumerate(coefficients))
    X = d + x
    assert enclose(X).lo > 0 and enclose(X + t).lo > 0
    N = enclose(polynomial_N(d, e, sys.h, X, t))
    assert Q(-307, 10**6) < N.lo < N.hi < Q(-305, 10**6)
    gap = enclose(sys.balance()[1])
    assert Q(-61, 10000) < gap.lo < gap.hi < Q(-59, 10000)
    print("Fixed j1=29/25: exact full symmetry, eight endpoint and five open-rod signs, N in (-.000307,-.000305).")


def controls():
    # These three intervals only use j,w,f1D,f1E of the existing contraction.
    d, e = Q(1, 100), Q(9, 7)
    q = sp.symbols("j w x t")
    j, w, x, t = q
    enclose = encloser(q, list(map(Q, (
        "1.1524516420131486216900058388940475353", ".50701613670152839972951812191899390779",
        "-.0099897098625643981737062789161946295937", ".0094906446814394089541268839351886322327",
    ))), Q(1, 10**22))
    X = d + x
    for expr, lo, hi in (
        (X, Q(1, 10**5), Q(11, 10**6)), (X + t, Q(95, 10000), Q(96, 10000)),
        (polynomial_N(d, e, 1 - j * w, X, t), Q(17, 10**6), Q(18, 10**6)),
    ):
        bound = enclose(expr)
        assert lo < bound.lo < bound.hi < hi
    assert polynomial_N(1, 1, Q(3, 4), Q(3, 2), Q(1, 4)) == -Q(1, 16)
    assert polynomial_N(0, Q(9, 7), Q(3, 7), 0, 0) == 0
    # A small rational interior witness for both matrix equations and all signs.
    zero = Q(0)
    sys = five(1, Q(1), Q(4, 5), zero, zero, zero, zero, zero, -Q(2, 3), zero, Q(1, 5))
    assert all(v == 0 for v in (*sys.symmetry(), *sys.lower_gauges()))
    assert list(sys.endpoint_residues()) == list(map(Q, ("-7/24", "-1/2", "1/2", "3/2", "-3/4", "2/3", "-4/3", "7/24")))
    assert list(sys.balance()) == [Q(1, 12), Q(25, 24)]
    y = sp.Symbol("y")
    charts = [-y, y / (1 + y), (1 + 2 * y) / (1 + y), (2 + Q(14, 5) * y) / (1 + y), Q(14, 5) + y]
    for i, (row, chart) in enumerate(zip(sys.diagonal_spectral_residues(), charts, strict=True)):
        diagonal = sum(v / (y - Z) for v, Z in zip(row, sys.z))
        num, den = sp.cancel((-1 if i == 1 else 1) * diagonal.subs(y, chart)).as_numer_denom()
        direction = sp.sign(sp.Poly(den, y).LC())
        assert all(direction * c > 0 for p in (num, den) for c in sp.Poly(p, y).coeffs())
    print("Certified outer balance: X, X+t, N positive; collapsed balanced ring N=0; rational static witness.")


def algebraic_rotating_witness():
    # In these coordinates each time potential is rational after multiplication
    # by the spin. Every matrix entry therefore belongs to one quadratic field.
    d, e, h, X, t = map(Q, ("13/60", "1/20", "2/15", "7/120", "1/60"))
    j = sp.sqrt(36062) / 195
    v, f = Q(7, 65) / j, Q(23, 195) / j
    sys = five(1, d, e, j, Q(0), (1 - h) / j, v, f, X - d, v - f, t)
    assert sys.h == h
    assert all(t == 0 for t in (*sys.symmetry(), *sys.lower_gauges()))
    assert list(sys.endpoint_residues()) == list(map(Q, (
        "-13/36", "-117/1387", "1/2", "13/2", "-1", "73/52", "-9/4", "19/36",
    )))
    assert tuple(sys.balance()) == (-Q(21, 52), Q(31, 18))
    y = sp.symbols("y")
    charts = (-y, h*y/(1+y), (h+(h+d)*y)/(1+y),
              (h+d+(h+d+e)*y)/(1+y), h+d+e+y)
    for i, (row, chart) in enumerate(zip(sys.diagonal_spectral_residues(), charts, strict=True)):
        diagonal = sum(r/(y-pole) for r, pole in zip(row, sys.z, strict=True))
        num, den = sp.cancel((-1 if i == 1 else 1)*diagonal.subs(y, chart)).as_numer_denom()
        direction = sp.sign(sp.LC(den, y))
        assert all(direction*c > 0 for p in (num, den) for c in sp.Poly(p, y).coeffs())
    print("Quadratic-field rotating witness: twelve symmetry equations, six gauges, all eight endpoints and five open rods.")


def rational_rotating_witness():
    inputs = list(map(Q, (
        1, "1258623/2896577", "1252125/2896577", "2285360/2896577", 0,
        "125/224", "891/8480", "8037/59360", "-7600509/23172616", "-45/1484", "298125/2896577",
    )))
    sys = five(*inputs)
    assert sys.h == Q(3242529, 5793154)
    assert all(v == 0 for v in (*sys.symmetry(), *sys.lower_gauges()))
    assert tuple(sys.endpoint_residues()) == tuple(map(Q, (
        "-1325/4312", "-3242529/10067456", "1/2", "804399944/314525313",
        "-10/9", "103880/139847", "-539/388", "70225/181188",
    )))
    assert tuple(sys.balance()) == (Q(463550, 1258623), Q(8801629, 8787618))
    y = sp.Symbol("y")
    _, h, u, p = sys.z
    charts = [-y, h*y/(1+y), (h+u*y)/(1+y), (u+p*y)/(1+y), p+y]
    for i, (row, chart) in enumerate(zip(sys.diagonal_spectral_residues(), charts, strict=True)):
        signed = (-1 if i == 1 else 1)*sum(r/(y-pole) for r, pole in zip(row, sys.z, strict=True))
        num, den = sp.cancel(signed.subs(y, chart)).as_numer_denom()
        direction = sp.sign(sp.LC(den, y))
        assert all(direction*c > 0 for p in (num, den) for c in sp.Poly(p, y).coeffs())
    print("Rational rotating witness: full spectral symmetry, all six lower gauges, eight endpoints and five open rods.")


if __name__ == "__main__":
    controls()
    algebraic_rotating_witness()
    rational_rotating_witness()
    negative_point()
