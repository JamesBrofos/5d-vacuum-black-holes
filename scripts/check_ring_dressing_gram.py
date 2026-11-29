"""The balanced CHT three-soliton Gram equals the original PS metric, symbolically."""

from itertools import combinations_with_replacement
from math import prod

import sympy as sp
from flint import fmpz_mpoly, fmpz_mpoly_ctx

from check_bz_frames import ps_jet
from check_bz_ring_limits import diagonal, entries
from check_known_exterior_families import ps_metric


CHT = fmpz_mpoly_ctx.get(("r", "u", "v", "w"))
R, U, V, W = CHT.gens()
ONE, ZERO = CHT.constant(1), CHT.constant(0)
H_NUM = (U - V) ** 2
B = -R * U * (1 + V) * (R + U)
C = -R * U * (R + V) * (1 + U)
D = -R * V * (1 + U) * (R + U)
E = R * U * (1 + V) * (R + V)
T = D * E
TRACE = D - E - H_NUM
UPPER = tuple(combinations_with_replacement(range(3), 2))


def check_cht_chart():
    """Derive the scaled poles, polarizations and rotation from CHT §2 and (4.6)."""
    ell, r, u, v, w = sp.symbols("ell r u v w")
    m, n = (ell - 1) / (ell + 1), (r * ell - 1) / (r * ell + 1)
    x, y = (1 - ell * u) / (1 + ell * u), (1 - ell * v) / (1 + ell * v)
    scale2 = r * (1 + r) ** 2 / 4
    h = (u - v) ** 2 / (1 + r)
    common = -2 * scale2 / ((1 - m * n) * (x - y) ** 2)
    p2 = common * (1 - x) * (1 + y) * (1 + n * x) * (1 + m * y)
    p3 = common * (1 - x) * (1 + y) * (1 + m * x) * (1 + n * y)
    p4 = common * (1 - y**2) * (1 + m * x) * (1 + n * x)
    t = (
        4
        * scale2**2
        * (1 - x**2)
        * (y**2 - 1)
        * (1 + m * x)
        * (1 + m * y)
        * (1 + n * x)
        * (1 + n * y)
        / ((1 - m * n) ** 2 * (x - y) ** 4)
    )
    z = (
        scale2
        * (1 - x * y)
        * (2 + (m + n) * (x + y) + 2 * m * n * x * y)
        / ((1 - m * n) * (x - y) ** 2)
    )

    # Use the very same polynomials as the field computation.
    def symbolic(poly):
        return sum(
            int(coeff) * prod(s**i for s, i in zip((r, u, v, w), exponents))
            for exponents, coeff in poly.terms()
        )

    for actual, scaled in zip((p2, p3, p4, t / p4), (B, C, D, E)):
        assert sp.factor(h * actual - symbolic(scaled)) == 0
    ratio = sp.factor((m - n) / (1 - m * n))
    z2, z3, z4 = -ratio * scale2, ratio * scale2, scale2
    z1 = sp.factor(z4 - (z4 - z2) ** 2 / (z4 - z3))
    origins = (None, z1, z2, z3, z4)

    def dz(i, j):
        return sp.factor(origins[i] - origins[j])

    assert sp.factor(2 * h * (z1 - z) - symbolic(TRACE)) == 0
    metric_lambda = 2 * m / (1 + m**2)
    alpha = sp.factor(
        (1 + n)
        * (m - metric_lambda * n + m * n - metric_lambda * m**2)
        / ((1 - n) * (m + metric_lambda * n - m * n - metric_lambda * m**2))
    )
    assert alpha == 1
    beta = sp.factor(
        (1 - m) / (2 * m) * ((n - m) * alpha / (1 + n) + (m + n) / (1 - n))
    )
    w2 = (r**2 * ell**2 - 1) / (r**2 * (ell**2 - 1))
    assert sp.factor(dz(3, 1) / (2 * dz(2, 1) * dz(4, 1)) - 1) == 0
    assert (
        sp.factor(
            dz(2, 1) * dz(4, 2) ** 2 * beta / (dz(3, 2) * dz(4, 1) * dz(4, 3)) - w2
        )
        == 0
    )
    assert sp.factor(2 * dz(3, 2) * dz(4, 3) * beta / dz(3, 1) - r**4 * w2) == 0
    eta = r * (1 + r) / 2
    original = (
        dz(3, 1) * r**2 * w**2,
        2 * dz(3, 2) * dz(4, 1) * w,
        dz(4, 2) - dz(4, 1) * r**2 * w**2,
        -dz(3, 2) * w,
    )
    rescaled = (r * (1 - r**2) * w**2, (1 - r**2) * w, 1 - r * w**2, -(1 - r) * w)
    assert all(sp.factor(a / eta - b) == 0 for a, b in zip(original, rescaled))
    assert (
        sp.factor(rescaled[2] ** 2 - rescaled[3] ** 2 - (1 - w**2) * (1 - r**2 * w**2))
        == 0
    )


class Pole:
    """(constant + linear*a)/den, with a² = TRACE*a + T in the scaled Weyl chart."""

    def __init__(self, constant, linear=0, den=1):
        constant, linear, den = (
            p if isinstance(p, fmpz_mpoly) else CHT.constant(p)
            for p in (constant, linear, den)
        )
        if not den:
            raise ZeroDivisionError("zero denominator in the phantom algebra")
        if not constant and not linear:
            self.constant, self.linear, self.den = ZERO, ZERO, ONE
            return
        if den != ONE:
            divisor = constant.gcd(den).gcd(linear)
            constant, linear, den = (
                constant // divisor,
                linear // divisor,
                den // divisor,
            )
            if den.leading_coefficient() < 0:
                constant, linear, den = -constant, -linear, -den
        self.constant, self.linear, self.den = constant, linear, den

    def __add__(self, other):
        other = pole(other)
        common = self.den.gcd(other.den)
        left, right = other.den // common, self.den // common
        return Pole(
            self.constant * left + other.constant * right,
            self.linear * left + other.linear * right,
            self.den * left,
        )

    __radd__ = __add__

    def __neg__(self):
        return Pole(-self.constant, -self.linear, self.den)

    def __sub__(self, other):
        return self + (-pole(other))

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = pole(other)
        quadratic = self.linear * other.linear
        return Pole(
            self.constant * other.constant + quadratic * T,
            self.constant * other.linear
            + self.linear * other.constant
            + quadratic * TRACE,
            self.den * other.den,
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = pole(other)
        if not other.linear:
            return Pole(
                self.constant * other.den,
                self.linear * other.den,
                self.den * other.constant,
            )
        conjugate = other.constant + TRACE * other.linear
        norm = other.constant * conjugate - T * other.linear**2
        return self * Pole(other.den * conjugate, -other.den * other.linear, norm)


def pole(value):
    return value if isinstance(value, Pole) else Pole(value)


def dressed_gram(spin):
    """Take the physical Schur complement of the scaled CHT dressing at lambda=0."""
    a = Pole(0, 1)
    b, c, d, e, r, w = map(pole, (B, C, D, E, R, spin))
    h = Pole(H_NUM, 0, 1 + R)
    poles = (a, b, c)
    seed = (a * c / (d * e), -a * b / (h * e), -b * c / (h * d))
    rows = entries(
        [
            [-(d - a) * (b - a), h * (c - a), 0],
            [0, w * (e + b) * (c - b), (d - b) * (a - b)],
            [-(e + c) * (b - c), 0, r * r * w * h * (a - c)],
        ]
    )
    gram = diagonal(seed)
    inner = rows @ gram @ rows.T
    gamma = entries(
        [
            [inner[i, j] / (pole(T) + poles[i] * poles[j]) for j in range(3)]
            for i in range(3)
        ]
    )
    coupling = entries(
        [[rows[i, j] * seed[j] / poles[i] for j in range(3)] for i in range(3)]
    )
    determinant = pole(1)
    for k in range(3):
        pivot = gamma[k, k]
        determinant *= pivot
        direction = [coupling[k, j] / pivot for j in range(3)]
        for i in range(3):
            for j in range(3):
                gram[i, j] -= coupling[k, i] * direction[j]
                assert not gram[i, j].linear
        for i in range(k + 1, 3):
            multiplier = gamma[i, k] / pivot
            for j in range(3):
                coupling[i, j] -= multiplier * coupling[k, j]
            for j in range(k + 1, 3):
                gamma[i, j] -= multiplier * gamma[k, j]
    # CHT (2.12), with its two angular columns scaled by zeta/eta and time reversed.
    basis = entries(
        [
            [-1, r * (1 - r * r) * w * w, (1 - r * r) * w],
            [0, 1 - r * w * w, -(1 - r) * w],
            [0, -(1 - r) * w, 1 - r * w * w],
        ]
    )
    return basis.T @ gram @ basis, determinant


def pull_polynomial(poly, substitutions):
    """Homogenize in each variable to substitute polynomial fractions exactly."""
    unit = substitutions[0][0].context().constant(1)
    if not poly:
        return 0 * unit, unit
    degrees = poly.degrees()
    powers = [
        [num**i * den ** (degree - i) for i in range(degree + 1)]
        for (num, den), degree in zip(substitutions, degrees, strict=True)
    ]
    numerator = sum(
        coeff * prod(power[i] for power, i in zip(powers, exponents))
        for exponents, coeff in poly.terms()
    )
    denominator = prod(den**degree for (_, den), degree in zip(substitutions, degrees))
    return numerator, denominator


def pull_fraction(numerator, denominator, substitutions):
    a, b = pull_polynomial(numerator, substitutions)
    c, d = pull_polynomial(denominator, substitutions)
    assert c
    return reduce_fraction(a * d, b * c)


def reduce_fraction(top, bottom):
    divisor = top.gcd(bottom)
    return top // divisor, bottom // divisor


def check_invertibility(det, det_single):
    """Positive determinant quotient on 0<r<1, u>0, v<-1, 0<=w<1."""
    quotient = det / det_single
    assert not quotient.linear
    assert quotient.den == (R + U) * (1 + R * U) * (R + V) ** 2
    assert all(exponents[3] % 2 == 0 for exponents, _ in quotient.constant.terms())
    even = CHT.from_dict(
        {
            (i, j, k, power // 2): coeff
            for (i, j, k, power), coeff in quotient.constant.terms()
        }
    )
    # r = R'/(1+R'), v = -1-Z, w² = W'/(1+W').
    top, _ = pull_polynomial(even, [(R, 1 + R), (U, ONE), (-1 - V, ONE), (W, 1 + W)])
    assert len(top) == 101 and all(coeff > 0 for coeff in top.coeffs())
    assert top.compose(R, U, V, ZERO)


def source_gram():
    # D = kappa*sqrt((1+nu_PS)²-lambda_PS²), v = sqrt(nu_PS).
    # These two independent positive placeholders turn the existing PS transcription
    # into rational functions. Its 1/sqrt(alpha) angular scaling then gives kappa.
    x, y, lam = sp.symbols("x y L")
    v, d = sp.symbols("v D", positive=True)
    metric = ps_metric(x, y, lam, v**2, ((1 + v**2) ** 2 - lam**2) / d**2)
    ctx = fmpz_mpoly_ctx.get(("x", "y", "L", "v", "D"))

    def polynomial(expr):
        terms = sp.Poly(expr, x, y, lam, v, d, domain=sp.ZZ).terms()
        return ctx.from_dict({exps: int(coeff) for exps, coeff in terms})

    return {
        (i, j): tuple(polynomial(part) for part in metric[i, j].as_numer_denom())
        for i, j in UPPER
    }


def compare_to_ps(raw, ps, single_spin=False):
    """Compare all entries in Q(mu,s,x,y), where nu_CHT = mu*s²."""
    ctx = fmpz_mpoly_ctx.get(("mu", "s", "x", "y"))
    m, s, x, y = ctx.gens()
    if single_spin:
        s = ctx.constant(0)
    unit = ctx.constant(1)
    n = m * s**2
    chart = [
        ((1 - m) * (1 + n), (1 + m) * (1 - n)),
        ((1 - x) * (1 - m), (1 + x) * (1 + m)),
        ((1 - y) * (1 - m), (1 + y) * (1 + m)),
        (s * (1 + m), 1 + n),
    ]
    rotation_scale = ((1 - s**2) * (1 - m * n), 1 - n**2)
    source = [
        (x, unit),
        (y, unit),
        (m + n, unit),
        (m * s, unit),
        ((1 - m) * (1 + n) * (1 - m * n), (1 + m) * (1 - n)),
    ]
    positive = fmpz_mpoly_ctx.get(("M", "X", "Y"))
    radial, angle, distance = positive.gens()
    one = positive.constant(1)
    # At s=1 the three physical inequalities are M,X,Y>0. Check denominators
    # before any specialization could cancel a zero common to the limiting slice.
    extremal = [
        (radial, 1 + radial),
        (one, one),
        (1 - angle, 1 + angle),
        (-radial * (1 + distance) - distance, radial * (1 + distance)),
    ]
    for i, j in UPPER:
        coefficient = raw[i, j]
        assert not coefficient.linear
        left_num, left_den = pull_fraction(coefficient.constant, coefficient.den, chart)
        right_num, right_den = pull_fraction(*ps[i, j], source)
        powers = int(i > 0) + int(j > 0)
        left_num, left_den = reduce_fraction(
            left_num * rotation_scale[1] ** powers,
            left_den * rotation_scale[0] ** powers,
        )
        assert left_num * right_den == right_num * left_den, (i, j)
        if not single_spin:
            for denominator in (left_den, right_den):
                specialized, _ = pull_polynomial(denominator, extremal)
                assert specialized
                coefficients = specialized.coeffs()
                assert min(coefficients) > 0 or max(coefficients) < 0, (i, j)


def check_orientation():
    """Independent rational bulk point, directly using the original spectral frame."""
    q = sp.Rational
    raw = ps_jet(sp.S.Zero, "t")[0]
    rotation = sp.Matrix(
        [
            [1, q(24, 121), q(6, 11)],
            [0, q(37, 35), q(-12, 35)],
            [0, q(-12, 35), q(37, 35)],
        ]
    )
    flip = sp.diag(-1, 1, 1)
    rotated = rotation.T * raw * rotation
    physical = ps_metric(q(5, 6), q(-5, 3), q(5, 12), q(1, 36), q(42592, 15925))
    assert flip * rotated * flip == physical
    assert all(rotated[0, j] == -physical[0, j] != 0 for j in (1, 2))
    assert flip * raw * flip != physical


if __name__ == "__main__":
    check_cht_chart()
    double, det = dressed_gram(W)
    single, det_single = dressed_gram(ZERO)
    check_invertibility(det, det_single)
    physical = source_gram()
    compare_to_ps(double, physical)
    compare_to_ps(single, physical, single_spin=True)
    check_orientation()
    print(
        "PASS: six balanced CHT/PS Gram identities, single-spin specialization, "
        "nonvanishing exterior dressing determinant, extremal Gram limits, orientation controls"
    )
