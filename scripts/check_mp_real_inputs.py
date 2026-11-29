"""Exact two-spin Myers–Perry checks for the analytic fields of RealTransportInputs.

The physical outer horizon radius is 2. The dimensional Weyl half-length is
delta, and L is the spectral root divided by delta. See the accompanying note
for mass normalization, the limiting argument and the geometric inputs.
"""

from math import factorial

import numpy as np
import sympy as sp
from flint import fmpq, fmpq_mpoly_ctx

from check_bz_frames import zero


r, s, x, eta, L, k = symbols = sp.symbols("r s x eta L k")
ctx = fmpq_mpoly_ctx.get(tuple(str(v) for v in symbols))
_, _, X, E, root, ordinate = ctx.gens()
delta = 1 - r**2 * s**2
volume = (1 + r**2) * (1 + s**2)
mass = 4 * volume
a, b = 2 * s, 2 * r
omega1, omega2 = a / (4 + a**2), b / (4 + b**2)
radius_sq = 4 + 2 * delta * (x - 1)
sin_sq, cos_sq = (1 - eta) / 2, (1 + eta) / 2
sigma = radius_sq + a**2 * cos_sq + b**2 * sin_sq
w = (x - 1) * delta + 2 + r**2 * (1 - eta) + s**2 * (1 + eta)
tau = (x**2 - 1) * (1 - eta**2)
Y = 2 * delta * (1 + x * eta)
Yk = 2 * delta * (1 + k)
width = 4 * delta
C = sp.diag(-1, 1, -1)


def poly(expression):
    terms = sp.Poly(expression, *symbols, domain=sp.QQ).terms()
    return ctx.from_dict({index: fmpq(int(c.p), int(c.q)) for index, c in terms})


def symbolic(polynomial):
    terms = {i: sp.Rational(int(c.numerator), int(c.denominator))
             for i, c in polynomial.to_dict().items()}
    return sp.Poly.from_dict(terms, symbols, domain=sp.QQ).as_expr()


def matrix(m, n, entry):
    # An explicit object array keeps multivariate polynomials as scalar entries.
    result = np.empty((m, n), dtype=object)
    for i, j in np.ndindex(m, n):
        result[i, j] = entry(i, j)
    return result


def polynomial_matrix(values):
    return matrix(values.rows, values.cols, lambda i, j: poly(values[i, j]))


def map_entries(values, function):
    return matrix(*values.shape, lambda i, j: function(values[i, j]))


def mul_scalar(values, scalar):
    return map_entries(values, lambda entry: entry * scalar)


def adjugate(values):
    def cofactor(i, j):
        a, b = (j + 1) % 3, (j + 2) % 3
        c, d = (i + 1) % 3, (i + 2) % 3
        return values[a, c] * values[b, d] - values[a, d] * values[b, c]
    return matrix(3, 3, cofactor)


def check_polynomial_zero(values):
    assert all(entry.is_zero() for entry in values.flat)


def coefficients(values, variable, degree):
    result = []
    for n in range(degree + 1):
        result.append(map_entries(values, lambda p: p.subs({variable: 0}) / factorial(n)))
        values = map_entries(values, lambda p: p.derivative(variable))
    check_polynomial_zero(values)
    return result


def homogeneous(coeffs, num, den):
    degree = len(coeffs) - 1
    return sum(mul_scalar(c, num**i * den**(degree-i)) for i, c in enumerate(coeffs))


def raw_frame():
    # The projective rows and constant basis are those of check_bz_canonical_mp.
    pa, pb = (x - 1) * (1 - eta), (x + 1) * (1 - eta)
    qa, qb = -(x + 1) * (1 + eta), -(x - 1) * (1 + eta)
    v = sp.Matrix([[r, -s], [0, -(x + 1)], [x + 1, 0]])
    j = sp.Matrix([
        [(x + 1 + s**2 * (1 + eta)) * (x + eta), -r*s * (x**2 - eta**2)],
        [-r*s * (x**2 - eta**2), (x + 1 + r**2 * (1 - eta)) * (x - eta)],
    ])
    rows = sp.Matrix([[r * (1 - eta), 0, 1], [s * (1 + eta), 1, 0]])
    basis = sp.Matrix([[-1, 2*s, 2*r], [0, 1, -r*s], [0, -r*s, 1]])
    products = 2 * v * j * sp.diag(L - qb, L - pa) * rows
    products += (L - pa) * (L - qb) * (x + 1) * w * sp.eye(3)
    num = basis.T * products * sp.diag(1, L - qa, pb - L) * basis
    den = (x + 1) * w * (pb - L) * (L - qb)
    return polynomial_matrix(num), poly(den)


def physical_gram_numerator():
    # Harmark (5.11), with Sigma = 2w and the asymptotic stationary field
    # future directed. This formula is independent of the spectral frame.
    assert sp.expand(sigma - 2*w) == 0
    row = sp.Matrix([1, -a * sin_sq, -b * cos_sq])
    base = sp.diag(-1, (radius_sq + a**2) * sin_sq, (radius_sq + b**2) * cos_sq)
    return w * base + mass / 2 * row * row.T


def exterior_gauges():
    def factors(j):
        constant = 1 + 2*j**2 + r**2*s**2
        den = (k - 1) * delta
        return ((k*delta + constant)/den, (k*delta - constant)/den,
                4*j*volume/den, j/den)

    r_plus, r_minus, br, qr = factors(r)
    s_plus, s_minus, bs, qs = factors(s)
    length = 2 * delta * (k + 1)
    left = sp.Matrix([[r_plus, 0, -br], [-2*s*r_plus, length, 2*s*br], [qr, 0, r_minus]])
    right = sp.Matrix([[s_minus, bs, 0], [qs, -s_plus, 0], [-2*r*s_minus, -2*r*bs, -length]])
    return left, right


def check_bulk(num, den, gram_num, spec, left, right):
    W, gap, t = poly(w), poly(delta), poly(tau)
    adj_g = adjugate(gram_num)
    det_g_num = (gram_num @ adj_g)[0, 0]
    check_polynomial_zero(mul_scalar(spec[0], W) - mul_scalar(gram_num, den.subs({"L": 0})))
    assert det_g_num == -gap**2 * t * W**3

    # DT = 2(x²−eta²) d/dtau and DZ = (x²−eta²) d/d(x eta) at fixed L.
    def dt(p):
        return X * p.derivative("x") - E * p.derivative("eta")

    def dz(p):
        return E*(X**2-1)*p.derivative("x") + X*(1-E**2)*p.derivative("eta")

    def quotient_derivative(op, values, denominator):
        return mul_scalar(map_entries(values, op), denominator) - mul_scalar(values, op(denominator))

    ft = quotient_derivative(dt, num, den)
    fz = quotient_derivative(dz, num, den)
    fl = quotient_derivative(lambda p: p.derivative("L"), num, den)
    gt = quotient_derivative(dt, gram_num, W) @ adj_g
    gz = quotient_derivative(dz, gram_num, W) @ adj_g
    current_den = W * det_g_num

    # Each identity is polynomial in the signed root. At L=u/delta they
    # are the two equations for U. At L=-v/delta they give those for V.
    first = mul_scalar(fl, 2*root*(X**2-E**2)) + mul_scalar(ft, t) - mul_scalar(fz, root)
    check_polynomial_zero(mul_scalar(first, current_den) - mul_scalar(gt @ num, t*den))
    second = mul_scalar(ft, root) + fz
    check_polynomial_zero(mul_scalar(second, current_den) - mul_scalar(gz @ num, den))

    # k = kn/kd on the bulk cover. Opposite-root evaluation and projection
    # of the two independent gauges use homogeneous polynomial substitution.
    kn, kd = 2*root*X*E + root**2 - t, 2*root
    det_f_num = (num @ adjugate(num))[0, 0]
    assert det_f_num * (kn-kd)*kd == 2*gap**2*root * (kn+kd)**2 * den**3
    gauge_det = 2 * delta * (k+1)**2 / (k-1)
    for gauge in (left, right):
        assert sp.cancel(gauge.det() - gauge_det) == 0

    def project_gauge(gauge):
        cleared = (gauge * ((k-1)*delta)).applyfunc(sp.cancel)
        return homogeneous(coefficients(polynomial_matrix(cleared), "k", 2), kn, kd)

    gauge_den = (kn - kd)*kd*gap
    opposite_num = homogeneous(spec, -t, root)
    den_mat = matrix(1, 1, lambda i, j: den)
    opposite_den = homogeneous(coefficients(den_mat, "L", 3), -t, root)[0, 0]
    actual = mul_scalar(opposite_num.T @ adj_g @ num, W * gauge_den**2)
    target = project_gauge(right).T @ polynomial_matrix(C) @ project_gauge(left)
    check_polynomial_zero(actual - mul_scalar(target, det_g_num * opposite_den * den))


def core(twist, d):
    return sp.Matrix([[-1, 0, twist[0]], [0, -1, twist[1]], [0, 0, d]])


def check_rods(spec, gram_num, metric, left, right):
    # Reduce the numerator divided by L using L²−2(k−x eta)L−tau=0.
    # (x+1) times gram_num is the constant term of the numerator divided by tau.
    g0 = mul_scalar(gram_num, X + 1)
    distance = ordinate - X*E
    aa = mul_scalar(g0, -2*distance) + spec[1] + mul_scalar(spec[3], poly(tau))
    bb = g0 + spec[2] + mul_scalar(spec[3], 2*distance)
    denom = -2 * (X+1) * poly(w) * (ordinate-1)
    adapted_h = sp.Matrix([[-omega1, -omega2, 1], [1, 0, 0], [0, 1, 0]])
    swap = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    specifications = [(sp.eye(3), eta, -1, x), (adapted_h, x, 1, eta), (swap, eta, 1, x)]
    twists = [
        sp.Matrix([mass*b/sigma, -mass*a*b/sigma]),
        sp.Matrix([mass*a - 4*mass**2*omega1*sin_sq**2/sigma,
                   4*mass**2*omega2*cos_sq**2/sigma]),
        sp.Matrix([-mass*a/sigma, mass*a*b/sigma]),
    ]
    gauges = []
    for index, (basis, normal, end, along) in enumerate(specifications):
        edge = {normal: end}
        inv = basis.inv()
        g = inv * metric * inv.T
        boundary = g.subs(edge).applyfunc(sp.factor)
        zero(boundary[2, :])
        K = boundary[:2, :2]
        expected = (4*mass**2*sin_sq*cos_sq if index == 1 else Y*(width-Y)) / sigma
        det_k = expected.subs(edge)
        assert sp.cancel(K.det() - det_k) == 0

        twist = twists[index].subs(edge).applyfunc(sp.factor)
        dy = Y.subs(edge).diff(along)
        dt = (delta**2 * tau).diff(normal)
        cross = (g[:2, 2].diff(normal) / dt).subs(edge)
        zero(twist.diff(along) - dy*det_k*cross)
        assert sp.cancel((g[2, 2].diff(normal)/dt).subs(edge)*det_k + 1) == 0

        def restrict(values):
            return sp.Matrix(3, 3, lambda i, j: symbolic(values[i, j].subs({str(normal): end})))

        value, slope = restrict(aa), restrict(bb)
        ed = symbolic(denom.subs({str(normal): end}))
        nonzero_root = 2*(k - (x*eta).subs(edge))
        trace = ((value + nonzero_root*slope) / ed).applyfunc(sp.factor)
        d = delta * nonzero_root
        core_inv = sp.Matrix([[-1, 0, twist[0]/d], [0, -1, twist[1]/d], [0, 0, 1/d]])
        gauge = (basis * core_inv * inv * trace).applyfunc(sp.factor)
        assert all(along not in entry.free_symbols for entry in gauge)
        zero((inv * value)[2, :])
        zero((inv * slope)[2, :] - ed*delta*(inv * gauge)[2, :])
        gauges.append(gauge)

    zero(gauges[0] - left)
    zero(gauges[2] - right)

    # The physical constants and frames on each side yield the actual native
    # transitions. Check gluing in the common basis at both distinct cuts.
    endpoints = [{x: 1, eta: -1}, {x: 1, eta: 1}]
    for i, point in enumerate(endpoints):
        d = (Yk - Y).subs(point)
        boundary_frames = []
        for j in (i, i+1):
            basis = specifications[j][0]
            boundary_frames.append(basis * core(twists[j].subs(point), d) * basis.inv())
        zero(boundary_frames[0] * gauges[i] - boundary_frames[1] * gauges[i+1])

    zero(twists[0].subs(endpoints[0]) - sp.Matrix([mass*omega2, -mass*a*omega2]))
    zero(twists[1].subs(endpoints[0]))
    zero(twists[1].subs(endpoints[1]) - mass * sp.Matrix([a, b]))
    zero(twists[2].subs(endpoints[1]) - sp.Matrix([-mass*omega1, mass*b*omega1]))
    assert sp.cancel(1 - omega1*a - omega2*b - width/mass) == 0


def check_units():
    length = sp.Symbol("length", positive=True)
    b0, b1, d = sp.symbols("b0 b1 d")
    exterior_weights = sp.diag(1, length, length)
    horizon_weights = sp.diag(length, length, 1)
    left_weights = sp.diag(1, 1, length**2)
    right_weights = sp.diag(1, length**2, 1)
    zero(right_weights.T * C * left_weights - exterior_weights**2 * C)
    for weights, scaled_twist in [
        (exterior_weights, (length*b0, length**2*b1)),
        (horizon_weights, (length**3*b0, length**3*b1)),
    ]:
        zero(core(scaled_twist, length**2*d) - weights * core((b0, b1), d) *
             weights.inv() * left_weights)
    assert sp.cancel(1 - mass*omega1**2 - delta/(1+s**2)) == 0
    assert sp.cancel(1 - mass*omega2**2 - delta/(1+r**2)) == 0


def main():
    num, den = raw_frame()
    metric_num = physical_gram_numerator()
    gram_num = polynomial_matrix(metric_num)
    spec = coefficients(num, "L", 3)
    left, right = exterior_gauges()
    check_bulk(num, den, gram_num, spec, left, right)
    check_rods(spec, gram_num, metric_num / w, left, right)
    check_units()
    print("PASS: signed two-spin Myers–Perry physical Gram, four bulk equations, both exterior "
          "gauges, full bulk pairing, physical twists and divided limits on all three rods")


if __name__ == "__main__":
    main()
