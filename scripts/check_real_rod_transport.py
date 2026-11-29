"""Exact controls for the two real BZ transports in notes/direct-rod-identities.md."""

import sympy as sp


def equal(left, right):
    difference = left - right
    entries = list(difference) if isinstance(difference, sp.MatrixBase) else [difference]
    assert all(sp.cancel(entry) == 0 for entry in entries), difference


def check_flat_reference():
    u, v = sp.symbols('u v', positive=True)
    metric = sp.diag(-1, u, v)
    left = sp.diag(-1, -u / (u + v), u + v)
    right = sp.diag(-1, -(u + v), -v / (u + v))
    z_current = sp.diag(0, -2, 2) / (u + v)
    t_current = sp.diag(0, 1 / u, 1 / v) / (u + v)
    equal(left.diff(v), z_current * left / 2)
    equal(left.diff(u), v * t_current * left)
    equal(right.diff(u), -z_current * right / 2)
    equal(right.diff(v), u * t_current * right)
    equal(left.subs(v, 0), sp.diag(-1, -1, u))
    equal(right.subs(u, 0), sp.diag(-1, -v, -1))
    equal(right.T * metric.inv() * left, sp.diag(-1, 1, -1))


def check_tangherlini_transport():
    # For an endpoint c, m = c-z+sqrt((c-z)^2+uv), r_c = (m+uv/m)/2.
    u, v, m = sp.symbols('u v m', positive=True)
    twice_radius = m + u * v / m
    dm_du = (m + v) / twice_radius
    dm_dv = (u - m) / twice_radius
    # d_z log m = -1/r_c, d_t log m = 1/(2 r_c m).
    for solution, du, dv in [(m - u, v / (twice_radius * m), -1 / twice_radius),
                             (m + v, 1 / twice_radius, u / (twice_radius * m))]:
        equal(solution.diff(u) + solution.diff(m) * dm_du, du * solution)
        equal(solution.diff(v) + solution.diff(m) * dm_dv, dv * solution)
    # The product law for scalar frames gives the metric and both transports.
    # Distinct endpoints a<b with k different from each. ca=a-k and cb=b-k.
    ma, mb, ca, cb = sp.symbols('ma mb ca cb', nonzero=True)
    metric = sp.diag(-ma / mb, mb, u * v / ma)
    left = sp.diag(-cb * (ma-u) / (ca * (mb-u)), -(mb-u) / (2*cb), 2*ca*u / (ma-u))
    right = sp.diag(-(ma+v) / (mb+v), -(mb+v), -v / (ma+v))
    # Evaluate the exterior boundary data without choosing formal roots at a node.
    equal(left.subs({v: 0, ma: u + 2*ca, mb: u + 2*cb}), sp.diag(-1, -1, u))
    equal(right.subs({u: 0, ma: 0, mb: 0}), sp.diag(-1, -v, -1))
    # (m-u)(m+v)=2(c-k)m is the defining quadratic for each positive root.
    endpoints = {ca: (ma-u)*(ma+v)/(2*ma), cb: (mb-u)*(mb+v)/(2*mb)}
    pairing = right.T * metric.inv() * left
    equal(pairing.subs(endpoints), sp.diag(-1, 1, -1))
    assert pairing.subs(endpoints).applyfunc(sp.cancel) != sp.eye(3)


def check_tangherlini_rods():
    a, b, k = sp.symbols('a b k', real=True)
    infinity = sp.diag(-1, 1, -1)

    def triangular(c, collapsing_slot):
        entries = [-1, -1, -1]
        entries[collapsing_slot] = 2*(k-c)
        return sp.diag(*entries)

    left_jump = triangular(a, 2).inv() * triangular(a, 0)
    right_jump = triangular(b, 0).inv() * triangular(b, 1)
    # The two axes and the horizon blocks follow directly from the Gram in
    # check_tangherlini_transport by the ordinary one-sided limits of ma and mb.
    rods = [(sp.eye(3), left_jump*right_jump, (0, 1, 2),
             sp.diag(-(a-k)/(b-k), 2*(b-k))),
            (left_jump.inv(), right_jump, (1, 2, 0),
             sp.diag(2*(b-k), 2*(k-a))),
            (right_jump.inv()*left_jump.inv(), sp.eye(3), (0, 2, 1),
             sp.diag(-(k-b)/(k-a), 2*(k-a)))]
    for prefix, suffix, order, physical in rods:
        native = (-prefix * infinity.inv() * suffix.T).extract(order, order)
        reconstructed = -native[:2, :2] + native[:2, 2:] * native[2:, :2] / native[2, 2]
        equal(native, native.T)
        equal(physical, reconstructed)
        equal(physical.det(), -1 / native[2, 2])
    equal(infinity * left_jump * right_jump, (infinity * left_jump * right_jump).T)


def check_nondiagonal_block():
    # Generic block and independent nonzero potentials, valid in either signature.
    a, b, c, p, q = sp.symbols('a b c p q')
    gram = sp.Matrix([[a, b], [b, c]])
    potential = sp.Matrix([p, q])
    last = sp.Matrix([[gram.det()]])
    top = gram.inv().row_join(-gram.inv() * potential)
    bottom = (-potential.T * gram.inv()).row_join(last + potential.T * gram.inv() * potential)
    pairing = top.col_join(bottom)
    expected = -sp.diag(gram, 0) - potential.col_join(sp.ones(1)) * potential.col_join(sp.ones(1)).T / gram.det()
    equal(pairing.det(), 1)
    equal(pairing * expected, -sp.eye(3))
    equal(expected[:2, 2:] / expected[2, 2], potential)


def check_rotating_myers_perry():
    # Harmark (5.11)–(5.13). Both spins are nonzero and have opposite signs.
    # y=2(z-z_left) in mass units; for b the boundary equation is
    # db/dy = -lim g_{mu,*}/g_{*,*} in the physical rod-adapted basis.
    from general_rod_system import GeneralRodSystem

    w1, w2 = sp.Rational(1, 3), sp.Rational(-1, 2)
    a, b = sp.Rational(9, 35), sp.Rational(-16, 35)
    model = GeneralRodSystem([], [], (a, b), (w1, w2))
    h = model.h
    rplus2 = (1 - a**2 - b**2 + h) / 2
    y, r2, cosine = sp.symbols('y r2 cosine')
    sin2, cos2 = (1-cosine)/2, (1+cosine)/2
    sigma = r2 + a**2*cos2 + b**2*sin2
    form = sp.Matrix([1, -a*sin2, -b*cos2])
    metric = sp.diag(-1, (r2+a**2)*sin2, (r2+b**2)*cos2) + form*form.T/sigma
    restrictions = [
        (cosine, -1, r2, rplus2-y, -sp.oo),
        (r2, rplus2, cosine, 2*y/h-1, 0),
        (cosine, 1, r2, rplus2+y-h, sp.oo),
    ]
    for index, (normal, edge, tangent, parametrization, gauge) in enumerate(restrictions):
        frame = sp.Matrix(model.rods[index].inverse)
        adapted = (frame*metric*frame.T).applyfunc(sp.cancel)
        boundary = adapted.subs(normal, edge).subs(tangent, parametrization).applyfunc(sp.cancel)
        equal(boundary[:, 2], sp.zeros(3, 1))
        physical = boundary[:2, :2]
        transverse = adapted[:, 2].diff(normal).subs(normal, edge).subs(tangent, parametrization)
        native = sp.Matrix(model.adapted(index, y)).applyfunc(sp.cancel)
        potential = (native[:2, 2:] / native[2, 2]).applyfunc(sp.cancel)
        equal(potential.diff(y), -transverse[:2, :] / transverse[2])
        equal(potential.applyfunc(lambda f: sp.limit(f, y, gauge)), sp.zeros(2, 1))
        assert potential != sp.zeros(2, 1)
        top_rows = (-sp.eye(2)).row_join(potential)
        W = top_rows.T * physical.inv() * top_rows + sp.diag(0, 0, physical.det())
        equal(W*native, -sp.eye(3))


if __name__ == '__main__':
    check_flat_reference()
    check_tangherlini_transport()
    check_tangherlini_rods()
    check_nondiagonal_block()
    check_rotating_myers_perry()
    print('Flat and Tangherlini transports and all native blocks and potential gradients of a two-spin Myers–Perry metric verified.')
