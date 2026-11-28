"""Exact ring saturations and remote Gram weights on a six- and a seven-rod ring."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def family_identities():
    x, t, y = sp.symbols("x t y")
    d = (1-x)/(x*(t+x))
    h = d*(t-2+x)
    z = h+d
    omega2_sq = t**2*(x**2-(t-2)*(1-x))/(x*(t-1+x)*(t-2+2*x))
    beta_sq = omega2_sq*(t-1+x)**2/t**2
    j2_beta = omega2_sq*(t-1+x)**2*(t-2+2*x)/(t**2*(t+x)**2)
    ell = sp.cancel(j2_beta/(h*beta_sq))
    hp = sp.factor(1/(1+ell*beta_sq))
    common = sp.factor(ell*hp)
    pressure = 1+1/d+j2_beta/(d*z)
    q = 1/(1-x)
    assert sp.cancel(common-x) == 0 and sp.cancel(pressure-q**2) == 0
    assert sp.cancel(1-q/(1+q*x)) == 0
    # At the lower E pole its right time projection is f0^E - omega1*f1^E/d.
    # The lower time mass for E equals r*omega2^2/t^2 with r H_- = common.
    hm = sp.factor((1-common*omega2_sq/t**2)/(1+q*x))
    endpoints = sp.factor(hm/hp)
    assert sp.cancel(endpoints-d/z) == 0
    linear = (1-y/h)+(y/h)*endpoints**2
    ratio = sp.factor(linear/((1-endpoints**2)/h*(z-y)))
    expected = 1-z*d/((z+d)*(z-y))
    assert sp.cancel(ratio-expected) == sp.cancel(ratio.subs(y, 0)+ratio.subs(y, h)-1) == 0


def rational_controls():
    q = sp.Rational
    controls = [balanced_ring(q(1, 2), q(3, 4)+q(4, 3)), two_spin_control(),
                alternating((), (q(1, 8), q(5, 24), q(5, 12))),
                alternating((q(2, 3),), (q(1, 3), q(1)))]
    for model in controls:
        r = verify_signed(model)
        H = model.horizon
        A, B = model.z[H-1:H+1]
        x = sp.Symbol("y")
        tau = (x-A)/model.h
        p = sp.eye(2).row_join(-tau*sp.Matrix(model.spins))
        g = (-p*sp.Matrix(model.adapted(H, x))*p.T).applyfunc(sp.cancel)
        ratio = sp.factor(g.det()/(tau*(1-tau)))
        total = sum(ratio.subs(x, node) for node in (A, B))
        T = -4*r[2*H-2]*r[2*H]
        for i in range(H-1):
            T *= -r[2*i]/r[2*i+1]
        far = [-model.adapted(0, model.z[i], i)[2, 2] for i in range(H+1, len(model.z))]
        assert far[-1] == -1/(2*r[-2])
        assert 0 < T and T+sum(far) <= 1
        if model.left_axes:
            assert T+sum(far) < 1
        else:
            assert T+sum(far) == 1
        if len(model.right_axes) > 1:
            i = len(model.z)-2
            axis = model.right_axes[-1]
            assert axis.direction == (0, 1)
            # Use the sign of the first component of the penultimate finite axis.
            m = model.right_axes[-2].direction[0]
            assert abs(m) == 1
            assert mixed(model, 0, i, model.z[i], i) == -m*axis.f1/axis.length
            assert far[-2] == -(axis.f1/axis.length)**2/(2*r[2*i])
        if len(model.rods) == 4:
            omega1 = model.velocities[0]
            assert T == omega1**2 and far == [1-omega1**2]
            z, d = model.z[-1], model.right_axes[0].length
            assert ratio == sp.factor(1-z*d/((z+d)*(z-x)))
            assert total == 1 and all(b == 0 for b in model.balance())
        else:
            assert total == 2 and any(model.balance())
        print("rational", len(model.rods), "rods", "T =", T, "far =", far, "horizon endpoint sum =", total)


def seven_control():
    """A real algebraic signed index-zero seven-rod point in the native integral frames."""
    x, y = sp.symbols("x y")
    zero, one = sp.S.Zero, sp.S.One
    ax = lambda v, c, j: Axis(v, c, one, zero, j)
    model = GeneralRodSystem([ax((1, 0), (0, 1), x), ax((1, 1), (0, 1), y)],
                             [ax((1, 1), (1, 0), y), ax((0, 1), (1, 0), x)],
                             (zero, zero), (zero, zero))
    equations = [sp.expand(f) for f in (*model.symmetry(), *model.lower_gauges()) if f != 0]
    g = sp.groebner(equations, x, y, domain=sp.QQ)
    assert len(g.polys) == 2 and sp.diff(g[0], x) == 1
    poly = sp.Poly(g[1], y)
    assert poly.degree() == 6 and poly.is_irreducible
    low, high = sp.Rational(-489918, 10**6), sp.Rational(-489917, 10**6)
    assert poly.count_roots(low, high) == 1
    def reduce_polynomial(f):
        return sp.Poly(g.reduce(sp.expand(f))[1], y, domain=sp.QQ)
    def sign(p):
        if p.is_zero:
            return 0
        assert p.count_roots(low, high) == 0
        return sp.sign(p.eval((low+high)/2))
    def over(p, q):
        return (p*sp.invert(q, poly)).rem(poly)
    r = [reduce_polynomial(f) for f in model.endpoint_residues()]
    assert tuple(map(sign, r)) == (-1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1)
    for i in model.axis_corners():
        assert sign(r[2*i]+r[2*i+1]) != 0
    one = sp.Poly(1, y, domain=sp.QQ)
    T = over(-4*r[4]*r[6]*r[0]*r[2], r[1]*r[3])
    far = [-reduce_polynomial(model.adapted(0, model.z[i], i)[2, 2]) for i in (4, 5)]
    assert sign(T) > 0 and sign(one-T-sum(far)) > 0 and all(sign(w)>0 for w in far)
    assert (far[-1]*r[-2]*2+one).rem(poly).is_zero
    assert (far[-2]*r[-4]*2+reduce_polynomial(x*x)).rem(poly).is_zero
    # For static Weyl data the horizon block is angular and the quotient is
    # identically one by the complementary native time entry. Verify directly.
    k = sp.Symbol("k")
    tau = k-model.z[2]
    native = model.adapted(model.horizon, k)
    assert all(native[i, 2] == native[2, i] == 0 for i in (0, 1))
    assert sp.cancel(native[2, 2]*tau*(1-tau)+1) == 0
    # det(native) = -1 for every normalized transition, so the angular
    # determinant is exactly tau*(1-tau).
    print("seven-rod ring: six-degree real root, exact signed equations, four unbalanced corners,"
          " both far weights positive, strict determinant estimate, horizon endpoint sum 2")


if __name__ == "__main__":
    family_identities()
    rational_controls()
    seven_control()
