"""Exact five-rod checks for the ring spin estimate and the spherical three-axis argument."""

import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed


def check_ring_estimate():
    h, s, gamma, u, w, x, b, ell = sp.symbols("h S gamma u w x b ell", positive=True)
    end = h + s
    pressure = 1 + 1/s + gamma/(s*end)
    # The outer bound is x >= 1/u + 1/(1-w) with 0<w<1.
    # With w=u*v^2 the same bound gives (x-1)/sqrt(x) > sqrt(x)*w.
    slack = x - 1/u - 1/(1-w)
    assert sp.cancel(x-1-x*w - (1-w)*(slack + 1/u)) == 0
    assert sp.cancel((pressure-1)/pressure - 1/(1+s) -
                     gamma/((1+s)*end*pressure)) == 0
    assert sp.cancel(end**2*(pressure-1)/(1+s) -
                     (end+gamma)/(1+s) - h*(end+gamma)/(s*(1+s))) == 0
    # j2=h*ell*b and gamma=j2*b.
    assert sp.factor((gamma*(h+gamma) - (h*ell*b)**2).subs(gamma, h*ell*b**2)
                     - h**2*ell*b**2*(1-ell*(1-b**2))) == 0
    gap = (x-1)/(x+1)
    assert sp.cancel(4*gap**2/(1-gap**2) - (x-1)**2/x) == 0


def square(*entries):
    column = sp.Matrix(entries)
    return column * column.T


def check_spherical_moments():
    a, z, r, u, k, h, d, e, y, i, j = sp.symbols("a z r u k h d e y i j")
    Y, S, Z = h+d, d+e, h+d+e
    # Axis spatial rows in the E frame, in order D,E,R.
    rows = sp.Matrix([[-1/(y-Y), a], [0, 1], [-1/(y-Z), e*z/(y-Z)]])
    v = sp.Matrix([y-Y, e*z-a*(y-Y), Z-y])
    assert (rows.T*v).applyfunc(sp.cancel) == sp.zeros(2, 1)
    A = (square(1, 0, 1) - square(a, 1, 0)
         + r*(square(1, 0, 0)-square(0, 1, -z))
         + u*(square(a-z, 1, 0)-square(0, 0, 1)))
    B, T = 1-z**2, 1-(a-z)**2
    contraction = (v.subs(y, i).T*A*v.subs(y, j))[0]
    formula = (Y-i)*(Y-j)*r*T + (e**2-(Z-i)*(Z-j)*u)*B
    assert sp.expand(contraction-formula) == 0
    assert sp.expand(Y*formula.subs({i: h, j: h}) - d*formula.subs({i: 0, j: h})
                     - h*e*(e-S*u)*B) == 0
    minor = A.extract([1, 2], [1, 2]).det()
    assert sp.expand((minor+r*(u-1)*(k-B)).subs(u, 1+k*r)) == 0
    assert sp.expand(A.det().subs(u, 1+k*r) - k*r**3*(B-k*T)
                     + r*(1+k*r)*B*(k-B)) == 0
    # The (D,R) determinant of the two endpoint kernel columns never vanishes.
    assert sp.expand(v.subs(y, 0)[0]*v.subs(y, h)[2]
                     - v.subs(y, h)[0]*v.subs(y, 0)[2] + h*e) == 0


def check_original_frames():
    Q = sp.Rational
    y = sp.Symbol("y")
    for a in [-3, -2, 0, 1, 2]:
        ring_side = [Axis((1, a), (0, 1), Q(2), Q(1, 5), Q(-1, 7)),
                     Axis((0, 1), (1, 0), Q(3), Q(-1, 4), Q(2, 7))]
        data = GeneralRodSystem([], ring_side, (Q(1, 3), Q(-1, 4)), (Q(2, 7), Q(1, 6)))
        Y, Z = data.z[2:]
        for index, rod, inverted, expected in [
            (2, 2, False, [0, -1/(y-Y), a]),
            (3, 4, True, [0, -1/(y-Z), Q(2, 7)/(y-Z)]),
        ]:
            actual = (sp.Matrix(data.rods[rod].inverse)[2, :]
                      * sp.Matrix(data.transition(index, y, inverted))
                      * sp.Matrix(data.rods[3].basis))
            assert (actual - sp.Matrix([expected])).applyfunc(sp.cancel) == sp.zeros(1, 3)
    # Admissible positive-length on-shell inputs, including the exceptional slope a=0.
    zero = (Q(0), Q(0))
    sphere = GeneralRodSystem([], [Axis((1, 0), (0, 1), Q(1)),
                                   Axis((0, 1), (1, 0), Q(1))], zero, zero)
    verify_signed(sphere)
    ring_five = GeneralRodSystem([], [Axis((0, 1), (1, 0), Q(1, 6), 0, Q(-1, 12)),
                                      Axis((-1, 1), (1, 0), Q(1, 2), 0, Q(1, 6))], zero, zero)
    residues = verify_signed(ring_five)
    q, u = -2*residues[-2], 2*residues[-1]
    assert (q, u) == (Q(15, 4), Q(2, 3))
    x = q/u
    assert (x-1)**2/x > 1  # Here h=1 and gamma=0.
    ring = GeneralRodSystem([], [Axis((0, 1), (1, 0), Q(9, 7))],
                            (Q(8, 7), Q(0)), (Q(1, 2), Q(0)))
    verify_signed(ring)
    assert list(ring.balance()) == [0]


if __name__ == "__main__":
    check_ring_estimate()
    check_spherical_moments()
    check_original_frames()
    print("Ring spin estimate, arbitrary spherical slope identities, native frames and controls passed.")
