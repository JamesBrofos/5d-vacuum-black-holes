"""The spatial coefficients at a finite nondegenerate Myers–Perry double collapse."""

import sympy as sp

from five_rod_joint_identity import SpatialCorners, ax2, pair, unit


def check():
    n, w, v = sp.symbols("n w v")
    j = w*(1-v**2)/(1-w**2*v**2)
    k = v*(1-w**2)/(1-w**2*v**2)
    h = 1-j*w-k*v
    red = SpatialCorners(n, 0, 0, h, j, k, w, 0, 0)
    U = red.time_combination(v,0,0)
    M = red.mat(h,U)
    q = M*ax2.T
    q2 = (1-w**2)/(1-v**2)
    p1 = 1/(1-w**2)
    assert sp.cancel(h-(1-w**2)*(1-v**2)/(1-w**2*v**2)) == 0
    assert sp.cancel(1+k*v/h-1/(1-v**2)) == 0
    assert sp.cancel((unit*red.p(h))[0]-p1) == 0
    assert all(sp.cancel(t) == 0 for t in M-sp.diag(0,q2))
    assert sp.cancel((red.E*q)[0]-(red.D*q)[0]) == 0
    assert sp.cancel(pair(red.D,M,red.E)-q2) == 0
    assert sp.cancel(pair(unit,M,red.E)) == 0
    # The same coefficients hold on the n=0 control and all windings.
    assert sp.cancel((red.D*q)[0].subs(n,0)-q2) == 0
    control = {w:sp.Rational(1,3),v:-sp.Rational(1,2)}
    assert tuple(sp.cancel(z.subs(control)) for z in (j,k,h,p1,q2)) == (
        sp.Rational(9,35),-sp.Rational(16,35),sp.Rational(24,35),
        sp.Rational(9,8),sp.Rational(32,27))


if __name__ == "__main__":
    check()
    print("Myers–Perry limit block, pressure coefficient and both signs verified symbolically.")
