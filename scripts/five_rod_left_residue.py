"""A sum of two squares in the original left residue for j2=0, any winding."""

import sympy as sp

from five_rod_system import five


def check():
    n, d, e, j, w, v, f, x, g, t = sp.symbols("n d e j w v f x g t")
    rod = five(n,d,e,j,sp.S.Zero,w,v,f,x,g,t)
    L, _, _, _, _, E, _, R = rod.endpoint_residues()
    GE = rod.lower_gauges()[5]
    s = d+e
    identity = 1+2*L - d/(1+d)*(t/e)**2*2*E - s/(1+s)*2*R
    assert sp.cancel(identity+d*t*GE/((1+d)*e**2)) == 0

    q = sp.Rational
    for n,d,e,x,t in [(0,q(1,6),q(1,2),-q(1,12),q(1,6)),
                        (2,q(1),q(1),-q(1,2),q(0))]:
        r = five(n,d,e,*([q(0)]*5),x,q(0),t)
        assert all(y == 0 for y in (*r.symmetry(),*r.lower_gauges()))
        L, _, _, _, _, E, _, R = r.endpoint_residues()
        assert 1+2*L == d/(1+d)*(t/e)**2*2*E + (d+e)/(1+d+e)*2*R
        assert -q(1,2)<L<0
        print(f"n={n}: left residue {L}, squared-jump contribution {d/(1+d)*(t/e)**2*2*E}")


if __name__ == "__main__":
    check()
