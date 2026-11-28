"""Original-variable certificate for the two positive corner weights at n=1, j2=0."""

import sympy as sp

from five_rod_system import five


def expressions(sys, d, e, X, t):
    h = sys.h
    u = d + h
    Y = e**2 + X*(e-t)
    W = X*(e-t)**2 + 2*t*u*e + 2*X*u*(e-t) + (t-e)*u**2
    obstruction = 2*h*X*Y*sys.endpoint_residues()[3] + d*W
    assert sp.expand(W - (X*(e-t)**2 + 2*u*(e*(t-e)+Y) + (t-e)*u**2)) == 0
    assert sp.expand(W - (2*t*u*e - (e-t)*(u**2-X*(2*u+e-t)))) == 0
    return Y, obstruction


def check():
    d,e,j,w,v,f,x,g,t = sp.symbols("d e j w v f x g t")
    X, s = d+x, d+e
    sys = five(1, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    h, p = sys.h, s+sys.h
    Y, obstruction = expressions(sys, d, e, X, t)
    E, S, r = sys.lower_gauges(), sys.symmetry(), sys.endpoint_residues()
    assert sp.cancel(s*obstruction - h*s*Y*E[3] - d*e*p*(j*S[10]-(s+1)*S[11])) == 0
    assert sp.cancel(2*e*s*p*r[7]-(s+1)*Y) == 0
    assert sp.cancel(d*(d+h)*E[5] - 2*t*r[5]*d*(d+h) + X*(d+1)*e) == 0
    q = sp.Rational
    zero = q(0)
    ring = five(0,q(1,6),q(1,2),zero,zero,zero,zero,zero,-q(1,12),zero,q(1,6))
    assert all(v == 0 for v in (*ring.lower_gauges(), *ring.symmetry()))
    assert expressions(ring,q(1,6),q(1,2),q(1,12),q(1,6))[1] == q(25,648)
    off = five(1,q(1),q(1),q(1),zero,q(1,4),-q(1,4),-q(3,4),q(1,2),q(109,24),q(1,4))
    assert expressions(off,q(1),q(1),q(3,2),q(1,4))[1] == q(283,64)
    print("Exact cofactor and two sign identities; n=0 interior residual 25/648; off-shell residual 283/64.")


if __name__ == "__main__":
    check()
