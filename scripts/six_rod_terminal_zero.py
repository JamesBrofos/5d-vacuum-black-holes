"""Exact terminal-zero pressure test, axial moments, and a signed six-rod lens."""

import sympy as sp

from five_rod_system import RodSystem


Q = sp.Rational


def scalar_identities():
    a, f, r, q, h, s, S, c, gamma = sp.symbols("a f r q h s S c gamma")
    v2 = 1-a*a
    minor = sp.det(sp.Matrix([[-v2-r*f*f, r*f], [r*f, q-1-r]]))
    assert sp.expand(minor-(v2*(r-q+1)-r*(q-1)*f*f)) == 0
    T2 = lambda t: (h+t)**2 * (1+1/t+gamma/(t*(h+t)))
    required = (1-2*c)*S + 2*h*(1-c)+gamma-c*c+h*(h+gamma)/S
    assert sp.cancel(T2(S)-(h+S+c)**2 - required) == 0
    assert sp.cancel(T2(s)-((h+s)**2+s+2*h+gamma+h*(h+gamma)/s)) == 0
    u, z, w, t, e = sp.symbols("u z w t e")
    B, J = 1-z*z, z*(2-z)
    A = sp.Matrix([[r+u*(1-z)**2,u*(1-z)-1,1],
                   [u*(1-z)-1,u-1-r,r*z], [1,r*z,1-u-r*z*z]])
    v = lambda w: sp.Matrix([-w,w+e*z,w+e])
    phi = lambda w,t: w*t*r*J+(e*e-(w+e)*(t+e)*u)*B
    assert sp.expand((v(w).T*A*v(t))[0]-phi(w,t)) == 0
    print("The time minor, pressure comparison, and axial moments agree identically.")


def scalar_failure():
    # This is a relaxation, not a solution of the rod equations.
    h, s, S = Q(1,1000), Q(1,99), Q(1,8)
    X, Y, Z = h+s-Q(1,9999), h+s, h+S
    e, u, r, z = S-s, Q(3), Q(10), Q(99,100)
    B, J, k = 1-z*z, z*(2-z), (u-1)/r
    A = sp.Matrix([[r+u*(1-z)**2,u*(1-z)-1,1],
                   [u*(1-z)-1,u-1-r,r*z], [1,r*z,1-u-r*z*z]])
    assert 1+1/s == r*r and 1+1/S == u*u and 0<h<X<Y<Z and k>Y/Z
    phi = lambda x,y: (Y-x)*(Y-y)*r*J+(e*e-(Z-x)*(Z-y)*u)*B
    assert phi(0,h)>0 and phi(0,X)<0 and phi(h,X)<0 and phi(0,Y)<0
    assert 0<B<=k and J/B>1/k and A.det()==-Q(361235197,10000000)
    assert A[1:,1:].det()==-Q(1801,500)
    print("The determinant and ordered-moment relaxation admits a strict rational point.")


def algebraic_witness():
    f, g, t = sp.symbols("f g t")
    zero = sp.S.Zero
    system = RodSystem((2,1,0), (sp.S.One,)*3,
                       tuple((zero, v) for v in (f,g,t)), (zero,zero), (zero,zero))
    gauges = system.lower_gauges()
    basis = sp.groebner([gauges[i] for i in (3,5,7)],f,g,t,domain=sp.QQ,
                       order="grevlex").fglm("lex")
    first, second, univariate = basis.polys
    assert first.degree(f)==second.degree(g)==1
    assert (first.as_expr()-f).free_symbols <= {t}
    assert (second.as_expr()-g).free_symbols <= {t}
    polynomial = sp.Poly(univariate.as_expr(),t)
    assert polynomial.degree()==16
    lo, hi = Q(2378422,10**7), Q(2378424,10**7)
    assert polynomial.count_roots(lo,hi)==1
    assert all(basis.reduce(sp.expand(value))[1]==0 for value in (*gauges, *system.symmetry()))
    def sign(value):
        poly = sp.Poly(basis.reduce(sp.expand(value))[1], t)
        assert poly.count_roots(lo,hi)==0
        return sp.sign(poly.eval(lo))
    residues = tuple(2*x for x in system.endpoint_residues())
    assert tuple(sign(value) for value in residues)==(-1,-1,1,1,-1,1,-1,1,-1,1)
    r, q, u = residues[-3], -residues[-2], residues[-1]
    assert sign(q-1-Q(3,4)*r)==1
    assert all(sign(-residues[i]-residues[i+1])==1 for i in (4,6,8))
    assert basis.reduce(sp.expand(q*u-Q(4,3)))[1]==0
    assert basis.reduce(sp.expand(-residues[-4]*r-Q(3,2)))[1]==0
    print("The degree-16 root gives a signed n=2 lens-chain datum; all three gaps are positive.")
    ring = RodSystem((0,), (Q(9,7),), ((zero,zero),), (Q(8,7),zero), (Q(1,2),zero))
    assert -2*ring.endpoint_residues()[-2] == 2*ring.endpoint_residues()[-1] == Q(4,3)
    print("The n=0 four-rod ring balances when the preceding corner is removed.")


if __name__ == "__main__":
    scalar_identities()
    scalar_failure()
    algebraic_witness()
