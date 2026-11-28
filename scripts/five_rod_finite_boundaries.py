"""Check the reduced corner product and the nonzero coefficient at ring winding."""

import sympy as sp

import lens_system as lt
from five_rod_joint_identity import SpatialCorners, ax2, pair, pressure, unit


def four_rod_product():
    m, l, j, k, w, v, g, t = sp.symbols("m l j k w v g t")
    h = 1-j*w-k*v
    red = SpatialCorners(m+1, 0, l, h, j, k, w, 0, t)
    U = red.time_combination(v, 0, g)
    Z = h+l
    sigma = unit+t*red.E/l
    E = red.E
    p, q = red.p(Z), red.mat(Z,U)*ax2.T
    P = pressure(l,h,k,v-g)
    assert sp.cancel(p.row_join(q).det()-l*P) == 0
    assert sp.cancel(sigma.col_join(E).det()-1) == 0
    assert sp.cancel((sigma*p)[0]*(E*q)[0]-(sigma*q)[0]*(E*p)[0]-l*P) == 0
    # At the remaining corner these are the original two diagonal contractions.
    from five_rod_system import RodSystem
    four = RodSystem((m,), (l,), ((g,t),), (j,k), (w,v))
    plus, minus = four.endpoint_residues()[-2:]
    assert sp.cancel(-2*l*plus-(E*q)[0]) == 0
    assert sp.cancel(2*minus-(sigma*p)[0]) == 0
    # The full symmetric block projected onto the final axes is (1,-m)^T sigma M.
    vcol = sp.Matrix([1,-m])
    outer = vcol*sigma*red.mat(Z,U)
    assert sp.cancel(outer[0,1]-outer[1,0]-(sigma*q)[0]) == 0


def ring_coefficient():
    w, j, k, v, g, t, l = lt.w1, lt.j1, lt.j2, lt.w2, lt.f0, lt.f1, lt.lam_d
    x, D = sp.symbols("x D", nonzero=True)
    B, q = sp.symbols("B q")
    subs = {lt.n:0, v:B+g}
    A1,A2 = [a.subs(subs, simultaneous=True).expand() for a in lt.angular_momentum_equations()]
    assert sp.expand(A1-j+w*(1+l-k*B)) == 0
    assert sp.expand(A2-(k+g-(1-w*j)*B+t*w)) == 0
    assert sp.expand(lt.denominator().subs(lt.n,0)-((1-w*j)**2-k*g-(k*w+t)*k*w)) == 0
    i0,i1 = lt.ernst_potential_equations()
    assert sp.expand(i0.subs(lt.n,0)-g*lt.denominator().subs(lt.n,0)+l*k*(1-w**2)) == 0
    assert sp.expand(i1.subs(lt.n,0)-t*lt.denominator().subs(lt.n,0)-l**2*k*w) == 0
    # Use q=1-wj, x=l/D and both finite gauge equations.
    KK = q-x*k**2*(1-w**2)
    p = q+x*k**2*w**2
    charge1 = 1-q-w**2*(1+l-k*B)
    charge2 = k + x*k*(1-w**2)-q*B-l*x*k*w**2
    Ddef = D-(q**2-x*k**2*(1-w**2)-(k*w-l*x*k*w)*k*w)
    rel2 = p*B-k*(1+x*q)
    relD = D-q**2+x*q*k**2+k**2*w**2-x*k**3*w**2*B
    assert sp.expand(rel2+charge2-x*k*charge1) == 0
    assert sp.expand(relD-Ddef+x*k**2*charge1) == 0
    assert sp.expand(D*p-(q**2-k**2*w**2)*KK - p*relD-x*k**3*w**2*rel2) == 0
    assert sp.expand(p-KK-x*k**2) == 0
    assert KK.subs({q:sp.Rational(3,7), k:0}) == sp.Rational(3,7)


if __name__ == "__main__":
    four_rod_product()
    ring_coefficient()
    print("Four-rod endpoint product and the m=0 nonvanishing cofactor verified.")
