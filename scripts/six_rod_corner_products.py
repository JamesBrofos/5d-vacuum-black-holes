"""Corner products, outer Gram bound and a full-signature six-rod witness."""

import sympy as sp

from five_rod_system import RodSystem


Q = sp.Rational
y = sp.Symbol("y")


def clear(matrix):
    return sp.Matrix(matrix).applyfunc(sp.cancel)


def residue(matrix, point):
    return matrix.applyfunc(lambda a: sp.cancel((y-point)*a).subs(y, point))


def local_identities():
    t, k, v, b = sp.symbols("tau j2 v b", nonzero=True)
    w, j, h, f, x, c, m, delta = sp.symbols("w j h f x c m Delta")
    left_inverse = sp.Matrix([[-1, 0, b/y], [0, -1, 0], [0, 0, 1/y]])
    e0 = sp.Matrix([1, 0, 0])
    horizon = sp.eye(3) + sp.Matrix([1, -j, -k])*sp.Matrix([[1,w,v]])/(y-h)
    Q00 = -(left_inverse*horizon*e0)[0]
    assert sp.cancel(Q00 - (y*y+(1-h)*y+k*b)/(y*(y-h))) == 0
    upper = sp.Matrix([[-1,0,f], [0,-1,x], [0,0,t]])
    lower = sp.Matrix([[-1,0,0], [0,-1,0], [0,0,t]])
    finite = clear(upper.inv()*sp.Matrix([[1,0,0], [0,1,0], [0,delta,1]])*lower)
    assert finite.row(2) == sp.Matrix([[0,-delta/t,1]])
    assert finite[1:,1:].det().cancel() == 1
    exterior = sp.Matrix([[-1,0,-b], [0,-1,c], [0,0,t]])
    outer = clear(upper.inv()*sp.Matrix([[1,0,0],[0,0,1],[0,1,m]])*exterior)
    assert outer.row(2) == sp.Matrix([[0,-1/t,(m*t+c)/t]]).applyfunc(sp.cancel)
    assert sp.cancel(outer[1:,1:].det()+1) == 0
    u, q = sp.symbols("u q")
    v = sp.Matrix([b,1,m])
    A = v*v.T+sp.diag(-1,-u,q-1)
    F = 1-u*(1-b**2)
    assert sp.expand(A.det() - u*m**2 + (q-1)*F) == 0
    neg = sp.Matrix([1,-b,0])
    assert sp.expand((neg.T*A*neg)[0] + 1 + u*b*b) == 0


def six_control():
    zero = sp.S.Zero
    lengths = (Q(5,67), Q(8,67), Q(8,67))
    system = RodSystem((0,-1,-2), lengths,
                       ((zero,-Q(2,67)),(zero,Q(8,335)),(zero,Q(2,67))),
                       (zero,zero),(zero,zero))
    assert not any(system.symmetry()) and not any(system.lower_gauges())
    expected = (-Q(737,1800),-Q(1,2),Q(1,2),Q(1675,546),-Q(9,5),
                Q(2),-Q(25,26),Q(8,5),-Q(80,21),Q(11,40))
    assert tuple(system.endpoint_residues()) == expected
    matrices = [clear(system.adapted(i,y)) for i in range(6)]
    for i, K in enumerate(matrices):
        assert K == K.T and sp.cancel(K.det()+1) == 0
        den = sp.prod(y-z for z in system.z)
        poly = sp.Poly(sp.cancel(den*K[2,2]),y)
        lo = system.z[i-1] if i else -sp.oo
        hi = system.z[i] if i < 5 else sp.oo
        test = (lo+hi)/2 if 0<i<5 else (hi-1 if i==0 else lo+1)
        assert poly.count_roots(lo,hi) == 0
        assert sp.sign(K[2,2].subs(y,test)) == (-1 if i==1 else 1)
    for i, product in enumerate((Q(72,5),Q(80,13),Q(88,21)), start=2):
        pole = system.z[i]
        a,b = system.rods[i:i+2]
        P = clear(a.inverse @ system.transition(i,y) @ b.basis)
        e3 = sp.eye(3).row(2)
        rows = P.row(2).col_join(e3)
        gram = clear(rows*matrices[i+1]*rows.T)
        R = residue(gram,pole)
        assert R[0,1] == R[1,0] == 0
        assert R[0,0] == 2*expected[2*i] and R[1,1] == 2*expected[2*i+1]
        assert -R.det() == product == 1+1/(pole-system.h)
    Z = system.z[-1]
    m = -2
    c = system.rods[-1].lower[1]
    W = sp.Matrix([[1,0,0], [0,0,1], [0,-1/(y-Z),m+c/(y-Z)]])
    G = clear(W*matrices[-1]*W.T)
    C = [residue(G,z) for z in system.z]
    assert all(M.rank()==1 and (sg*M).is_positive_semidefinite for sg,M in zip((-1,1,1,1),C))
    u,q = 2*expected[-1],-2*expected[-2]
    assert C[-1] == sp.diag(0,u,-q)
    vec = sp.Matrix([0,1,m])
    A = sum(C[:-1],sp.zeros(3))
    assert A == vec*vec.T + sp.diag(-1,-u,q-1)
    assert A.det() == u*m*m - (q-1)*(1-u) <= 0
    assert q/u >= (abs(m)+1)**2
    print("Six rods: all ten residues, all six open signatures and all three products pass.")


def rotating_off_shell():
    system = RodSystem((4,3,2),tuple(map(Q, ("3/5","4/7","2/3"))),
                       ((Q(1,3),-Q(2,5)),(-Q(1,7),Q(1,2)),(Q(1,9),-Q(1,4))),
                       (Q(1,3),-Q(2,7)),(Q(1,4),Q(1,5)))
    K = clear(system.adapted(5,y))
    gamma = system.rods[0].upper[0]*system.rods[1].upper[1]
    target = -(y*y+(1-system.h)*y+gamma)/(y*(y-system.h))
    assert sp.cancel(K[1:,1:].det()-target)==0
    assert any(system.symmetry()) and any(system.lower_gauges())
    r = system.endpoint_residues()
    assert any(-4*r[2*i]*r[2*i+1] != -target.subs(y,system.z[i]) for i in (2,3,4))
    ring = RodSystem((0,), (Q(9,7),), ((Q(0), Q(0)),),
                     (Q(8,7),Q(0)), (Q(1,2),Q(0)))
    p,u = -2*ring.endpoint_residues()[-2],2*ring.endpoint_residues()[-1]
    assert p==u==Q(4,3) and p*u==1+1/Q(9,7)
    print("Two-spin off-shell determinant and failure of the on-shell product, and balanced ring pass.")


if __name__ == "__main__":
    local_identities()
    six_control()
    rotating_off_shell()
