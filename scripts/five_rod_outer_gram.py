"""Check the three-row exterior residue identity for unrestricted spins."""

import argparse
import csv
from decimal import Decimal, localcontext
from pathlib import Path

import sympy as sp

from five_rod_system import five


def outer_rows():
    z, t, g, a, c, m = sp.symbols("delta t g a c m", nonzero=True)
    B = sp.Matrix([[-1, 0, -a], [0, -1, c], [0, 0, z]])
    E = sp.Matrix([[-1, 0, g], [0, -1, t], [0, 0, z]])
    from_right_to_E = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, m]])
    P = (E.inv() * from_right_to_E * B).applyfunc(sp.cancel)
    time, other, axis = [sp.eye(3).row(i) for i in range(3)]
    W = (time+a*axis).col_join(axis).col_join(P.row(2))
    assert (W-sp.Matrix([[1, 0, a], [0, 0, 1], [0, -1/z, m+c/z]])).applyfunc(sp.cancel)==sp.zeros(3)
    assert ((time-g*axis)*P-time-a*axis).applyfunc(sp.cancel)==sp.zeros(1,3)
    assert W.det() == 1/z
    assert (time+a*axis).dot(sp.Matrix([-a, c, 1])) == 0
    assert (time-g*axis).dot(sp.Matrix([g, t, 1])) == 0
    row = sp.Matrix([[m, 1]])
    col = sp.Matrix([-t, z+m*t])
    assert (row*(sp.eye(2)-col*row/z)).applyfunc(sp.cancel) == sp.zeros(1, 2)


def infinity():
    b = sp.symbols("b", nonzero=True)
    n,d,e,j,k,w,v,f,x,g,t = sp.symbols("n d e j k w v f x g t")
    m=n-1
    left, left1 = v-f-g, -v*j-x-t
    right, right1 = -w+n*f+m*g, w*k-n*(d+n*x)-m*(e+m*t)
    swap = sp.Matrix([[1,0,0],[0,0,1],[0,1,0]])
    charge = sp.diag(-1,1,-1)
    XL = sp.Matrix([[-1,0,left],[0,-1,left1],[0,0,1/b]])
    # Errors O(b²) in the inverse finite transfers affect the growing
    # column only by O(b). Only its leading and constant terms are used.
    triples = [((1,-j,-k), (1,w,v)), ((-f,-x,d+n*x),(0,n,1)),
               ((-g,-t,e+m*t),(0,m,1))]
    T = sp.eye(3)-b*sum((sp.Matrix(c)*sp.Matrix([u]) for c,u in triples),sp.zeros(3))
    Binv = sp.Matrix([[-1,0,right*b],[0,-1,right1*b],[0,0,b]])
    K = -Binv*swap*T*XL*charge*swap
    def coeff(i,j,power):
        return sp.expand(K[i,j]).coeff(b,power)
    for i,j,c0,c1 in [(0,0,1,-1),(0,2,0,0),(2,0,0,0),(2,2,0,1)]:
        assert coeff(i,j,0) == c0 and coeff(i,j,1) == c1
    assert coeff(0,1,0)==coeff(1,0,0)==coeff(1,2,0)==coeff(2,1,0)==0
    assert coeff(1,1,-1)==-1
    a,c,m=sp.symbols("a c m")
    remainder=sp.Matrix(3,3,sp.symbols("k:9"))
    # Unneeded Taylor coefficients remain free.
    K=sp.Matrix([[1-b,b*remainder[0,1],0],[b*remainder[1,0],-1/b+remainder[1,1],b*remainder[1,2]],[0,b*remainder[2,1],b]])
    W=sp.Matrix([[1,0,a],[0,0,1],[0,-b,m+c*b]])
    G=(W*K*W.T).applyfunc(sp.expand)
    assert G.applyfunc(lambda p:p.coeff(b,0))==sp.diag(1,0,0)
    vec=sp.Matrix([a,1,m])
    assert G.applyfunc(lambda p:p.coeff(b,1))==vec*vec.T-sp.diag(1,0,1)


def gram_algebra():
    a,m,u,q=sp.symbols("a m u q")
    vec=sp.Matrix([a,1,m])
    A=vec*vec.T+sp.diag(-1,-u,q-1)
    F=1-u*(1-a**2)
    assert sp.expand(A.det()-u*m**2+(q-1)*F)==0
    assert sp.expand(A[:2,:2].det()+F)==0
    direction=sp.Matrix([1,-a])
    assert sp.expand((direction.T*A[:2,:2]*direction)[0]+1+u*a*a)==0
    d,e,h,H,D,E=sp.symbols("d e h H D E")
    s=d+e; Y=h+d; Z=h+s
    at_outer=1+H/Z+D/s+E/e
    assert sp.cancel(Z*(1-at_outer)+h*D/s+Y*E/e+(H+D+E))==0


def controls():
    Q=sp.Rational
    for n,d,e,x,t in [(2,Q(1),Q(1),-Q(1,2),Q(0)),(0,Q(1,6),Q(1,2),-Q(1,12),Q(1,6))]:
        z=Q(0)
        mod=five(n,d,e,z,z,z,z,z,x,z,t)
        assert not any(mod.symmetry()) and not any(mod.lower_gauges())
        rr=mod.endpoint_residues()
        assert all(sig*y>0 for sig,y in zip((-1,-1,1,1,-1,1,-1,1),rr))
        u,q=2*rr[-1],-2*rr[-2]
        F=1-u
        assert 0<F<1 and (q-1)*F>=u*(n-1)**2 and q>1+u*(n-1)**2
        y=sp.symbols("y")
        K=sp.Matrix(mod.adapted(4,y))
        m=n-1;c=mod.rods[4].lower[1]; Z=1+d+e
        W=sp.Matrix([[1,0,0],[0,0,1],[0,-1/(y-Z),m+c/(y-Z)]])
        G=(W*K*W.T).applyfunc(sp.cancel)
        poles=[G.applyfunc(lambda v:sp.cancel((y-pos)*v).subs(y,pos)) for pos in mod.z]
        assert poles[-1]==sp.diag(0,u,-q)
        assert all(M.rank()==1 for M in poles[:3])
        assert all((sg*M).is_positive_semidefinite for sg,M in zip((-1,1,1),poles))
        assert sp.cancel(G.det()+1/(y-Z)**2)==0
        assert G[0,0].subs(y,Z)==1/(u*q)
        print(f"n={n}: u={u}, q={q}, F={F}, determinant excess={(q-1)*F-u*m*m}")


def samples(directory):
    with localcontext() as ctx:
        ctx.prec=60
        for path in sorted(directory.glob("n*.csv")):
            valid=resolved=0
            for row in csv.DictReader(path.open()):
                n,w,f,g,u,q=(Decimal(row[key]) for key in ("n","w1","f0D","f0E","rRm","rEp"))
                m=n-1;a=w-n*f-m*g;u*=2;q*=-2
                F=1-u*(1-a*a)
                if m:
                    valid+=int(0<F<1 and q>1+u*m*m)
                first,second=(q-1)*F,u*m*m
                resolved+=int(first<second-Decimal("1e-10")*(1+abs(first)+abs(second)))
            print(path.stem,valid,"strict bounds; determinant violations at relative 1e-10",resolved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples",type=Path)
    args=parser.parse_args()
    outer_rows()
    infinity()
    gram_algebra()
    controls()
    if args.samples:
        samples(args.samples)
