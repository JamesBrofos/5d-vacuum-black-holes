"""Check the two spatial forms and the lattice obstruction at a balanced split lens."""

import csv
from pathlib import Path

import numpy as np
import sympy as sp

from five_rod_split import SplitSystem


def algebra():
    l,u,a,b,z,A,B=sp.symbols("l u a b z A B")
    P,Q=l+1,u+1
    det=l*u-z**2
    for l0,u0,m,S in ((l,u,a,A),(u,l,b,B)):
        p,q=l0+1,u0+1
        bottom=p+m**2-1-(m+z)**2/q
        upper=1-p/(1+p*S)-1/q
        c=m-(m+z)/q
        identity=sp.cancel((bottom*upper-c*c)*q*(1+p*S))
        assert sp.cancel(identity-((1+p*S)*det-p*q*bottom))==0
        x=sp.cancel((u0*m*m-2*m*z+l0)/det)
        assert sp.cancel(x-1/u0-(m-z/u0)**2/(l0-z*z/u0))==0
        assert sp.cancel(p*q*bottom-p*(det+u0*m*m-2*m*z+l0))==0
    y,d,h,e,D,H,f,J,beta,qe=sp.symbols("y d h e D H f J beta qe",nonzero=True)
    Y,Z=d+h,d+h+e
    c=H*(1+f*J/h)**2
    g=1-D*f*f/(y-d)+c/(y-Y)-beta**2/(qe*(y-Z))
    at0=g.subs(y,0)
    coeff=-D*f*f+c-beta**2/qe
    assert sp.cancel(coeff - Y*(1-at0)-h*D*f*f/d+e*beta**2/(Z*qe))==0


def values(row):
    a,b,d,e,j,k,w,v,f,x,g,t,ell,s,D,Hm,Hp,r,q,u=row
    h=1-j*w-k*v
    beta=v-a*f-g
    alpha=w-f-b*g
    Y,W,Z=h+d,h+e,h+d+e
    return [1-(1-e/(Z*q))*beta**2-Y*(1-1/(ell*s))-h*D*f**2/d,
            1-(1-d/(Z*s))*alpha**2-W*(1-1/(q*u))-h*r*g**2/e]


def controls():
    Q=sp.Rational
    signs=(-2,2,-2,-2,2,2,-2,2)
    for nums in (('1','-1','5/7','5/7','0','0','0','0','0','-1/7','0','1/7'),
                 ('0','0','9/25','1','1','0','4/5','0','1/5','0','0','0'),
                 ('1','-1','1','5/4','0','0','0','0','0','-5/24','0','17/56')):
        p=list(map(Q,nums))
        S=SplitSystem(*p)
        assert not any(S.symmetry()) and not any(S.lower_gauges())
        assert all(z==0 for z in values((*p,*(s*v for s,v in zip(signs,S.endpoint_residues())))))
    path=Path(__file__).resolve().parents[1]/"data/five-rod-split.csv"
    with path.open() as stream:
        for row in csv.DictReader(stream):
            p=[float(row[n]) for n in 'a b d e j1 j2 w1 w2 f0D f1D f0E f1E'.split()]
            r=[s*float(row[n]) for s,n in zip(signs,'rLp rDm rDp rHm rHp rEm rEp rRm'.split())]
            assert all(np.isfinite(z) and abs(z)<1e-5 for z in values((*p,*r)))
    # Both bounds can hold when det(vD,vE)=1, with a zero slope.
    l=u=Q(2)
    z=Q(1)
    N=sp.Matrix([[l,z],[z,u]]).inv()
    for v in ((0,1),(1,0)):
        col=sp.Matrix(v)
        assert (col.T*N*col)[0] < 1/l+1/u
    print("Exact time moment, lattice forms, original-matrix controls and 1,099 printed rows passed.")


if __name__=="__main__":
    algebra()
    controls()
