"""Exact n=0 inner-balanced branch with h=e -> 0, d of order h^2 and B_ER -> 2."""

import sympy as sp
from flint import ctx,fmpq_series

from five_rod_extremal_surfaces import (
    C,F,G,R,U,V,b,c,d,determinant_bernstein,e,f,five,g,h,implicit_jets,j,leading,
    make_fraction,normalized,s,t,unknown,v,w,x,
)

centre0 = (-1,R(1,2),-R(3,2),R(3,2),1,2,1)
changes0 = {h:s**2,e:s**2,d:b*s**4,j:1-c*s**2,w:v*s**2,
            x:-b*s**4+F*s**6,f:b*s**4-F*s**6+U*s**6,t:s**2-G*s**3,g:-s**2+G*s**3+V*s**4}


def equations():
    system=five(0,d,e,j,sp.S.Zero,(1-h)/j,w,f,x,g,t)
    r=system.symmetry()
    assert sp.cancel(sum(r[1::3]))==sp.cancel(sum(r[2::3]))==0
    # Subtract leading terms shared by the rank-one skew entries. Multiplying
    # back by nonzero h,d recovers the usual six pivot conditions.
    last=(j*r[7]-r[8])/(h*d)+2*(r[2]-j*r[1])/h**2+r[4]/h
    selected=[r[1],r[3],r[4],r[7],r[1]-r[2],last,system.balance()[0]]
    return system,[normalized(row,changes0) for row in selected]


def polynomial_system(fractions):
    order,nums,dens=zip(*fractions)
    assert order==(2,2,2,2,4,2,-2)
    point={s:0,**dict(zip(unknown,centre0))}
    assert all(q.subs(point)!=0 for q in dens)
    P=sp.Matrix(nums)
    assert P.subs(point)==sp.zeros(7,1)
    J=P.subs(s,0).jacobian(unknown).subs(point)
    assert J.det()==-32
    return nums,J


def state(z,q):
    vv,cc,uu,VV,ff,gg,bb=q
    h=z**2
    e=h
    d=bb*z**4
    j=1-cc*h
    x=-d+ff*z**6
    f=-x+uu*z**6
    t=e-gg*z**3
    g=-t+VV*z**4
    return h,d,e,j,vv*h,f,x,g,t


def check():
    ctx.cap=90
    sys,eq=equations()
    pp,J=polynomial_system(eq)
    jets=implicit_jets(pp,J,34,centre0)
    phys=state(fmpq_series([0,1]),jets)
    piv=[]
    for idx,k in enumerate((2,0,2,2)):
        mat=-C@sys.adapted(0,sys.z[idx],idx).T@C
        piv.append(leading(make_fraction(mat[k,k])(phys)))
    assert piv==[(0,1),(0,-1),(2,1),(1,1)]
    rr=[leading(make_fraction(a)(phys)) for a in sys.endpoint_residues()]
    assert all(sign*c>0 for sign,(_,c) in zip((-1,-1,1,1,-1,1,-1,1),rr))
    sig=[[make_fraction(a) for a in row] for row in sys.diagonal_spectral_residues()]
    bern=determinant_bernstein(sig,phys)
    assert all(a>0 for _,a in bern)
    outer=leading(make_fraction(sys.balance()[1])(phys))
    assert outer==(0,2)
    print("n=0 inner surface; Jacobian determinant",J.det(),"pivots",piv)
    print("residues",rr,"B_ER",outer)
    print("Bernstein",bern)


if __name__=='__main__':
    check()
