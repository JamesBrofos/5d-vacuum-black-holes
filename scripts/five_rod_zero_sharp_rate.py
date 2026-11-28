"""Verify the winding-zero extremal axial contraction and the attaining signed branch."""

import sympy as sp
from flint import ctx, fmpq_series

from five_rod_extremal_surfaces import (
    C, F, G, R, U, V, b, c, d, determinant_bernstein, e, f, five, g, h,
    implicit_jets, j, leading, make_fraction, normalized, s, t, unknown, v, w, x,
)
from five_rod_extremal_zero import changes0, state


def contractions():
    p,r,q,u,z,H,D,E,y=sp.symbols("p r q u z H D E y")
    Y,S,Z=H+D,D+E,H+D+E
    def square(*entries):
        column=sp.Matrix(entries)
        return column*column.T
    A=(square(0,-1,1)-square(1,1,0)+p*square(1,0,0)-r*square(0,1,-z)
       +q*square(1-z,1,0)-u*square(0,0,1))
    v0=sp.Matrix([-Y,Y+E*z,Z])
    vh=sp.Matrix([-D,D+E*z,S])
    cross=(v0.T*A*vh)[0]
    diag=(vh.T*A*vh)[0]
    assert sp.expand(cross-D*Y*(p-r*(1-z)**2)-E**2*(1-2*z)+S*Z*(u-q*z**2))==0
    assert sp.expand(Y*diag-D*cross-H*E*(E*(1-2*z)-S*(u-q*z**2)))==0
    M=A[1:,1:].det()
    assert A[0,2]==0 and sp.expand(A.det()-A[0,0]*M+A[0,1]**2*A[2,2])==0
    assert sp.expand(M-r*(u-q+q*(1-z)*(1+z)+2*z-1)+1-q*(1-u))==0


def signed_family():
    ctx.cap=90
    system=five(0,d,e,j,sp.S.Zero,(1-h)/j,w,f,x,g,t)
    skew=system.symmetry()
    chart={**changes0,h:3*s**2}
    last=(j*skew[7]-skew[8])/(h*d)+4*(skew[2]-j*skew[1])/h**2+skew[4]/h
    rows=[skew[1],skew[3],skew[4],skew[7],skew[1]-skew[2],last,system.balance()[0]]
    eq=[normalized(row,chart) for row in rows]
    numerators=sp.Matrix([n for _,n,_ in eq])
    center=(-1,R(3,2),-R(45,2),R(5,2),81,4,9)
    base={s:0,**dict(zip(unknown,center))}
    assert numerators.subs(base)==sp.zeros(7,1) and all(den.subs(base)!=0 for _,_,den in eq)
    jac=numerators.subs(s,0).jacobian(unknown).subs(base)
    assert jac.det()!=0
    jets=implicit_jets(list(numerators),jac,34,center)
    ph=state(fmpq_series([0,1]),jets)
    ph=(3*ph[0],*ph[1:])
    piv=[]
    for i,idx in enumerate((2,0,2,2)):
        mat=-C@system.adapted(0,system.z[i],i).T@C
        piv.append(leading(make_fraction(mat[idx,idx])(ph)))
    values=[leading(make_fraction(entry)(ph)) for entry in system.endpoint_residues()]
    spectral=[[make_fraction(entry) for entry in row] for row in system.diagonal_spectral_residues()]
    bernstein=determinant_bernstein(spectral,ph)
    assert all(a!=0 for _,a in piv)
    assert all(a*sign>0 for (_,a),sign in zip(values,(-1,-1,1,1,-1,1,-1,1)))
    assert values[-2:]==[(-1,-R(1,2)),(-1,R(1,2))]
    assert all(a>0 for _,a in bernstein)
    assert leading(make_fraction(system.balance()[1])(ph))==(0,3)
    print("Winding zero inner surface with h=3e, Jacobian",jac.det(),
          "and outer raw gap 3. All four pivots, eight residues and five open rods passed.")


if __name__=="__main__":
    contractions()
    signed_family()
