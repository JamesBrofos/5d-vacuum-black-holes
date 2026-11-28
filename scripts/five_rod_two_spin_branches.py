"""Nonzero IFT Jacobian for the inner-balanced branch and full-rank skew recovery."""

import numpy as np
import sympy as sp

from five_rod_system import C, IDENTITY, five


def skew_sums():
    n,d,e,j,k,w,v,f,x,g,t = sp.symbols("n d e j k w v f x g t")
    y = sp.Symbol("y")
    data = five(n,d,e,j,k,w,v,f,x,g,t)
    left,*finite,right = data.rods
    L = left.x(left.upper,y,inverse=True)
    R = right.x(right.lower,y-data.z[-1])
    L1 = np.outer(left.basis @ np.array([*left.upper,1]),left.inverse[2])
    L0 = np.array([[sp.cancel(a) for a in row] for row in L-L1/y])
    R1 = np.outer(right.basis[:,2],right.inverse[2])
    R0 = R-R1*y
    S = [np.outer(rod.basis @ np.array([-rod.upper[0],-rod.upper[1],length]),
                  rod.inverse[2]) for rod,length in zip(finite,data.lengths)]
    zero = 0*IDENTITY
    s1 = sum(S,zero)
    s2 = sum((z*Si for z,Si in zip(data.z[1:],S)),zero)
    s2 += sum((s@t for i,s in enumerate(S) for t in S[i+1:]),zero)
    coeff = C @ ((L1@R0)+(L0@s1@R0)+(L1@s1@R1)+(L0@s2@R1))
    for i in (0,1):
        assert sp.expand(coeff[i,2]-coeff[2,i]) == 0


def inner_jacobian():
    # The octic of the exact static point admits a specialization T -> 3 modulo 73.
    # Nonzero real-algebraic elements follow from a nonzero image in this field.
    T = sp.Symbol("T")
    F = 225*T**8+1140*T**7+2124*T**6+2196*T**5+454*T**4-4*T**3-52*T**2-4*T+1
    p = 73
    assert sp.Poly(F,T).is_irreducible and F.subs(T,3)%p == 0
    def mod(x):
        x = sp.Rational(x)
        return int(x.p*pow(int(x.q),-1,p)%p)
    x = -(21*T**4+38*T**3+44*T**2+2*T-1)/(48*T**2*(T-2))
    d = (15*T**4+30*T**3+42*T**2+2*T-1)/(16*T**2*(T-2))
    q = sp.Rational
    left,right = next(i for i,m in sp.Poly(F,T).intervals(eps=q(1,10**12))
                      if q(112,1000)<i[0]<i[1]<q(120,1000))
    for value in (d-q(1,2),q(51,100)-d):
        num,den = sp.fraction(sp.cancel(value))
        assert sp.Poly(num*den,T).count_roots(left,right) == 0
        assert value.subs(T,left)>0
    assert 4*q(4,5)*q(17,10)*(q(8,5)-q(3,5)) > q(7,4)**2
    pt = list(map(q,(mod(d.subs(T,3)),0,0,0,mod(x.subs(T,3)),0,mod(q(3,8)))))
    e,z = q(1,8),q(0)
    base = five(3,pt[0],e,z,z,*pt[1:])
    assert all(mod(a-b) for i,a in enumerate(base.z) for b in base.z[:i])
    assert all(mod(a)==0 for a in (*base.symmetry(),base.balance()[0]))
    pivots = []
    for i,(Z,idx) in enumerate(zip(base.z,(2,0,2,2))):
        mat = -C@base.adapted(0,Z,i).T@C
        pivots.append(mod(mat[idx,idx]))
    assert pivots == [38,72,63,46]
    ep = sp.Symbol("eps")
    columns = []
    for i in range(7):
        point=pt.copy()
        point[i]+=ep
        rod = five(3,point[0],e,z,z,*point[1:])
        skew = rod.symmetry()
        eqs = [skew[k] for k in (1,2,3,4,7,8)]+[rod.balance()[0]]
        columns.append([mod(sp.diff(o,ep).subs(ep,0)) for o in eqs])
    det = sp.Matrix(columns).T.det()%p
    assert det == 66
    print("Winding three, 7 by 7 Jacobian determinant = 66 modulo 73; pivots",pivots)


if __name__ == "__main__":
    skew_sums()
    inner_jacobian()
