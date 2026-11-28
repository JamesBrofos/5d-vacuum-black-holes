"""Existence and strict signatures for the finite E-collision attaining 3/5."""

from itertools import combinations
from math import comb

import sympy as sp

from five_rod_collision import Q, control, taylor, variables, z
from five_rod_system import C


def check():
    m = control(True,False)
    base = dict(zip(variables,(-Q(7,64),0,Q(7,64),-Q(1,2),-Q(7,64),Q(1,2))))
    selected = (1,2,3,4,7,8)
    S = m.symmetry()
    assert all(taylor(e)==0 for e in S)
    first = sp.Matrix([taylor(S[i],1) for i in selected])
    assert first.subs(base) == sp.zeros(6,1)
    assert first.jacobian(variables).subs(base).det() == Q(4,63)
    pivots=[]
    for i,(y,p) in enumerate(zip(m.z,(2,0,2,2))):
        pole = -C@m.adapted(0,y,i).T@C
        pivots.append(taylor(pole[p,p]).subs(base))
    assert pivots == [Q(1,4),-1,Q(3,8),Q(3,8)]
    spectral=m.diagonal_spectral_residues()
    ends=[sp.expand(a.subs(base) if hasattr(a,'subs') else sp.sympify(a)) for a in m.z]
    def leading(v):
        p=sp.Poly(v,z)
        if p.is_zero:
            return None
        (degree,),co=p.terms()[-1]
        return degree,co
    orders=[]
    for i,row in enumerate(spectral):
        # taylor verifies pole removability for arbitrary slope variables, then
        # we evaluate at their IFT base values. Z3−Z4 is identically −z.
        residues=[taylor(a).subs(base) for a in row]
        L=[leading((ends[i-1] if i else ends[0])-Z) for Z in ends]
        R=[(0,(-1 if i==0 else 1))]*4 if i in (0,4) else [leading(ends[i]-Z) for Z in ends]
        for k in range(4):
            terms=[]
            for j,res in enumerate(residues):
                factors=[m for m in range(4) if m!=j]
                for selected_right in combinations(factors,k):
                    v=[R[m] if m in selected_right else L[m] for m in factors]
                    if any(q is None for q in v):
                        continue
                    terms.append((sum(q[0] for q in v),sp.prod(q[1] for q in v)*res))
            degree=min(p for p,c in terms)
            sign=(-1)**(4-i)*(-1 if i==1 else 1)
            coeff=sign*sum(v for p,v in terms if p==degree)/comb(3,k)
            assert coeff>0,(i,k,degree,coeff)
            orders.append(degree)
    print("Jacobian 4/63; all 20 leading signed Bernstein coefficients positive.")
    print("Orders by rod:",orders)


if __name__ == "__main__":
    check()
