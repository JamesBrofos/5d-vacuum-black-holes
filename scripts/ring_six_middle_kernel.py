"""Contract the three middle axes on the two earlier horizon residues."""
from itertools import product
import numpy as np
import sympy as sp
from general_index_form import mixed
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_partial_interval import certified_returning_controls


def native(model, check):
    first,D,E=model.right_axes
    d,b,e=[v.length for v in (first,D,E)]
    a=D.direction[1]
    t,z=D.f1/b,E.f1/e
    h=model.h
    X,Y,Z=model.z[-3:]
    m=(e-b*(a-z)*t)/(b+e)
    p1,lD,pD,lE,q=(
        v*sgn for v,sgn in zip(model.endpoint_residues()[4:-1],(-2,2,-2,2,-2)))
    ids=(2,3,4)
    earlier=np.array([[sum(mixed(model,i,j,model.z[k],k) for k in (0,1)) for j in ids]
                      for i in ids],dtype=object)
    def outer(row):
        return np.outer(row,row)
    formula=(outer((0,1,0))-outer((1,a,1))
             +p1*outer((1,0,0))-lD*outer((0,1,-t))
             +pD*outer((-t,1,0))-lE*outer((0,0,1))+q*outer((m,a-z,1)))
    for g,n in zip(formula.flat,earlier.flat):
        check(g-n)
    def vector(y):
        return np.array([y-X,b*t,Y-y],dtype=object)
    def phi(i,j):
        return vector(i)@earlier@vector(j)
    for i,j in product((0,h,Y,Z),repeat=2):
        check(phi(i,j)-(b*b*(t*t-(1+a*t)**2)
                  +(p1-lD*t*t)*(i-X)*(j-X)
                  -(lE-pD*t*t)*(i-Y)*(j-Y)+q*(1-m)**2*(i-Z)*(j-Z)))
    check(phi(0,h))
    L0=(earlier@vector(0))[0]
    Lh=(earlier@vector(h))[0]
    res=model.endpoint_residues()
    check(L0**2-2*res[3]*phi(0,0))
    check(Lh**2-2*res[1]*(model.spins[1]/h)**2*phi(h,h))
    # Signed rank at most two at the two original horizon poles.
    aa,bb,cc=earlier[0]
    dd,ee,ff=earlier[1]
    gg,hh,ii=earlier[2]
    check(aa*(ee*ii-ff*hh)-bb*(dd*ii-ff*gg)+cc*(dd*hh-ee*gg))


def algebra():
    b,e,a,z,t=sp.symbols('b e a z t')
    m=(e-b*(a-z)*t)/(b+e)
    y=sp.symbols('y')
    rows=sp.Matrix([[-1/y,0],[0,1],[-1/(y-b),b*t/(y-b)]])
    assert (rows.T*sp.Matrix([y,b*t,b-y])).applyfunc(sp.cancel)==sp.zeros(2,1)
    assert sp.cancel(m*(b+e)+b*t*(a-z)-e)==0
    x1,x,y,q,w,k,A=sp.symbols('x1 x y q w k A',positive=True)
    B=1-z*z
    assert sp.expand((z*A-k*t)**2-(A*A+(q-1)*x1+k*t*t)*(k-B)
                     -((1-k)*A*A-2*z*k*A*t+k*B*t*t-(q-1)*x1*(k-B)))==0


if __name__=='__main__':
    algebra()
    Q=sp.Rational
    axes=[Axis((0,1),(1,0),Q(1,4)),Axis((1,0),(0,1),Q(1,3)),Axis((0,1),(1,0),Q(1,5))]
    model=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
    verify_signed(model)
    native(model,check_sympy)
    for model in certified_returning_controls():
        native(model,check_arb)
    print("Middle three-axis residue matrix, signed squares and horizon kernel contractions pass on")
    print("the exact signed static diagram and all three certified rotating six-rod controls.")
