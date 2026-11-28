"""Residues of the exterior angular minor at every ordinary corner."""
import sympy as sp
from flint import arb

from general_index_form import mixed, mixed_rows
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def ordinary_minor(model,check,probe):
    end=len(model.rods)-1
    R=(end,model.rods[-1].inverse[2])
    omega=model.velocities[0]
    V=(end,R[1]+omega*model.rods[-1].inverse[0])
    w=omega**2
    h=model.h
    J=model.spins[1]
    check(mixed_rows(model,R,R,probe)*mixed_rows(model,V,V,probe)-
          mixed_rows(model,R,V,probe)**2+w*mixed(model,0,0,probe))
    ids=list(model.axis_corners())
    X=[model.z[i] for i in ids]
    C=[-mixed(model,0,0,y,i) for i,y in zip(ids,X)]
    rr=[mixed_rows(model,R,R,y,i) for i,y in zip(ids,X)]
    u=[mixed_rows(model,V,V,y,i) for i,y in zip(ids,X)]
    m=[mixed_rows(model,R,V,y,i) for i,y in zip(ids,X)]
    residues=model.endpoint_residues()
    Hminus=-2*residues[1]
    Rminus=2*residues[3]
    def square(i,j):
        return rr[i]*u[j]+rr[j]*u[i]-2*m[i]*m[j]
    for i,y in enumerate(X):
        pressure=model.corner_product(ids[i])
        lhs=sum(square(i,j)/(y-x) for j,x in enumerate(X) if j!=i)
        rhs=w*((1-pressure)*C[i]+u[i]*(1/(Hminus*y)-J**2/(h**2*Rminus*(y-h))))
        check(lhs-rhs)
    if len(X)>1 and model.right_axes[-1].direction==(0,1):
        r=2*residues[2*ids[-2]+1]
        q=2*residues[-1]
        check(square(-2,-1)-q*r*w*model.right_axes[-1].f0**2)


if __name__=='__main__':
    rat=sp.Rational
    for model in (balanced_ring(rat(1,2),rat(25,12)),*(two_spin_control(a,b) for a in (-1,1) for b in (-1,1))):
        ordinary_minor(model,check_sympy,sp.Symbol('y'))
    for model in certified_returning_controls():
        ordinary_minor(model,check_arb,arb(-2))
    print('Native rational minor, every ordinary simple-pole energy and terminal minor passed.')
