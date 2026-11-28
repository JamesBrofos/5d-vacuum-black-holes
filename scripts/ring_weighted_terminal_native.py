"""Check the terminal distance-weighted Cauchy factors before imposing balance."""
import numpy as np
import sympy as sp
from flint import arb
from general_index_form import mixed,mixed_rows
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_terminal_cross_kernel import seven_controls,certified_returning_controls


def verify(model,check):
    a,E=model.right_axes[-2:]; z=E.f1/E.length
    h,Y,Z=model.h,model.z[-2],model.z[-1];e=Z-Y;s=Y-h
    n=len(model.z);irs=(n-2,n-1,n); v=np.array((1,-a.direction[1],-1),dtype=object)
    def raw(x):
        if isinstance(x,sp.Rational) and check is check_arb:
            return arb(int(x.p))/int(x.q)
        return x
    W=(n,model.rods[n].inverse[2]+model.velocities[0]*model.rods[n].inverse[0])
    def self(i):
        return raw(mixed_rows(model,W,W,model.z[i],i))
    def beta(i):
        return sum(v[j]*v[k]*raw(mixed(model,jr,kr,model.z[i],i))
                   for j,jr in enumerate(irs) for k,kr in enumerate(irs))
    def cross(i):
        return sum(v[j]*raw(mixed_rows(model,W,(jr,model.rods[jr].inverse[2]),model.z[i],i))
                   for j,jr in enumerate(irs))
    eligible=range(2,n-2)
    U=sum((Y-model.z[i])*self(i)/model.z[i] for i in eligible)
    F=sum(model.z[i]*(Y-model.z[i])*beta(i) for i in eligible)
    G=sum((Y-model.z[i])*cross(i) for i in eligible)
    m=-mixed(model,0,2,Z,n-1)
    res=model.endpoint_residues()
    upper,lower=-2*res[-2],2*res[-1]
    w=model.velocities[0]**2
    ell,hm=-2*res[0],-2*res[1]
    check(U-(Y*(w+ell*hm)-(1-w)+e*m*m/(Z*lower)))
    check(F-(e*(Z*(lower-upper*z*z)-e*(1-z*z))-h*s*beta(1)))
    check(G-e*(1-m))
    assert U>=0 and F>=0
    if len(eligible)==1:
        check(U*F-G*G)
    elif check is check_arb:
        assert U*F-G*G>0
    else:
        assert U*F-G*G>=0


def main():
    Q=sp.Rational
    for count in (3,5,7):
        axes=[Axis((i%2,1-i%2),(1-i%2,i%2),Q(i+1,3*i+5)) for i in range(count)]
        m=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(m)
        verify(m,check_sympy)
    for m in certified_returning_controls():
        verify(m,check_arb)
    for tag,m in seven_controls():
        verify(m,check_arb)
        print(tag, "strictly positive native Cauchy slack.")
    print("Both weighted native sums and their mixed moment agree on all eight signed controls.")


if __name__=='__main__':
    main()
