"""The right exterior row R+omega_1 t, including its two horizon values."""
import sympy as sp
from flint import arb

from general_index_form import mixed, mixed_rows
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def moments(model, check):
    j1, j2 = model.spins
    omega = model.velocities[0]
    h = model.h
    beta = model.rods[0].upper[0]
    gamma = j2*beta
    end = len(model.rods)-1
    time = (end, model.rods[end].inverse[0])
    right = (end, model.rods[end].inverse[2])
    V = (end, right[1]+omega*time[1])
    nodes = list(model.axis_corners())
    x = [model.z[i] for i in nodes]
    u = [mixed_rows(model,V,V,y,i) for i,y in zip(nodes,x)]
    m = [mixed_rows(model,right,V,y,i) for i,y in zip(nodes,x)]
    check(sum(u)+omega**2-1)
    check(sum(m)-1)
    check(sum(y*(v-z) for y,v,z in zip(x,m,u))+
          omega**2*(1-h-gamma)-j1*omega)
    for i in (0,1):
        check(mixed_rows(model,V,V,model.z[i],i))
    ell,Hminus,Hplus,Rminus = [s*r for s,r in zip((-2,-2,2,2),model.endpoint_residues()[:4])]
    a = sum((1+1/y)*v for y,v in zip(x,u))-1
    b = sum((1+1/(y-h))*v for y,v in zip(x,u))-1
    check((a-ell*Hminus)*gamma)
    check(b-Hplus*Rminus)
    check(a-ell*Hminus)
    check(a*b-ell*Hplus*Hminus*Rminus)
    c = [-mixed(model,0,0,y,i) for i,y in zip(nodes,x)]
    T = ell*Hplus
    check(gamma*sum(v/y for y,v in zip(x,c)) - (T-h*ell-h*omega**2/Hminus))
    check((h+gamma)*sum(v/(y-h) for y,v in zip(x,c)) -
          (T-gamma*T-omega**2*j2**2/(h*Rminus)))
    return a,b


def main():
    Q=sp.Rational
    for ring in (balanced_ring(Q(1,2),Q(3,4)+Q(4,3)),
                 *(two_spin_control(i,j) for i in (-1,1) for j in (-1,1))):
        moments(ring,check_sympy)
    for ring in certified_returning_controls():
        moments(ring,check_arb)
    print('Exterior interpolation and the first ordinary moments passed at four-rod and returning six-rod controls.')


if __name__=='__main__':
    main()
