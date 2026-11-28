"""Native tests of the all-length second-spin terminal jump and weighted drift."""
import sympy as sp
from flint import arb
from general_index_form import mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def algebra():
    b,y=sp.symbols('b y')
    assert sp.expand((1+y)*(1-b+y*b)-2*y*(1-b*b)**2
                    -(1-y)*(1-b*(1+y))-2*y*b*b*(2-b*b))==0
    R=sp.sqrt(2)
    assert (R-1)*(1-1/R)>2*R/32+sp.Rational(1,1024)
    assert (R-1)/2>(1+R)*R/32+sp.Rational(3,1024)


def native(model):
    h=model.h
    last=model.right_axes[-1]
    assert last.direction==(0,1) and last.complement==(1,0)
    e=last.length
    z=last.f1/e
    S=sum(model.lengths[1:])
    s=S-e
    Y,Z=h+s,h+S
    j1,j2=model.spins
    w1,w2=model.velocities
    beta,g=model.rods[0].upper
    alpha=-model.rods[-1].lower[0]
    rho=model.rods[-1].lower[1]
    gamma=j2*beta
    def zero(v):
        if isinstance(v,arb):
            assert v.contains(0) and v.rad()<arb('1e-55'),v
        else:
            assert not sp.sympify(v).has(sp.Float) and sp.cancel(v)==0,v
    U=j2+z*(j1-alpha*(1+S))
    zero(U-j2*(1+z*(alpha*beta+g-rho)/Z))
    D=Y*(1+s)+gamma
    zero(D*last.f0-e*(U-Y*z*alpha))
    last_idx=len(model.z)-1
    E=(last_idx,model.rods[last_idx].inverse[2])
    L=(0,model.rods[0].inverse[2])
    complement=(0,model.rods[0].inverse[1])
    H=(1,model.rods[1].inverse[2])
    c=-mixed_rows(model,L,E,Z,last_idx)
    comp=-mixed_rows(model,complement,E,Z,last_idx)
    shifted=-mixed_rows(model,H,E,Z,last_idx)-w2*c
    zero(c-1)
    zero(comp-rho)
    zero(Z*shifted-beta-w1*(g-rho))
    zero(w1*U-w1*j2-z*(j2*shifted-gamma*(1-w1*alpha)/Z))
    if len(model.right_axes)==1:
        zero(sum(model.endpoint_residues()[-2:]))
        return
    index=last_idx-1
    Drow=(index,model.rods[index].inverse[2])
    upperY=-mixed_rows(model,H,Drow,Y,index)-w2*z
    zero(-mixed_rows(model,L,Drow,Y,index)-z)
    zero(-mixed_rows(model,complement,Drow,Y,index)-(rho*z-e))
    zero(Y*upperY-Z*shifted*z-w1*e)
    delta=1-alpha*w1
    zero(Z*w1*U-Y*j2*(w1+upperY)+z*gamma*delta)
    zero(s*(1+1/s+gamma/(s*Y))*(w1*last.f0+delta*z)
         -z*((S+1+gamma/Z)*delta-e)-e/Z*j2*(w1+upperY))


def main():
    algebra()
    Q=sp.Rational
    for first in (-1,1):
        for second in (-1,1):
            ring=two_spin_control(first,second)
            verify_signed(ring)
            native(ring)
    single=balanced_ring(Q(1,2),Q(3,4)+Q(4,3))
    verify_signed(single)
    native(single)
    for lengths in (('1/2','1/3','2/5'),('3/7','1/5','1/6','1/4','2/5')):
        axes=[Axis(((0,1),(1,0))[i%2],((1,0),(0,1))[i%2],Q(v)) for i,v in enumerate(lengths)]
        model=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(model)
        native(model)
    for model in certified_returning_controls():
        native(model)
    print("Terminal weighted-jump and horizon projection identities verified on balanced four-rod rings,")
    print("signed static six- and eight-rod controls, and three certified two-spin six-rod cubes.")


if __name__=='__main__':
    main()
