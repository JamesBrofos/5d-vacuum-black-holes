"""Verify the shifted horizon readout, pressure comparison, and two strict six-rod thresholds."""
import sympy as sp

from general_index_form import mixed, mixed_rows
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def native(model, check):
    H,L=1,0
    first=2
    up0=model.rods[L].upper[0]
    j1,j2=model.spins
    w1,w2=model.velocities
    gamma=j2*up0
    h=model.h
    eps=h+j2*w2
    res=model.endpoint_residues()
    T=(-2*res[0])*(2*res[2])
    check(j2**2-T*gamma*(h+gamma))
    sq=[]
    for i in model.axis_corners():
        y=model.z[i]
        ss=y-h
        c2=-mixed(model,L,L,y,i)
        bc=-mixed(model,L,H,y,i)
        W2=-mixed(model,H,H,y,i)-2*w2*bc+w2*w2*c2
        m=-mixed(model,L,first,y,i)
        check(ss*m-(ss+eps)*c2-j2*(bc-w2*c2))
        sq.append(W2)
    check(sum(sq)-(1+2*res[1]-w1*w1-T*(w2-up0)**2))
    if len(sq)==3:
        D,E=model.right_axes[-2:]
        y=model.z[-2]
        check(-mixed(model,L,first,y,len(model.z)-2)+(D.f1/D.length)*(E.f1/E.length))


def algebra():
    z,C,S,s,h,g=sp.symbols('z C S s h g',positive=True)
    Y,Z=h+s,h+S
    f=(1-z)*(C+z)**2/z
    assert sp.cancel(sp.diff(f,z)*z**2/(C+z)-(z-2*z*z-C))==0
    assert sp.cancel(Z*Y/S+g*(1+Y/S)-g*(1+Z+Y)-
                     (Y*(Z/S-g)+g*(Y/S-Z)))==0
    Q=sp.Rational
    assert Q(128,147)<Q(7,8) and Q(16,45)>Q(5,16)
    assert (sp.sqrt(Q(16,15))+Q(1,2))**2<3
    assert 1-Q(7,8)*Q(2,3)/Q(5,4)==Q(8,15)


if __name__=='__main__':
    algebra()
    Q=sp.Rational
    for m in (balanced_ring(Q(1,2),Q(25,12)),*(two_spin_control(a,b) for a in (-1,1) for b in (-1,1))):
        native(m,check_sympy)
    for m in certified_returning_controls():
        native(m,check_arb)
    print('Six-rod exclusion constants, shifted horizon readouts, and ring controls passed.')
