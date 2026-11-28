"""Exact constants and native six-rod identities for the finite-size spin bound."""
import sympy as sp

from ring_exterior_duality import check_arb
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls
from general_index_form import mixed, mixed_rows


def algebra():
    S,s,h,gamma=sp.symbols('S s h gamma', positive=True)
    Z=S+h
    u=1+gamma/Z
    p=1+u/S
    assert sp.cancel(1-(S-s)*(1-1/p)-(u*(1+s)-S*gamma/Z)/(S+u))==0
    Y=h+s
    W2=Y*Y*(1+1/s+gamma/(s*Y))
    assert sp.cancel(W2-Y**2-(s+2*h+gamma)-(h*h+h*gamma)/s)==0
    Q=sp.Rational
    assert Q(17,16)*Q(5,4)**3/2<2
    assert 2*(Q(4,16**2)+Q(3,64))==Q(1,8)
    assert Q(1,8)+Q(12,16**2)<Q(4,15)
    thin=balanced_ring(Q(1,10),Q(99,100)+Q(100,99))
    assert thin.right_axes[0].length>16 and not any(thin.balance())
    for ring in (thin,two_spin_control()):
        assert len(ring.axis_corners())==1


def native():
    for ring in certified_returning_controls():
        axis,D,E=ring.right_axes
        d,b,e=[a.length for a in (axis,D,E)]
        S=d+b+e
        h,j2=ring.h,ring.spins[1]
        w1,w2=ring.velocities
        beta=ring.rods[0].upper[0]
        gamma=j2*beta
        end=len(ring.rods)-1
        R=(end,ring.rods[end].inverse[2])
        V=(end,R[1]+w1*ring.rods[end].inverse[0])
        Z,pole=ring.z[-1],len(ring.z)-1
        r=ring.endpoint_residues()
        q=-2*r[-2]
        m=mixed_rows(ring,R,V,Z,pole)
        w=(1,ring.rods[1].inverse[2])
        c_w=-mixed_rows(ring,(0,ring.rods[0].inverse[2]),w,Z,pole)+w2*mixed(ring,0,0,Z,pole)
        z,t=E.f1/e,D.f1/b
        check_arb(m-(e-b*(1-z)*t)/(b+e))
        check_arb(S*(m-1/q)-(h+w2*j2)/q-j2*c_w)
        assert t*t/(2*r[-3])<1
        T=-4*r[0]*r[2]
        assert T>0
        check_arb(j2*j2-T*gamma*(h+gamma))
    print('Six-rod original rows, endpoint constants, and the long balanced four-rod ring passed.')


if __name__=='__main__':
    algebra()
    native()
