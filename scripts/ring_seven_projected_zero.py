"""Weighted angular return and cancellation readings on the split two-plus-two diagram."""
import sympy as sp
from flint import arb

from general_index_form import mixed
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb
from ring_family import balanced_ring,two_spin_control
from ring_split_horizon_time_projection import control
from ring_one_sided_reconstruction import spatial_jump
from ring_native_reversal import reverse


def verify(g):
    A,D=g.left_axes
    E,C=g.right_axes
    b=D.direction[0]
    assert A.direction==(1,0) and D.direction==E.direction==(b,1)
    c=C.direction[0]
    assert abs(c-b)==1
    p=g.endpoint_residues()
    s,d,Y,w,Z=g.z[1:]
    h,l,W=Y-d,d-s,Z-d
    P,r,q=2*p[1],-2*p[2],2*p[-1]
    alpha=-g.rods[-1].lower[0]
    t=g.time_measure('left')
    U=(Z-d)*t[-1][1]
    R=(w-d)*t[-2][1]
    V=(Y-s)*g.time_measure('right')[1][1]
    RR=len(g.rods)-1
    ra=lambda i:mixed(g,RR,RR,g.z[i],i)
    aa=lambda i:mixed(g,1,1,g.z[i],i)
    residue=lambda i:ra(i)+aa(i)
    check_arb(d*(P-1)**2/P-l*(r-ra(1))-sum((g.z[i]-d)*residue(i) for i in (3,4,5)))
    sig=g.spins[0]
    mZ=W*q*alpha
    diff=sig-mZ
    check_arb(diff*diff-R*(w-d)*ra(4))
    rright=2*p[9]
    check_arb(sig*sig-(w-d)*rright*R)
    check_arb(sig*sig-(Y-s)*r*V)
    mirror=reverse(g)
    last_jump=-spatial_jump(mirror.left_axes[0])[1]/mirror.left_axes[0].length
    check_arb(diff*diff-last_jump*last_jump*sig*sig)
    fraction=l/(l+W)
    assert (Y-s)**2*r*2*p[3]>fraction*(U+R)
    assert W*W*q*(-2*p[-2])>(1-fraction)*V


def scalar():
    k,t=sp.symbols('k t')
    x=t-1
    # Cross-multiply the strict lower pressure and upper angular bounds on v.
    costs=(t+k)*(x*x+k*(t+1+k))-k*(1+t*t*(t+k))
    assert sp.expand(costs-(k*k*(k+2-x*x)+(1-k)*t*x*x))==0
    assert sp.Rational(1,7)<1


if __name__=='__main__':
    scalar()
    for key in ('2,-1,0','2,1,0'):
        verify(control('two',key))
    Q=sp.Rational
    for ring in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(ring)
        assert len(ring.axis_corners())==1 and not any(ring.balance())
    print('Both seven-rod turns and the normalized scalar factorization passed.')
