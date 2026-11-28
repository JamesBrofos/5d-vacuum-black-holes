"""The intermediate angular reading on a three-axis side at projected-spin cancellation."""
import sympy as sp

from general_index_form import mixed
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb
from ring_family import balanced_ring,two_spin_control
from ring_split_horizon_time_projection import control


def verify(g):
    A,B,D=g.left_axes
    assert A.direction==(1,0) and D.direction==g.right_axes[0].direction
    b,c=D.direction[0],B.direction[0]
    assert abs(c-b)==1 and B.direction[1]==D.direction[1]==1
    p=g.endpoint_residues()
    s,t,d,Y,Z=g.z[1:]
    h,W,l=Y-d,Z-d,d-s
    r,r1,q=-2*p[2],-2*p[4],2*p[-1]
    P=2*p[1]
    ti=g.time_measure('right')
    Beta=g.rods[0].upper[0]
    tau=A.f0-Beta*A.f1/s
    V=(Y-s)*ti[1][1]
    T=(Y-t)*ti[2][1]
    U=W*g.time_measure('left')[-1][1]
    sigma=g.spins[0]
    m=(Y-s)*r*tau
    check_arb(sigma-W*q*(-g.rods[-1].lower[0]))
    check_arb(sigma*sigma-T*(Y-t)*r1)
    Ridx=len(g.rods)-1
    rr=lambda i:mixed(g,Ridx,Ridx,g.z[i],i)
    aa=lambda i:mixed(g,1,1,g.z[i],i)
    amt=-aa(2)/r1
    diff=sigma-m
    check_arb(diff*diff-sigma*sigma*amt)
    check_arb(diff*diff+T*(Y-t)*aa(2))
    budget=-(Y-s)*(aa(1)+rr(1))-(Y-t)*(aa(2)+rr(2))+(Z-Y)*(rr(5)+aa(5))-h*(rr(3)+aa(3))
    check_arb(Y*(P-1)**2/P-budget)
    assert amt<(P-1)*(1/r1+T*T/(sigma*sigma*(1+ti[0][1])))
    share=l/(l+W)
    assert (Y-s)**2*r*2*p[3]>share*U
    assert W*W*q*(-2*p[-2])>(1-share)*(V+T)


if __name__=='__main__':
    for key in ('1,-1,0','2,-1,0','2,1,0'):
        verify(control('three',key))
    Q=sp.Rational
    for ring in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(ring)
        assert len(ring.axis_corners())==1 and not any(ring.balance())
    print('The two distinct finite angular spins and the intermediate reading passed on all three controls.')
