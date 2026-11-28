"""Native first-axis and terminal bounds entering the all-count span obstruction."""

from fractions import Fraction as F
import sympy as sp
from flint import arb

from general_index_form import mixed
from ring_exterior_duality import check_arb, check_sympy


def nonnegative(value, exact):
    if exact:
        assert value >= 0
    elif value.contains(0):
        check_arb(value)
    else:
        assert value > 0


def native(model, exact=False):
    compare=check_sympy if exact else check_arb
    H=model.horizon
    s=model.z[1]
    d,Y=model.z[H-1:H+1]
    Z=model.z[-1]
    l,W,e=d-s,Z-d,Z-Y
    q=model.endpoint_residues()
    P0,P,r0,r,R0,R=-2*q[0],2*q[1],-2*q[2],2*q[3],-2*q[-2],2*q[-1]
    assert model.left_axes[0].direction==(1,0) and P>1
    E=sum((Y-x)*a for x,a in model.time_measure('right'))
    M=sum((w-d)*b for w,b in model.time_measure('left'))
    beta=model.rods[0].upper[0]
    alpha=-model.rods[-1].lower[0]
    E0=Y*P0*beta*beta
    U=W*R*alpha*alpha
    j=model.spins[0]
    N=len(model.rods)-1
    right=sum((model.z[i]-d)*mixed(model,N,N,model.z[i],i) for i in range(H,N-1))
    cap=d*(P-1)**2/P-l*r0+l-W*R+W*(P-1)
    nonnegative(cap-right,exact)
    assert cap < (d+W)*P-l*r0-W*R
    nonnegative((M-U)*right-(j-W*R*alpha)**2,exact)
    tail=E-E0
    nonnegative(tail*(P-1)*(Y-s+tail/(1+P0*beta*beta))-j*j,exact)

    p2=d*d*P0*P
    L2=l*l*r0*r
    K2=W*W*R0*R
    lam=l/(l+W)
    nonnegative(L2-l*l-l-lam*(1+W/d)*(p2-d*d-d),exact)
    assert e/W*K2 > W/Z*E0+(1-lam)*(E-E0)
    assert e/W*K2 > W/Z*E
    compare(p2-d*d-d-sum(d*(w-d)*b/w for w,b in model.time_measure('left')))
    print(f'{len(model.rods)} rods, terminal residual angular cost {right}, cap {cap}')


def arithmetic():
    m=sp.symbols('m')
    assert sp.expand(4*m*(1-m-m*m)-(1-m)-(1-2*m)*(2*m*m+3*m-1))==0
    assert 4*F(2,7)**3 < F(1,9)
    assert F(2,7)<F(27,50)**2 and sum(F(27,50)**i for i in (1,2,3)) < 1
    assert 2*F(2,7)**2+3*F(2,7)-1==F(1,49)
    assert F(1,3)**2/(1-F(1,3)-F(1,3)**2)==F(1,5)
    assert F(2,7)>F(1,2)**2 and F(7,10)**2<F(1,2)
    assert F(1,3)<F(3,5)**2
    assert F(3,14)*(F(3,14)+F(3,25))<F(2,7)**2
    z=sp.symbols('z',positive=True)
    t=1-z+1/(1-z)
    d=(1-z)/(z*(t+z))
    h=d*(t-2+z)
    assert sp.cancel(d+h-(1-z)/(z*(2-z)))==0
    assert sp.limit(d+h,z,1,dir='-')==0


if __name__=='__main__':
    from general_balanced_corner_controls import alternating
    from general_rod_system import verify_signed
    from ring_family import balanced_ring,two_spin_control
    from ring_native_reversal import reverse
    from ring_seven_projection_gap import positive_control
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    from ring_target_lattice import rational_frame_witness
    arithmetic()
    for key in ('2,-1,-1','2,-1,0'):
        native(control('three',key))
    native(positive_control())
    native(rotating_eight())
    Q=sp.Rational
    native(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),
                       (Q(2,9),Q(5,8),Q(4,11))),exact=True)
    for model in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control(),rational_frame_witness()):
        verify_signed(model)
        assert not any(model.balance())
