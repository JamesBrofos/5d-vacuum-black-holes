"""Inner-corner time readings and the doubled smaller side at zero projected angular momentum."""
from flint import arb
import sympy as sp

from ring_exterior_duality import check_arb
from ring_family import balanced_ring,two_spin_control
from general_rod_system import verify_signed
from ring_split_horizon_time_projection import control
from ring_native_reversal import reverse
from ring_one_sided_reconstruction import spatial_jump


def verify(model):
    H=model.horizon
    d,Y=model.z[H-1:H+1]
    h=Y-d
    x,z=model.z[H-2],model.z[H+1]
    l,e=d-x,z-Y
    p=model.endpoint_residues()
    left_out,left_in=-2*p[2*H-4],2*p[2*H-3]
    right_out,right_in=-2*p[2*H+2],2*p[2*H+3]
    vl=(h+l)*model.time_measure('right')[H-2][1]
    vr=(h+e)*model.time_measure('left')[1][1]
    kl,kr=(h+l)*left_out,(h+e)*right_in
    v=model.left_axes[-1].direction
    sigmasq=sum(j*j for j in model.spins)/sum(a*a for a in v)
    check_arb(sigmasq-vl*kl)
    check_arb(sigmasq-vr*kr)
    tau_prod=(sigmasq/(kl*kr))**2
    # Send both unequal pivot ratios with their native positions.
    left_ratio,right_ratio=left_out/left_in,right_in/right_out
    D=h+l+e
    assert tau_prod < (vr/left_ratio+vl/right_ratio)/(1+h/D+(h+l)/vr+(h+e)/vl)
    if len(model.left_axes)==2:
        A,B=model.left_axes
        assert A.direction[0]==1
        a=A.direction[1]
        b,n=B.direction
        turn=n-a*b
        assert abs(turn)==1
        zeta=-spatial_jump(A)[1]/A.length
        jl=sum(c*j for c,j in zip(A.direction,model.spins))
        P0,P=-2*p[0],2*p[1]
        beta=model.rods[0].upper[0]
        # The general off-balance outer identity uses the incoming/outgoing ratio:
        # the mixed moment reads the outgoing pivot P0 even in that case.
        check_arb(Y*P0*beta-model.spins[1]-zeta*jl)
        check_arb((Y*P0*beta)**2-sigmasq*(b-turn*zeta)**2)
        check_arb(jl*jl-sigmasq)


if __name__=='__main__':
    for kind,key in [('two','2,-1,0'),('three','1,-1,0')]:
        m=control(kind,key)
        verify(m)
        verify(reverse(m))
    Q=sp.Rational
    assert Q(2,3)*(Q(2,3)+Q(1,7))==Q(34,63)<Q(8,9)
    for m in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(m)
        assert len(m.axis_corners())==1 and not any(m.balance())
    print('Inner time product and two-axis spin readings passed in both orientations.')
