"""Spin in a finite angular direction and the time mass beyond its lower endpoint."""
import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_index_form import mixed, mixed_rows
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import balanced_ring,two_spin_control
from ring_split_horizon_time_projection import control
from ring_native_reversal import reverse
from ring_one_sided_reconstruction import spatial_jump


def verify(g,check):
    H=g.horizon
    Y=g.z[H]
    times=g.time_measure('right')
    res=g.endpoint_residues()
    for i,axis in enumerate(g.left_axes,1):
        spin=sum(a*b for a,b in zip(axis.direction,g.spins))
        angular=g.rods[i].inverse[2]
        def to_native(value):
            if check is check_arb and isinstance(value,sp.Rational):
                return arb(int(value.p))/int(value.q)
            return value
        def mixed_time(k):
            return to_native(mixed_rows(g,(0,g.rods[0].inverse[0]),(i,angular),g.z[k],k))
        C=axis.direction[1]**2-axis.direction[0]**2
        C+=sum(to_native(mixed(g,i,i,g.z[k],k)) for k in range(i))
        if i==1:
            check(C-(2*res[1]+axis.direction[1]**2-1))
        if i==2:
            A=g.left_axes[0]
            aa=A.direction[1]
            assert A.direction[0]==1
            p,n=axis.direction
            turn=n-aa*p
            z=-spatial_jump(A)[1]/A.length
            check(C-(n*n-p*p+2*res[1]*(p-turn*z)*(p-turn*z)+2*res[3]))
            s,d=A.length,g.z[H-1]
            l=d-s
            shape=s*s*((1+aa*z)*(1+aa*z)-z*z)+(2*res[1]*z*z+2*res[0])*d*Y
            shape+=(2*res[3]+2*res[2]*(turn*p-z)*(turn*p-z))*l*(Y-s)
            # Derivative of the relation on the original B row, before orienting it by turn.
            derivative=(1,turn*p,-turn)
            tail=0
            for k in range(2,len(g.z)):
                if k in (H-1,H):
                    continue
                x=g.z[k]
                gamma=-sum(derivative[a]*derivative[b]*to_native(mixed(g,a,b,x,k))
                           for a in range(3) for b in range(3))
                tail+=(d-x)*(Y-x)*gamma
            check(shape-tail)
        late=range(i,H)
        total=-sum(mixed_time(k) for k in late)
        check(spin+sum((Y-g.z[k])*mixed_time(k) for k in late))
        ang=sum(-to_native(mixed(g,i,i,g.z[k],k)) for k in range(i,len(g.z)) if k!=H)
        norm=1+sum(val for _,val in times)
        check(C-ang+total*total/norm)
        short=sum((Y-g.z[k])*times[k][1] for k in late)
        den=1+sum(times[k][1] for k in range(i))
        bound=C*(short*short/den+sum((Y-g.z[k])**2*times[k][1] for k in late))
        coarse=C*(short*short/den+(Y-g.z[i])*short)
        if check is check_arb:
            if not bound>spin*spin:
                # At exact projected cancellation either factor may contain signed rounding error.
                check(spin)
                check(bound)
            gap=C*sum((Y-g.z[k])*(g.z[k]-g.z[i])*times[k][1] for k in late)
            check(coarse-bound-gap)
        else:
            assert coarse>=bound>=spin**2


def main():
    Q=sp.Rational
    verify(alternating([Q(1,3),Q(2,5),Q(2,9)],[Q(5,9),Q(1,2)]),check_sympy)
    rotation=GeneralRodSystem([Axis((1,0),(0,1),Q(9,25),Q(1,5),Q(0))],
                              [Axis((0,1),(1,0),Q(1),Q(0),Q(0))],(Q(1),Q(0)),(Q(4,5),Q(0)))
    verify_signed(rotation)
    verify(rotation,check_sympy)
    for kind,key in [('two','2,-1,0'),('three','1,-1,0'),('two','1,-1,1')]:
        model=control(kind,key)
        verify(model,check_arb)
        verify(reverse(model),check_arb)
    for ring in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(ring)
        verify(reverse(ring),check_sympy)
        assert len(ring.axis_corners())==1 and not any(ring.balance())
    print("Every left finite spin moment, Gram budget and explicit first two prefixes passed.")


if __name__=="__main__":
    main()
