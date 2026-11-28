"""Check the arbitrary-list spin selector, repeated-axis cost and scalar estimates."""

from fractions import Fraction as F
import sympy as sp
from flint import arb

from general_index_form import mixed
from ring_exterior_duality import check_arb, check_sympy


def native(model, exact=False):
    compare = check_sympy if exact else check_arb
    zero = sp.S.Zero if exact else arb(0)
    first = model.left_axes[0]
    assert first.direction == (1,0) and first.complement == (0,1)
    H = model.horizon
    s = model.z[1]
    d,Y = model.z[H-1:H+1]
    h, l, Z = Y-d,d-s,model.z[-1]
    P0,P,r0,r = [f*v for f,v in zip((-2,2,-2,2),model.endpoint_residues())]
    assert P > 1
    z = first.f1/s
    tau = first.f0 - model.rods[0].upper[0]*z
    j1,j2 = model.spins
    left = model.time_measure('right')
    right = model.time_measure('left')
    E = sum((Y-node)*mass for node,mass in left)
    M = sum((node-d)*mass for node,mass in right)
    compare(E+M+h-1)
    slack = M*M-j1*j1+sum((node-d)**2*mass for node,mass in right)
    compare(slack-E*E+j2*j2-sum((Y-node)**2*mass for node,mass in left))
    angular = 1/r0+tau*tau-z*z-1/(P-1)
    spin_norm = slack-j1*j1/(P-1)
    cross = tau*(E+Y-s)+z*j2-j1/(P-1)
    margin = angular*spin_norm-cross*cross
    if exact:
        assert margin >= 0 and angular >= 0 and spin_norm >= 0
    else:
        assert margin > 0 and angular > 0 and spin_norm > 0

    angular_cost = sum(((Y-model.z[i])*(-mixed(model,1,1,model.z[i],i))
                        for i in range(2,H)),zero)
    m_s = (Y-s)*r0*tau
    tail_mass = sum(((Y-node)*mass for node,mass in left[2:]),zero)
    spin_cost = tail_mass*angular_cost-(j1-m_s)**2
    assert Z*P-l*r0 > angular_cost
    if exact:
        assert spin_cost >= 0
    elif not spin_cost.contains(0):
        assert spin_cost > 0
    else:
        compare(spin_cost)

    pressure_difference = d*d*P0*P-l*l*r0*r
    source = s*(d+l+1+sum((node-d)**2*mass/(node*(node-s)) for node,mass in right))
    compare(pressure_difference-source)
    if not exact:
        print(f'{len(model.rods)} rods, spin-selector margin {float(margin):.8g}, '
              f'angular cost {float(angular_cost):.8g} below {float(Z*P-l*r0):.8g}')


def constants():
    # All constants in the finite comparison below use rational inequalities.
    floor = F(1,10**60)
    assert floor < F(1,100)
    assert F(8,7) < 2 and 1-2*floor>F(49,50)
    assert F(1,7)+F(8,7)<F(49,50)*4
    assert F(8)*2/F(49,50) + 16*floor/F(49,50)**2 + 4 < 30
    assert 66*floor < F(5,10**20)**3
    assert 2*F(5,10**20)+floor < F(4,10**10)**2
    assert 2*F(4,10**10) < F(1,10**9)
    assert F(1,10**9)+F(1,30000) < F(1,20000)
    assert F(1,10**9) < F(1,30000)**2
    assert F(12)/F(49,50) < 13
    assert F(2)/F(49,50) < 3
    assert 39 + 12*floor < 40
    assert F(40,10000)+6*floor < F(1,16)
    assert 2*2*F(1,3)**2 < 1
    assert 4*floor < F(1,12)**2


if __name__ == '__main__':
    from general_balanced_corner_controls import alternating
    from general_rod_system import verify_signed
    from ring_family import balanced_ring, two_spin_control
    from ring_native_reversal import reverse
    from ring_target_lattice import rational_frame_witness
    from ring_split_first_time import rotating_eight
    from ring_split_horizon_time_projection import control
    from ring_seven_projection_gap import positive_control
    constants()
    for key in ('2,-1,-1','2,-1,0'):
        native(control('three',key))
    native(positive_control())
    native(rotating_eight())
    Q = sp.Rational
    native(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),
                       (Q(2,9),Q(5,8),Q(4,11))),exact=True)
    for model in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    for model in (reverse(balanced_ring(Q(1,2),Q(25,12))), rational_frame_witness()):
        verify_signed(model)
        assert not any(model.balance())
        d = model.z[model.horizon-1]
        assert sum((w-d)*b for w,b in model.time_measure('left')) == 0
