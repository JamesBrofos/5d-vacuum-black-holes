"""Native shifted-spin and rational endpoint checks for the alternate small sector."""

from fractions import Fraction as F

import sympy as sp

from general_balanced_corner_controls import alternating
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_seven_projection_gap import positive_control
from ring_split_all_pressure import signed_eight
from ring_split_horizon_time_projection import control
from ring_split_uniform_span import nonnegative
from ring_target_lattice import rational_frame_witness


def native(model, exact=False):
    check = check_sympy if exact else check_arb
    P0, P = model.endpoint_residues()[:2]
    P0, P = -2*P0, 2*P
    beta = model.rods[0].upper[0]
    H = model.horizon
    d, Y = model.z[H-1:H+1]
    Z = model.z[-1]
    E0 = Y*P0*beta**2
    E = sum((Y-x)*b for x,b in model.time_measure('right'))
    N, remote, weighted = 0, 0, 0
    for i, x in enumerate(model.z):
        block = model.adapted(0,x,i)
        if 0 < i < H:
            N += (Y-x)/x*(-block[0,0]+2*beta*block[0,2]-beta**2*block[2,2])
        if i > H:
            remote -= block[2,2]
            weighted -= (1-Y/x)*block[2,2]
    check(N - (1-beta**2+beta**2*weighted-Y*(1-1/(P0*P))))
    nonnegative(N, exact)
    nonnegative(1-1/(beta**2+1/P0)-remote,exact)
    nonnegative((Z-Y)/Z*remote-weighted,exact)
    n = model.spins[1]
    nonnegative(d*(E-E0)*N-(E-beta*n)**2,exact)
    nonnegative((beta**2+N)*(n*n+d*(E-E0))-E*E,exact)


def arithmetic():
    assert F(20,19)+F(25,19)*F(20,19)**2*(F(2,5)**3+F(2,5))<F(7,4)<F(15,8)
    assert F(15,14)*F(20,19)<F(65,48)
    g,x=sp.symbols('g x')
    p=(1-x)*(g-x*x)-sp.Rational(3,4)*((1+x)*g-x)
    assert sp.factor(p.subs(g,sp.Rational(2,5))-(2*x-1)*(10*x*x-5*x-2)/20)==0
    assert sp.factor(p.subs(g,x/(1+x))-(1-x)*(x/(1+x)-x*x))==0


if __name__ == '__main__':
    arithmetic()
    for key in ('2,-1,-1','2,-1,0'):
        native(control('three',key))
    native(positive_control())
    native(signed_eight('eight-32-minus','0'))
    native(signed_eight('eight-41-forward','4'))
    Q = sp.Rational
    native(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),
                       (Q(2,9),Q(5,8),Q(4,11))),True)
    for model in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control(),rational_frame_witness()):
        verify_signed(model)
        assert not any(model.balance())
