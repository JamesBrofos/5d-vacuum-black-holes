"""Native controls and exact scalar comparisons for the all-count split exclusion."""

import json
from fractions import Fraction as F

import sympy as sp
from flint import arb

from general_rod_search import Diagram, ROOT, complement
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_finite_axis_spin_budget import verify as check_finite_rows
from ring_gauge_interval import certify
from ring_split_large_first_pressure import check_native as check_exterior_rows
from ring_split_uniform_span import nonnegative


def signed_eight(name, key):
    row = json.loads((ROOT / 'data' / f'ring-split-count-{name}.json').read_text())['runs'][key]
    left = tuple(map(tuple, row['left']))
    right = tuple(map(tuple, row['right']))
    record = row['closest']
    data, box = certify(Diagram(name, left, right), record)
    j, omega2, *jumps = box
    n = len(left)
    axes = left + right
    m = len(axes)
    ratio = arb(str(record['parameters'][m+1])) / arb(str(record['parameters'][m]))
    lens = data['lengths'][0]
    h = lens[n]
    rods = [Axis(v, complement(v), lens[i+int(i>=n)], *jumps[2*i:2*i+2])
            for i, v in enumerate(axes)]
    return GeneralRodSystem(rods[:n], rods[n:], (j, j*ratio), ((1-h)/j-ratio*omega2, omega2))


def native(model, exact=False):
    check = check_sympy if exact else check_arb
    check_exterior_rows(model, exact)
    check_finite_rows(model, check)
    s = model.z[1]
    H = model.horizon
    d, Y = model.z[H-1:H+1]
    l = d-s
    res = model.endpoint_residues()
    P0, P, r0, r = -2*res[0], 2*res[1], -2*res[2], 2*res[3]
    source = [(w, (w-d)*b) for w, b in model.time_measure('left')]
    ordinary = s*sum(M*(w-Y)/(w*(w-s)) for w, M in source)
    shape = P0*P*d*Y - r0*r*l*(Y-s) - P*s*s
    check(shape - s*(1+Y+l-P*s) - ordinary)
    nonnegative(ordinary, exact)
    A, C = model.left_axes[:2]
    assert A.direction == (1,0) and C.direction[1] == 1
    c = C.direction[0]
    z = A.f1/s
    beta = model.rods[0].upper[0]
    tau = A.f0-beta*z
    time = model.time_measure('right')
    D = 1+time[0][1]+time[1][1]
    check(D-1-P0*beta*beta-r0*tau*tau)
    from general_index_form import mixed
    native_C = 1-c*c + sum(mixed(model, 2, 2, model.z[i], i) for i in range(2))
    check(native_C - (1-c*c+P*(c-z)**2+r))
    E = sum((Y-x)*a for x,a in time)
    tail = sum((Y-x)*a for x,a in time[2:])
    check(tail-E+Y*P0*beta*beta+(Y-s)*r0*tau*tau)
    spin = c*model.spins[0]+model.spins[1]
    nonnegative(native_C*tail*(tail/D+Y-model.z[2])-spin*spin, exact)
    print(f'{len(model.rods)} rods, second generator {C.direction}, '
          f'native time denominator {D}, angular cost {native_C}')


def arithmetic():
    g, x, G, d, t, y = sp.symbols('g x G d t y')
    a, l, theta = 1-t, t*d, 1-(1-t)*y
    B, Bs = g*g+d*(2*g-1), G*G+l*(2*G-1)
    target = a*(g*g*theta*y+d*(2*g*theta-(1-y)))
    assert sp.expand((G-g*theta)*(G+g*theta+2*l)-(Bs-theta*B)-target) == 0
    assert sp.factor(theta-(1-y)) == t*y
    assert sp.cancel(B.subs(d,g*x/(1-x))-g*(g-(1-g)*x)/(1-x)) == 0
    A = sp.Rational(13,24)
    C = sp.Rational(2,3)
    assert sp.expand(g*(A-C*x)-A*(g-(1-g)*x)-x*(13-29*g)/24) == 0
    assert sp.expand((1-x)-(1-x)/3-sp.Rational(1,8) - (A-C*x)) == 0
    assert 13-29*F(2,5)>0 and F(13,24)/F(2,5)==F(65,48)
    assert (1-2*F(2,5))/F(2,5)==F(1,2)
    assert F(1,5)*(1-F(1,5))==F(2,5)**2
    assert F(1,5)**2/(1-F(1,5)-F(1,5)**2)==F(1,19)
    assert 1-F(1,5)-F(1,50)>F(3,4)
    assert F(3,4)**2-F(8,7)*F(1,5)**2>F(7,10)**2
    assert F(3,4)+F(7,10)>F(7,5)
    assert F(8,7)*F(1,5)/F(7,5)==F(8,49)
    assert F(20,19)*(F(15,14)+F(8,49))<F(65,48)


if __name__ == '__main__':
    from general_balanced_corner_controls import alternating
    from ring_family import balanced_ring, two_spin_control
    from ring_native_reversal import reverse
    from ring_seven_projection_gap import positive_control
    from ring_split_horizon_time_projection import control
    from ring_target_lattice import rational_frame_witness

    arithmetic()
    for key in ('2,-1,-1','2,-1,0'):
        native(control('three', key))
    native(positive_control())
    native(signed_eight('eight-32-minus', '0'))
    native(signed_eight('eight-41-forward', '4'))
    Q = sp.Rational
    native(alternating((Q(1,5),Q(2,7),Q(3,8),Q(4,9)),
                       (Q(2,9),Q(5,8),Q(4,11))), True)
    for model in (balanced_ring(Q(1,2), Q(25,12)), two_spin_control()):
        verify_signed(model)
        assert len(model.axis_corners()) == 1 and not any(model.balance())
    for model in (reverse(balanced_ring(Q(1,2), Q(25,12))), rational_frame_witness()):
        verify_signed(model)
        assert all(b == 0 for _,b in model.time_measure('left'))
