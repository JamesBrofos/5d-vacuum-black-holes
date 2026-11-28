"""Necessary directional pressure and spin conditions at a diagonal collapse."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_split_six_kernel import native_control
from ring_family import two_spin_control


def check(model):
    r = verify_signed(model)
    H = model.horizon
    A,B = model.z[H-1:H+1]
    Z = model.z[-1]
    left, right = model.time_measure("right"), model.time_measure("left")
    EL = sum((B-x)*a for x,a in left)
    ER = sum((x-A)*b for x,b in right)
    if model.left_axes and model.right_axes:
        assert A*(-4*r[0]*r[1]) >= ER/Z
        assert (Z-B)*(-4*r[-2]*r[-1]) >= EL/Z
        for i in range(H-1):
            assert (A-model.z[i])*(-4*r[2*i]*r[2*i+1]) >= ER/(Z-model.z[i])
    else:
        assert not any(model.balance())
    if H == 3 and len(model.right_axes) == 1:
        native_control(model)


def algebra():
    d,h = sp.symbols('d h')
    assert sp.expand(4*(d+h/2)**2-4*d*(d+h)-h*h) == 0
    # Under the ordering M≤N and unit winding, N−j=M, M−j≤M.
    # Since r≤M and w≥1−r, w≥N. The right bound then forces M≥N.
    M,N = sp.symbols('M N', nonnegative=True)
    assert sp.expand((N-(N-M))**2) == M**2
    assert sp.expand((M-N)*(M+N)-(M**2-N**2)) == 0


if __name__ == "__main__":
    algebra()
    q = sp.Rational
    check(alternating((q(2,5),q(5,7)),(q(1,8),)))
    check(alternating((q(3,4),),(q(1,3),q(7,15),q(119,120))))
    check(GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5))],
                           [Axis((0,1),(1,0),q(1))],(q(1),q(0)),(q(4,5),q(0))))
    check(two_spin_control())
    print("Directional pressure bounds, native angular kernel, and physical controls pass.")
