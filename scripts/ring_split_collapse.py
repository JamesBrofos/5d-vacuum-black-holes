"""Exact controls for exterior spin projection and the split-collapse estimates."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def check_projection(model, reflection):
    residues = verify_signed(model)
    H = model.horizon
    A, B = model.z[H-1:H+1]
    Z = model.z[-1]
    rod = len(model.rods)-1 if reflection else 0
    opposite_horizon = H-1 if reflection else H
    corner = len(model.z)-1 if reflection else 0
    sign = 1 if reflection else -1
    nodes = [(x, sign*sp.Matrix(model.adapted(rod, x, i)).extract([0, 2], [0, 2]))
             for i, x in enumerate(model.z) if i != opposite_horizon]
    distance = (lambda x: x-A) if reflection else (lambda x: B-x)
    for x, pole in nodes:
        assert pole.det() == 0 and pole[0, 0] >= 0 and pole[1, 1] >= 0
        if distance(x) <= 0:
            assert pole[0, 0] == pole[0, 1] == 0
    energy = sum(distance(x)*pole[0, 0] for x, pole in nodes)
    spin_moment = sum(distance(x)*pole[0, 1] for x, pole in nodes)
    spin = model.spins[0 if reflection else 1]
    assert abs(spin_moment) == abs(spin)
    u2, uc = sum(pole[0, 0] for _, pole in nodes), sum(pole[0, 1] for _, pole in nodes)
    k = uc/(1+u2)
    deficit = sum(pole[1, 1]-2*k*pole[0, 1]+k**2*pole[0, 0] for _, pole in nodes)
    assert k**2+deficit == 1
    reach = Z-A if reflection else B
    assert (spin_moment-k*energy)**2 <= reach*energy*(1-k*k)
    finite = bool(model.right_axes) if reflection else bool(model.left_axes)
    if finite:
        ell = 2*residues[2*corner+1] if reflection else -2*residues[2*corner]
        product = -4*residues[2*corner]*residues[2*corner+1]
        time = model.rods[rod].lower[0] if reflection else model.rods[rod].upper[0]
        r = reach/Z
        assert product > 1 and (1-1/ell <= time**2 <= 1+(1-r)/(r*ell))
        assert ell*(1-k*time)**2 <= 1-k*k
    return energy


def scalar_checks():
    # Finite estimates used in the O(Z²) argument.
    Q = sp.Rational
    assert Q(3,100)+sp.sqrt(Q(6,10000)) < Q(6,100)
    assert 1-Q(1,10000)-Q(1,2)-Q(6,100) > Q(1,4)
    assert 24+22 < 10**4
    # Write m=w². The endpoints arise from 1-w²-w = w² and 0.
    w = sp.symbols("w", nonnegative=True)
    assert sp.expand((1+w)*(1-2*w)) == 1-w-2*w**2
    cap = (sp.sqrt(5)-1)/2
    assert sp.simplify(1-cap-cap**2) == 0 and sp.simplify(cap**2-(3-sp.sqrt(5))/2) == 0
    b, eleft, eright = sp.symbols("b eleft eright", nonnegative=True)
    assert sp.expand((b+1)*eright-(b*eright-eleft)-(eright+eleft)) == 0
    assert sp.expand((b+1)*eleft-(eleft-b*eright)-b*(eright+eleft)) == 0


if __name__ == "__main__":
    q = sp.Rational
    scalar_checks()
    # LT four-rod one-spin branch is a genuine extremal control.
    x = sp.symbols("x", positive=True)
    t = 1-x+1/(1-x)
    d = (1-x)/(x*(t+x))
    h = d*(t-2+x)
    j1 = (1+(t-1+2*x)*(t-1+x))/(sp.sqrt(x)*(t+x)**2)
    assert [sp.limit(v,x,1,dir="-") for v in (d,h,j1)] == [0,0,1]
    rotating = GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5),0)],
                                [Axis((0,1),(1,0),q(1),0,0)],
                                (q(1),q(0)), (q(4,5),q(0)))
    models = [rotating, alternating((q(2,5),q(5,7)),(q(1,8),)),
              balanced_ring(q(1,2),q(3,4)+q(4,3)), two_spin_control()]
    for model in models:
        left = check_projection(model, False)
        right = check_projection(model, True)
        assert left+right == 1-model.h
        print(len(model.rods), "rods, E_L, E_R =", left, right)
