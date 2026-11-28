"""Compare the surviving axes and the left horizon normalization at a triple collapse."""

import sympy as sp

from five_rod_system import RodSystem, five


def matrix(system, rod, y):
    return sp.Matrix(system.adapted(rod, y)).applyfunc(sp.cancel)


def check():
    y, v, w = sp.symbols("y v w")
    one, zero = sp.S.One, sp.S.Zero
    extremal = RodSystem((), (), (), (one, zero), (one, v))
    left = sp.Matrix([[y + 1, -1, 0], [-1, y**2 - y + 1, 0], [0, 0, -1]]) / y
    right = sp.Matrix([[y**2 - y + 1, 0, -1], [0, -y**3, 0], [-1, 0, y + 1]]) / y**2
    assert matrix(extremal, 0, y) == left.applyfunc(sp.cancel)
    assert matrix(extremal, 2, y) == right.applyfunc(sp.cancel)
    for n in (0, 1):
        collapsed = five(n, zero, zero, one, zero, one, v, zero, zero, zero, zero)
        assert matrix(collapsed, 0, y) == matrix(extremal, 0, y)
        assert matrix(collapsed, 4, y) == matrix(extremal, 2, y)

    j = w * (1 - v**2) / (1 - w**2 * v**2)
    k = v * (1 - w**2) / (1 - w**2 * v**2)
    mp = RodSystem((), (), (), (j, k), (w, v))
    r_left, r_horizon = (sp.factor(r) for r in mp.endpoint_residues()[:2])
    assert sp.cancel(r_left - 1 / (2 * (v**2 - 1))) == 0
    assert sp.cancel(r_horizon - (w**2 - 1) / 2) == 0
    assert sp.cancel(r_horizon / r_left - (1 - w**2) * (1 - v**2)) == 0
    # Area divided by 2 pi^2 in 8M/(3 pi)=1 units. Both roots are positive.
    area_squared = sp.cancel(mp.h**2 * r_left / r_horizon)
    assert sp.cancel(area_squared - (1 - w**2) * (1 - v**2) / (1 - w**2 * v**2)**2) == 0
    assert sp.cancel(area_squared.subs(v, 0) - (1 - w**2)) == 0
    assert sp.cancel(area_squared.subs(v, w) - 1 / (1 + w**2)**2) == 0

    # Balanced winding-zero ring with a surviving finite rod.
    ring = RodSystem((0,), (sp.Rational(9, 7),), ((zero, zero),),
                     (sp.Rational(8, 7), zero), (sp.Rational(1, 2), zero))
    r_left, r_horizon = ring.endpoint_residues()[:2]
    assert ring.h == sp.Rational(3, 7)
    assert r_horizon / r_left == 3
    assert ring.h**2 * r_left / r_horizon == sp.Rational(3, 49)
    print("Both extremal exterior matrices, the Myers–Perry area and the balanced-ring control pass.")


if __name__ == "__main__":
    check()
