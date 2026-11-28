"""Exact remote-corner contributions on signed ring data, from the native matrices."""
from itertools import combinations

import sympy as sp

from general_horizon_form import psd
from general_rod_system import Axis, GeneralRodSystem


def check(model, name):
    y = sp.Symbol("y", real=True)
    horizon = model.horizon
    a, b = model.z[horizon - 1:horizon + 1]
    t = (y - a) / model.h
    v, other = (sp.Matrix(model.rods[i].inverse[2, 1:]) for i in (horizon-1, horizon+1))
    assert v == other or v == -other
    n = sp.Matrix([-v[1], v[0]])
    assert not any(model.symmetry()) and not any(model.lower_gauges())
    residues = model.endpoint_residues()
    for i in range(len(model.z)):
        if i == horizon - 1:
            assert max(residues[2*i:2*i+2]) < 0
        elif i == horizon:
            assert min(residues[2*i:2*i+2]) > 0
        else:
            assert residues[2*i] < 0 < residues[2*i+1]
    is_balanced = not any(model.balance())
    p = sp.eye(2).row_join(-t * sp.Matrix(model.spins))
    g = (-p * sp.Matrix(model.adapted(horizon, y)) * p.T).applyfunc(sp.cancel)
    c_a, c_b = (1/(4*residues[2*i]*residues[2*i+1]) for i in (horizon-1, horizon))
    c = (1-t)*c_a + t*c_b
    k = sp.zeros(2)
    active = {}
    for x in model.z:
        if a <= x <= b:
            continue
        sign = 1 if x < a else -1
        rr = ((x-y)*g).applyfunc(lambda f: sign*sp.cancel(f).subs(y, x))
        assert psd(rr) and rr.det() == 0
        term = model.h**2 * rr / (abs(a-x)*abs(b-x)*sign*(y-x))
        k += term
        w = sp.factor((v.T*term*v)[0])
        if w:
            active[x] = w
    assert (g-c*n*n.T-t*(1-t)*k).applyfunc(sp.cancel) == sp.zeros(2)
    w = sp.factor((v.T*k*v)[0])
    ratio = sp.factor(g.det()/(t*(1-t)))
    assert sp.cancel(c*w+t*(1-t)*k.det()-ratio) == 0
    pair_sum = sum(active[x]*active[z]*(1/(y-x)-1/(y-z))**2
                   for x, z in combinations(active, 2))
    assert sp.cancel(w*w.diff(y, 2)/2-w.diff(y)**2-pair_sum) == 0
    mid = (a+b)/2
    assert 0 < w.subs(y, mid) and 0 < ratio.subs(y, mid) <= 1
    curvature = sp.sympify(pair_sum).subs(y, mid)
    assert (curvature > 0) == (len(active) >= 2)
    det_mid = sp.factor(k.det().subs(y, mid))
    print(f"{name}: balanced={is_balanced}, coupled={len(active)}, "
          f"det K(mid)={det_mid}, curvature numerator(mid)={curvature}")
    return is_balanced, len(active), det_mid


if __name__ == "__main__":
    q = sp.Rational
    zero = (q(0), q(0))
    left = Axis((0, 1), (1, 0), q(9, 7))
    right = Axis((1, 0), (0, 1), q(2))
    ring = GeneralRodSystem([], [left], (q(8, 7), q(0)), (q(1, 2), q(0)))
    assert check(ring, "four-rod ring") == (True, 1, 0)
    for before, after in [([right, left], [left]), ([], [left, right, left])]:
        balanced, coupled, determinant = check(GeneralRodSystem(before, after, zero, zero),
                                                f"static {len(before)}+{len(after)}")
        assert not balanced and coupled >= 1
