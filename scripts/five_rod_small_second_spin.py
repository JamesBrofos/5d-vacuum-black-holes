"""Check the lower D contractions and the compact-length, small-spin reduction."""

import sympy as sp

from five_rod_joint_identity import SpatialCorners, row, unit
from five_rod_system import five


def lower_rows(n, d, e, x, t):
    """Rows acting on the second index of the lower D spatial matrix."""
    D, E = row(n, 1), row(n - 1, 1)
    cE = sp.Matrix([-t, e + (n - 1)*t])
    forward_E = sp.eye(2) - cE*E/(d + e)
    return D*forward_E/d, (unit + x*D/d)*forward_E


def check_original_entries():
    n, d, e, j, k, w, v, f, x, g, t = sp.symbols("n d e j k w v f x g t")
    model = five(n, d, e, j, k, w, v, f, x, g, t)
    red = SpatialCorners(n, d, e, model.h, j, k, w, x, t)
    h = model.h
    U = red.time_combination(v, f, g)
    lower = model.adapted(2, h, pole=1)
    residue_row, gauge_row = lower_rows(n, d, e, x, t)
    D_M = red.D*red.mat(h, U)
    assert sp.cancel(lower[2, 2] - (D_M*residue_row.T)[0]) == 0
    assert sp.cancel(lower[2, 1] - (D_M*gauge_row.T)[0]) == 0

    L = d*t + (d + t)*x
    assert ((d + t)*gauge_row - L*residue_row - d*unit).applyfunc(sp.cancel) == sp.zeros(1, 2)
    rotation = n + k*(w - n*v)
    assert sp.cancel(h*(D_M*unit.T)[0] - (d + e)*rotation) == 0
    alpha, beta, gamma = k*w, k*v, k*(v - f - g)
    assert sp.expand(k*U + gamma + alpha*red.P - (1 - h - beta)*beta - alpha**2) == 0


def check_controls():
    q = sp.Rational
    for n, d, e, x, t, expected in [
        (2, 1, 1, -q(1, 2), 0, (q(-1, 2), 4)),
        (0, q(1, 6), q(1, 2), -q(1, 12), q(1, 6), (0, q(3, 2))),
    ]:
        model = five(*map(q, (n, d, e, 0, 0, 0, 0, 0, x, 0, t)))
        assert not any(model.symmetry()) and not any(model.lower_gauges())
        residues = model.endpoint_residues()
        assert all(a*b > 0 for a, b in zip((-1, -1, 1, 1, -1, 1, -1, 1), residues))
        assert (d*t + (d + t)*x, residues[3]) == expected


if __name__ == "__main__":
    check_original_entries()
    check_controls()
    print("Both original lower D entries, the all-spin cofactor and both controls verified.")
