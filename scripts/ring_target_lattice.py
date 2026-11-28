"""Signed six-rod counterexample when native frames need only be real."""
import numpy as np
import sympy as sp

from five_rod_system import Rod
from general_balanced_corner_controls import alternating, two_right_six
from general_rod_system import verify_signed
from ring_family import balanced_ring, two_spin_control


def rational_frame_witness():
    q = sp.Rational
    model = alternating((), two_right_six(q(13, 2)))
    verify_signed(model)
    assert tuple(model.balance()) == (0, 0, q(7797, 1144))
    scale = q(22, 91)
    rows = np.diag([q(1), 1/scale, scale])
    columns = np.diag([q(1), scale, 1/scale])
    for i in range(model.horizon + 1, len(model.rods) - 1):
        axis = model.rods[i]
        model.rods[i] = Rod(axis.basis @ columns, rows @ axis.inverse, axis.lower, axis.upper)
        assert sp.Matrix(model.rods[i].basis) * sp.Matrix(model.rods[i].inverse) == sp.eye(3)
        assert abs(sp.det(sp.Matrix(model.rods[i].inverse[1:, 1:]))) == 1
    return model


if __name__ == "__main__":
    q = sp.Rational
    data = rational_frame_witness()
    residues = verify_signed(data)
    assert residues == tuple(map(q, ("-99825/215306", "-1/2", "1/2", "99825/215306",
                                    "-121/637", "121/637", "-1331/8281", "1331/8281",
                                    "-11/26", "11/26")))
    assert tuple(data.balance()) == (0, 0, 0)
    v, w = (sp.Matrix(data.rods[i].inverse[2, 1:]) for i in (0, 2))
    assert sp.det(v.row_join(w)) == 0 and w[1] == q(22, 91)
    for control in (balanced_ring(q(1, 2), q(25, 12)), two_spin_control()):
        verify_signed(control)
        assert tuple(control.balance()) == (0,)
    print("All six open-rod signs and three corner balances pass with real axial frames.")
