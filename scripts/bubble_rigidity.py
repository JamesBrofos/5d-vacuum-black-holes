"""Exact Gram determinant tests for the spherical-horizon obstruction."""

import sympy as sp

from five_rod_system import IDENTITY, RodSystem, five
from general_index_form import alternating_system, mixed_rows


def exterior(model, horizon, left):
    """Evaluate the retained Gram and the omitted angular column on one side."""
    last = len(model.rods) - 1
    axes = list(range(horizon)) if left else list(range(last, horizon, -1))
    rows = [(axes[0], IDENTITY[0])] + [(i, model.rods[i].inverse[2]) for i in axes]
    component = 1 if left else 2
    w = sp.Matrix([0] + [model.rods[i].inverse[2, component] for i in axes])
    retained = sp.diag(1, *[0 for _ in axes])
    for i in axes:
        pole = i if left else i - 1
        side_rows = [(position, row) for position, row in enumerate(rows)
                     if (row[0] <= i if left else row[0] >= i)]
        for position, row in side_rows:
            for other_position, other_row in side_rows:
                reading = mixed_rows(model, row, other_row, model.z[pole], pole)
                retained[position, other_position] += -reading if left else reading

    opposite_weights = []
    for i in axes[1:]:
        pole = i - 1 if left else i
        reading = model.adapted(i, model.z[pole], pole)[2, 2]
        opposite_weights.append(reading if left else -reading)
    pole = horizon if left else horizon - 1
    h_magnitude = abs(model.adapted(horizon, model.z[pole], pole)[2, 2])
    full_det = sp.prod(opposite_weights) / h_magnitude
    correction = (w.T * retained.inv() * w)[0]
    assert retained.is_positive_definite
    assert full_det >= (retained + w * w.T).det() == retained.det() * (1 + correction)
    if len(axes) > 1:
        assert abs(w[2]) == 1 and correction > 0
    return retained.det() / full_det, correction


def check(model, horizon, label):
    assert not any(model.symmetry()) and not any(model.lower_gauges())
    left, left_correction = exterior(model, horizon, True)
    right, right_correction = exterior(model, horizon, False)
    assert left == right
    if len(model.rods) == 3:
        assert left == 1 and left_correction == right_correction == 0
    else:
        assert left < 1
    print(f"{label}: common exterior term {left}, angular corrections "
          f"{left_correction}, {right_correction}")


if __name__ == "__main__":
    q = sp.Rational
    check(RodSystem((), (), (), (q(9, 35), q(-16, 35)), (q(1, 3), q(-1, 2))),
          1, "two-spin Myers–Perry")
    check(RodSystem((0,), (q(9, 7),), ((q(0), q(0)),), (q(8, 7), q(0)), (q(1, 2), q(0))),
          1, "balanced ring")
    check(five(0, *map(q, ("1/6", "1/2", 0, 0, 0, 0, 0, "-1/12", 0, "1/6"))),
          1, "five rods, n=0")
    check(five(1, *map(q, ("1258623/2896577", "1252125/2896577", "2285360/2896577",
                           0, "125/224", "891/8480", "8037/59360", "-7600509/23172616",
                           "-45/1484", "298125/2896577"))), 1, "five rods, n=1")
    check(*alternating_system(2, 2, list(map(q, ("1/10", "2/9", "3/8", "4/7")))),
          "seven rods, two finite axes on each side")
