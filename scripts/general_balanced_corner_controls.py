"""Exact partial-balance controls for the general six- and seven-rod corner law."""
import math

import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed


Q = sp.Rational
ZERO = (Q(0), Q(0))
DIRECTIONS = ((1, 0), (0, 1))


def two_right_six(u):
    """Choose the first two ordinary corners at pressures u² and (u−1)²."""
    first = 1 / (u**2 - 1)
    second = 1 / ((u - 1)**2 - 1) - first
    return (first, second, (u - 1) * second)


def two_right_seven(u, v):
    """Generate one left and three right lengths with the two prescribed right pressures."""
    s = 1 / (u**2 - 1)
    t = 1 / (v**2 - 1)
    middle = t - s
    distance = (1 + v*middle/(t + 1)) / (1/(u*s) - v/(t + 1))
    return (distance - s - 1,), (s, middle, middle * (distance/(u*s) - 1))


def alternating(left, right):
    def axis(i, length):
        return Axis(DIRECTIONS[i % 2], DIRECTIONS[(i + 1) % 2], length, *ZERO)

    return GeneralRodSystem([axis(i, length) for i, length in enumerate(left)],
                            [axis(len(right) - i, length) for i, length in enumerate(right)],
                            ZERO, ZERO)


def verify(left, right, expected_gaps, expected_balanced):
    model = alternating(left, right)
    residues = verify_signed(model)
    y = sp.Symbol("y")
    for i, row in enumerate(model.diagonal_spectral_residues()):
        expansion = sum(r/(y-z) for r, z in zip(row, model.z))
        assert sp.cancel(model.adapted(i, y)[2, 2] - expansion) == 0

    H = model.horizon
    gaps, equal, ratios = [], [], {}
    for i in model.axis_corners():
        is_left = i < H
        s = model.z[H-1] - model.z[i] if is_left else model.z[i] - model.z[H]
        p = model.pressure(model.z[i], "left" if is_left else "right")
        a, b = (-2*residues[2*i], 2*residues[2*i+1])
        v, w = (model.rods[j].inverse[2, 1:] for j in (i, i+1))
        assert abs(v[0]*w[1] - v[1]*w[0]) == 1
        assert s > 0 and a > 0 and b > 0 and a*b == p == 1 + 1/s
        ratios[i] = a/b
        gaps.append((a-b)/(a+b))
        if a == b:
            assert a == sp.sqrt(p)
            equal.append((i, s, a))
    assert tuple(gaps) == expected_gaps and tuple(equal) == expected_balanced
    assert any(gap != 0 for gap in gaps)

    v, w = (model.rods[j].inverse[2, 1:] for j in (H-1, H+1))
    index = abs(v[0]*w[1] - v[1]*w[0])
    left_ratio = math.prod(ratio for i, ratio in ratios.items() if i < H)
    right_ratio = math.prod(ratio for i, ratio in ratios.items() if i > H)
    assert index**2 <= right_ratio/left_ratio
    print(f"{len(model.rods)} rods, left/right finite axes {len(left)}/{len(right)}, index {index}")
    print("  ordinary relative gaps", tuple(gaps))
    print("  balanced (node, horizon distance, doubled residue)", tuple(equal))


if __name__ == "__main__":
    verify((), two_right_six(Q(3)), (0, 0, Q(17, 25)),
           ((2, Q(1, 8), 3), (3, Q(1, 3), 2)))
    verify((Q(2, 3),), (Q(1, 3), Q(1)), (Q(-37, 53), 0, Q(29, 43)),
           ((3, Q(1, 3), 2),))
    verify(*two_right_seven(Q(2), Q(3, 2)), (Q(-329389, 451861), 0, 0, Q(6372, 9253)),
           ((3, Q(1, 3), 2), (4, Q(4, 5), Q(3, 2))))
    verify((Q(10, 9), Q(1, 3)), (Q(1, 3), Q(10, 9)),
           (Q(-5757, 8257), 0, 0, Q(5757, 8257)),
           ((1, Q(1, 3), 2), (4, Q(1, 3), 2)))
