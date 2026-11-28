"""Exact exterior Gram and horizon midpoint calculations for two four-rod data."""

import sympy as sp

from five_rod_system import IDENTITY
from general_horizon_form import inspect
from general_index_form import extended_frames, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed


def upper_gram(model, n):
    axes = [0, 2, 3]
    rows = [(0, IDENTITY[0])]
    rows += [(i, model.rods[i].inverse[2]) for i in axes]
    rows += [(3, IDENTITY[0])]
    m = sp.Matrix([0, 0, n, 1, 0])
    exterior_time = sp.eye(5).col(0)
    gram = m * m.T + exterior_time * exterior_time.T
    for x, y in enumerate(model.z):
        for i, first in enumerate(rows):
            for j, second in enumerate(rows):
                upper_axis = x != 1 and max(first[0], second[0]) <= x
                lower_horizon = x == 0 and min(first[0], second[0]) > x
                if upper_axis or lower_horizon:
                    gram[i, j] -= mixed_rows(model, first, second, y, x)
    return gram


def example(n, length, jump, j1, w1, expected):
    zero = sp.S.Zero
    model = GeneralRodSystem([], [Axis((n, 1), (1, 0), length, zero, jump)],
                             (j1, zero), (w1, zero))
    residues = verify_signed(model)
    u_left, h_minus, h_plus, l_axis, u_axis, l_right = (
        abs(2 * residue) for residue in residues
    )
    rho_right = u_axis / l_right
    term = u_left * h_plus
    assert term == l_axis * h_minus / rho_right
    balance = -2 * length * (model.h + length) * (residues[4] + residues[5])

    gram = upper_gram(model, n)
    assert gram.det() == u_left * u_axis / h_minus == l_axis * l_right / h_plus
    assert extended_frames(model, 1)[0] == -n
    E, bound = inspect(model)
    y = sp.Symbol("y")
    projection = sp.eye(2).row_join(-y * sp.Matrix(model.spins) / model.h)
    angular = (-projection * sp.Matrix(model.adapted(1, y)) * projection.T).applyfunc(sp.cancel)
    midpoint = angular.subs(y, model.h / 2)
    chord = (angular.subs(y, 0) + angular.subs(y, model.h)) / 2
    actual = (residues, rho_right, term, balance, gram.det(), gram[:2, :2].det(),
              gram[2:, 2:].det(), bound, midpoint, midpoint - chord)
    assert actual == expected
    assert E.subs(y, model.h / 2) == midpoint.det() / (model.h / 2) ** 2
    print(f"  exterior terms {term}, det Q {gram.det()}, midpoint G {midpoint.tolist()}")


if __name__ == "__main__":
    Q = sp.Rational
    example(0, Q(9, 7), Q(0), Q(8, 7), Q(1, 2), (
        tuple(map(Q, ("-1/8", "-3/8", "1/2", "1/6", "-2/3", "2/3"))),
        1, Q(1, 4), 0, Q(4, 9), 1, Q(16, 9), Q(1, 16),
        sp.diag(Q(25, 6), Q(3, 98)), sp.diag(0, Q(3, 98)),
    ))
    example(2, Q(7, 5), Q(-2, 5), Q(0), Q(0), (
        tuple(map(Q, ("-3/8", "-1/2", "1/2", "7/2", "-2", "3/14"))),
        Q(28, 3), Q(3, 4), 12, 3, 1, 4, Q(21, 4),
        sp.Matrix([[29, -4], [-4, 13]]) / 38,
        Q(5, 798) * sp.Matrix([[4, 6], [6, 9]]),
    ))
