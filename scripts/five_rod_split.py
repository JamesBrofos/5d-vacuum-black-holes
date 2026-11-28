"""Two finite axes on opposite sides of the horizon, in the coordinate y=2k."""

import numpy as np
import sympy as sp

from five_rod_system import IDENTITY, Rod, RodSystem


class SplitSystem(RodSystem):
    def __init__(self, a, b, d, e, j1, j2, w1, w2, f0, f1, g0, g1):
        self.h = 1 - w1 * j1 - w2 * j2
        self.lengths = (d, self.h, e)
        self.z = np.array([0, *np.cumsum(self.lengths)])
        left = (w2 - a * f0 - g0, -w2 * j1 + a * (d + a * f1) - g1)
        right = (-w1 + f0 + b * g0, w1 * j2 + f1 - b * (e + b * g1))
        zero = (0, 0)
        swap = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
        self.rods = [
            Rod(IDENTITY, IDENTITY, zero, left),
            Rod(np.array([[1, 0, 0], [0, -a, 1], [0, 1, 0]]),
                np.array([[1, 0, 0], [0, 0, 1], [0, 1, a]]), zero, (f0, f1)),
            Rod(np.array([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]]),
                np.array([[0, 1, 0], [0, 0, 1], [1, w1, w2]]), zero, (j1, j2)),
            Rod(np.array([[1, 0, 0], [0, 1, 0], [0, -b, 1]]),
                np.array([[1, 0, 0], [0, 1, 0], [0, b, 1]]), zero, (g0, g1)),
            Rod(swap, swap, right, zero),
        ]

    def balance(self):
        r = self.endpoint_residues()
        return np.array([-(r[0] + r[1]), -(r[6] + r[7])])


def exact_checks():
    q = sp.Rational
    y = sp.Symbol("y")
    # (207), (212) and (214) of the general solution, in doubled coordinate.
    params = sp.symbols("a b d e j1 j2 w1 w2 f0 f1 g0 g1")
    model = SplitSystem(*params)
    transfer_sum = sum(
        (np.outer(rod.basis @ np.array([-rod.upper[0], -rod.upper[1], length]), rod.inverse[2])
         for length, rod in zip(model.lengths, model.rods[1:-1])),
        np.zeros((3, 3), dtype=int),
    )
    left, right = model.rods[0].upper, model.rods[-1].lower
    predicted = [transfer_sum[0,0], -transfer_sum[1,0], -transfer_sum[2,0],
                 transfer_sum[0,2], transfer_sum[1,2], -transfer_sum[0,1], -transfer_sum[2,1]]
    assert all(sp.expand(x-z) == 0 for x,z in zip(predicted, [1,params[4],params[5],*left,*right]))
    for m, length, j1, j2, w1, w2, p, s in [
        (0, q(9, 7), q(8, 7), q(0), q(1, 2), q(0), q(0), q(0)),
        (1, q(1), q(0), q(0), q(0), q(0), q(0), -q(1, 3)),
        (3, q(2, 3), q(1, 4), -q(2, 9), q(2, 3), q(1, 5), q(3, 7), -q(2, 5))
    ]:
        short = RodSystem((m,), (length,), ((p, s),), (j1, j2), (w1, w2))
        long = SplitSystem(-2, m, q(0), length, j1, j2, w1, w2, q(0), q(0), p, s)
        for k, index in enumerate([0, 2, 3, 4]):
            assert all(sp.cancel(x) == 0 for x in (long.adapted(index, y) - short.adapted(k, y)).flat)
        # Collapse E instead. Reverse the interval and interchange the axial
        # lattice generators to put the reduced data back in the four-rod order.
        rev = SplitSystem(m, -2, length, q(0), j2, j1, w2, w1, p, s, q(0), q(0))
        # The field products following direct removal of E also agree, entrywise.
        reduced = object.__new__(RodSystem)
        reduced.h = rev.h
        reduced.lengths = (length, rev.h)
        reduced.z = rev.z[:3]
        reduced.rods = [rev.rods[i] for i in (0, 1, 2, 4)]
        if m in (0, 1):
            assert all(x == 0 for x in reduced.symmetry())
            assert all(x == 0 for x in reduced.lower_gauges())
            assert list(reduced.endpoint_residues()) == [-x for x in reversed(short.endpoint_residues())]
        T = short.z[-1]
        aold = [sp.Matrix(short.adapted(rod, T-y)) for rod in range(4)]
        anew = [sp.Matrix(rev.adapted(i, y)) for i in (0, 1, 2, 4)]
        for i, mat in enumerate(anew):
            assert all(sp.cancel(x) == 0 for x in mat-sp.Matrix(reduced.adapted(i, y)))
            # Only the adapted last diagonal is independent of lower-gauge shifts.
            delta = sp.cancel(mat[2, 2] - aold[3-i][2, 2])
            assert delta == 0
        print("two collapses", m, flush=True)


if __name__ == "__main__":
    exact_checks()
