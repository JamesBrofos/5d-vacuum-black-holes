"""Five-rod vacuum matrix system in the frame of LT (2020), using y = 2k.

numpy object arrays preserve rational and symbolic input. For exact computations
pass sympy.Rational inputs, including lengths. Matrix orientations follow
independent_reduction_check.py. Run this file for the exact regression checks.
"""

from dataclasses import dataclass
from functools import reduce
from operator import matmul

import numpy as np

C = np.diag([-1, 1, -1])
IDENTITY = np.eye(3, dtype=int)


def product(matrices):
    return reduce(matmul, matrices, IDENTITY)


@dataclass
class Rod:
    basis: np.ndarray
    inverse: np.ndarray
    lower: tuple
    upper: tuple

    def x(self, potential, s, inverse=False):
        """X or X inverse at y-Z=s; multiplication by s clears the inverse pole."""
        u = self.basis @ np.array([*potential, s + 1])
        numerator = np.outer(u, self.inverse[2])
        return -IDENTITY + (numerator / s if inverse else numerator)


class RodSystem:
    def __init__(self, windings, lengths, fluxes, spins, velocities):
        """Allow zero, one, or two finite axes (m,1) to compare degenerations."""
        if not len(windings) == len(lengths) == len(fluxes):
            raise ValueError("supply one length and potential pair for each finite axis")
        j1, j2 = spins
        w1, w2 = velocities
        self.h = 1 - w1 * j1 - w2 * j2
        self.lengths = (self.h, *lengths)
        self.z = np.array([0, *np.cumsum(self.lengths)])  # twice the endpoints
        left = (w2 - sum(f[0] for f in fluxes), -w2 * j1 - sum(f[1] for f in fluxes))
        right = (
            -w1 + sum(m * f[0] for m, f in zip(windings, fluxes)),
            w1 * j2 - sum(m * (d + m * f[1]) for m, d, f in zip(windings, lengths, fluxes)),
        )
        zero = (0, 0)
        self.rods = [
            Rod(IDENTITY, IDENTITY, zero, left),
            Rod(
                np.array([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]]),
                np.array([[0, 1, 0], [0, 0, 1], [1, w1, w2]]),
                zero,
                spins,
            ),
        ]
        for m, f in zip(windings, fluxes):
            self.rods.append(
                Rod(
                    np.array([[1, 0, 0], [0, 1, 0], [0, -m, 1]]),
                    np.array([[1, 0, 0], [0, 1, 0], [0, m, 1]]),
                    zero,
                    f,
                )
            )
        swap = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
        self.rods.append(Rod(swap, swap, right, zero))

    def transition(self, i, y, inverted=False, pole=False):
        a, b = self.rods[i : i + 2]
        v, w = a.upper, b.lower
        if inverted:
            a, b, v, w = b, a, w, v
        s = y - self.z[i]
        if pole:
            # Res_y X_a^{-1} X_b with y=Z_i. The pole in k has half this residue.
            col = a.basis @ np.array([*v, 1])
            return np.outer(col, a.inverse[2]) @ b.x(w, s)
        return a.x(v, s, inverse=True) @ b.x(w, s)

    def adapted(self, rod, y, pole=None):
        """Adapted F matrix at y, or its y-residue at pole for distinct endpoints."""
        lower = [self.transition(i, y, True, i == pole) for i in reversed(range(rod))]
        upper = [self.transition(i, y, False, i == pole) for i in range(rod, len(self.z))]
        inv = self.rods[rod].inverse
        return -inv @ product(lower) @ C @ product(upper).T @ inv.T

    def endpoint_residues(self):
        """(left+, horizon-, horizon+, finite-, finite+, ..., right-), in k."""
        return np.array(
            [
                self.adapted(rod, z, pole)[2, 2] / 2
                for pole, z in enumerate(self.z)
                for rod in (pole, pole + 1)
            ]
        )

    def diagonal_spectral_residues(self):
        """Residues in y of every adapted diagonal at every pole, including off-rod poles."""
        return np.array(
            [[self.adapted(a, z, i)[2, 2] for i, z in enumerate(self.z)] for a in range(len(self.rods))]
        )

    def balance(self):
        r = self.endpoint_residues()
        return np.array([-(r[i] + r[i + 1]) for i in range(4, len(r), 2)])

    def lower_gauges(self):
        """Numerators requiring zero twist/Ernst values at each finite lower end."""
        return np.concatenate(
            [self.adapted(i, self.z[i - 1], i - 1)[2, :2] for i in range(1, len(self.rods) - 1)]
        )

    def symmetry(self):
        """Independent entries of skew(CQ) at each y-pole, with residue in y.

        The polynomial part is symmetric with the asymptotic substitutions.
        Rank-one factors use LT (2020), equations (143)–(147).
        """
        left, *finite, right = self.rods
        uppers = self.z[1:]
        transfers = [
            np.outer(rod.basis @ np.array([-rod.upper[0], -rod.upper[1], length]), rod.inverse[2])
            for rod, length in zip(finite, self.lengths)
        ]
        result = []
        for i, y in enumerate(self.z):
            if i == 0:
                start = np.outer(left.basis @ np.array([*left.upper, 1]), left.inverse[2])
            else:
                start = left.x(left.upper, y - self.z[0], inverse=True)
            factors = [
                S if i == j else IDENTITY + S / (y - z)
                for j, (S, z) in enumerate(zip(transfers, uppers), 1)
            ]
            mat = C @ start @ product(factors) @ right.x(right.lower, y - self.z[-1])
            result.extend((mat[0, 1] - mat[1, 0], mat[0, 2] - mat[2, 0], mat[1, 2] - mat[2, 1]))
        return np.array(result)


def five(n, d, e, j1, j2, w1, w2, f0, f1, g0, g1):
    return RodSystem((n, n - 1), (d, e), ((f0, f1), (g0, g1)), (j1, j2), (w1, w2))


def exact_checks():
    import sympy as sp
    import independent_reduction_check as reference

    rat = sp.Rational
    y = 2 * reference.k
    cases = [
        reference.STATIC,
        reference.RING,
        {
            reference.n: 3,
            reference.lam_d: rat(2, 3),
            reference.f0: rat(3, 7),
            reference.f1: rat(-2, 5),
            reference.j1: rat(1, 4),
            reference.j2: rat(-2, 9),
            reference.w1: rat(2, 3),
            reference.w2: rat(1, 5),
        },
    ]
    for pt in cases:
        p = reference._with_horizon_length(pt)
        m, d, f0, f1, j1, j2, w1, w2 = [
            p[s]
            for s in (
                reference.n,
                reference.lam_d,
                reference.f0,
                reference.f1,
                reference.j1,
                reference.j2,
                reference.w1,
                reference.w2,
            )
        ]
        ref = reference.rod_matrices(p, True)
        short = RodSystem((m,), (d,), ((f0, f1),), (j1, j2), (w1, w2))
        assert tuple(short.endpoint_residues()) == reference.lean_residues(p)
        if pt in cases[:2]:
            assert all(v == 0 for v in short.symmetry())
            assert all(v == 0 for v in short.lower_gauges())
        # Both insertions: all nine entries on each surviving rod, for indeterminate k.
        for vanishing in (2, 3):
            if vanishing == 2:
                long = five(m + 1, rat(0), d, j1, j2, w1, w2, rat(0), rat(0), f0, f1)
            else:
                long = five(m, d, rat(0), j1, j2, w1, w2, f0, f1, rat(0), rat(0))
            for i, rod in enumerate(ref):
                entries = long.adapted(i + int(i >= vanishing), y) - np.array(ref[rod])
                assert all(sp.cancel(v) == 0 for v in entries.flat)
        print(f"both collapses: four adapted matrices and six reference residues for m={m}")

    # Nondegenerate Myers-Perry with two independent spins in the 2020 solution's
    # dimensionless notation, recovered after both finite axes' lengths and fluxes vanish.
    w1, w2 = rat(1, 3), rat(-1, 2)
    j1 = w1 * (1 - w2**2) / (1 - w1**2 * w2**2)
    j2 = w2 * (1 - w1**2) / (1 - w1**2 * w2**2)
    short = RodSystem((), (), (), (j1, j2), (w1, w2))
    long = five(3, rat(0), rat(0), j1, j2, w1, w2, *([rat(0)] * 4))
    for a, b in zip((0, 1, 2), (0, 1, 4)):
        assert all(sp.cancel(v) == 0 for v in (short.adapted(a, y) - long.adapted(b, y)).flat)
    assert all(v == 0 for v in short.symmetry())
    assert all(v == 0 for v in short.lower_gauges())
    assert all(s * v > 0 for s, v in zip((-1, -1, 1, 1), short.endpoint_residues()))
    print("double collapse: rotating Myers-Perry, all surviving matrices, symmetry and signs")

    # Interior rational off-shell test: direct Laurent extraction checks all eight signs'
    # input formulas and every one of the twelve symmetry tests (without imposing them).
    interior = five(
        *map(rat, (2, 2, 3, 1, 2)), rat(1, 9), rat(1, 7), rat(1, 11), rat(-1, 3), rat(1, 8), rat(-1, 4)
    )
    mats = [sp.Matrix(interior.adapted(i, y)) for i in range(5)]
    diag = [
        sp.cancel((y - z) * mats[a][2, 2]).subs(reference.k, z / 2) / 2
        for b, z in enumerate(interior.z)
        for a in (b, b + 1)
    ]
    assert list(interior.endpoint_residues()) == diag
    spectral = interior.diagonal_spectral_residues()
    for a, mat in enumerate(mats):
        assert (
            sp.cancel(mat[2, 2] - sum(spectral[a, j] / (y - z) for j, z in enumerate(interior.z))) == 0
        )
    q = sp.Matrix(C) * (-mats[0].T * sp.Matrix(C))
    skew = q - q.T
    actual = interior.symmetry().reshape(4, 3)
    for u, (a, b) in enumerate(((0, 1), (0, 2), (1, 2))):
        assert (
            sp.cancel(skew[a, b] - sum(actual[j, u] / (y - z) for j, z in enumerate(interior.z))) == 0
        )
    print("interior: eight exact residues; full spectral symmetry from twelve pole coefficients")


if __name__ == "__main__":
    exact_checks()
