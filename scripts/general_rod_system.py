"""Original LT rod matrices for an arbitrary finite axial list on each side of one horizon."""

from dataclasses import dataclass

import numpy as np
import sympy as sp

from five_rod_system import IDENTITY, Rod, RodSystem, product


@dataclass(frozen=True)
class Axis:
    """One finite axis, with rows (complement, direction) in the (R,L) lattice."""

    direction: tuple
    complement: tuple
    length: object
    f0: object = 0
    f1: object = 0

    def rod(self):
        a, b = self.complement
        p, t = self.direction
        if not all(isinstance(x, (int, np.integer, sp.Integer)) for x in (a, b, p, t)):
            raise ValueError("rod vectors and complementary vectors must be integral")
        a, b, p, t = map(int, (a, b, p, t))
        orientation = a*t-b*p
        if orientation not in (-1, 1):
            raise ValueError("the complementary vector and rod vector must form an integral lattice basis")
        inverse = np.array([[1, 0, 0], [0, a, b], [0, p, t]], dtype=object)
        basis = np.array([[1, 0, 0], [0, orientation*t, -orientation*b],
                          [0, -orientation*p, orientation*a]], dtype=object)
        return Rod(basis, inverse, (0, 0), (self.f0, self.f1))


class GeneralRodSystem(RodSystem):
    """Use (106), (119), (203)–(214) without selecting a horizon position or winding."""

    def __init__(self, left_axes, right_axes, spins, velocities):
        self.left_axes, self.right_axes = tuple(left_axes), tuple(right_axes)
        self.spins, self.velocities = tuple(spins), tuple(velocities)
        j1, j2 = self.spins
        w1, w2 = self.velocities
        self.h = 1 - w1*j1 - w2*j2
        self.horizon = 1 + len(self.left_axes)
        H = Rod(np.array([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]]),
                np.array([[0, 1, 0], [0, 0, 1], [1, w1, w2]]), (0, 0), self.spins)
        finite = [*(ax.rod() for ax in self.left_axes), H, *(ax.rod() for ax in self.right_axes)]
        self.lengths = (*[ax.length for ax in self.left_axes], self.h,
                        *[ax.length for ax in self.right_axes])
        self.z = np.array([0, *np.cumsum(self.lengths)])
        self.transfers = [
            np.outer(rod.basis @ np.array([-rod.upper[0], -rod.upper[1], length]), rod.inverse[2])
            for rod, length in zip(finite, self.lengths)
        ]
        total = sum(self.transfers, np.zeros((3, 3), dtype=int))
        swap = np.array([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
        self.rods = [
            Rod(IDENTITY, IDENTITY, (0, 0), (total[0, 2], total[1, 2])), *finite,
            Rod(swap, swap, (-total[0, 1], -total[2, 1]), (0, 0))
        ]

    def axis_corners(self):
        return [i for i in range(len(self.z)) if i not in (self.horizon-1, self.horizon)]

    def balance(self):
        residues = self.endpoint_residues()
        return np.array([-(residues[2*i]+residues[2*i+1]) for i in self.axis_corners()])

    def pressure(self, y, side):
        """Right = Q_tt from preceding axes. Left = (Q inverse)_tt from succeeding axes."""
        if side == "right":
            row = np.array([-1, 0, self.rods[0].upper[0] / (y-self.z[0])])
            for i in range(1, self.horizon):
                row = row @ (IDENTITY + self.transfers[i-1] / (y-self.z[i]))
            denominator = y-self.z[self.horizon]
        elif side == "left":
            row = np.array([-1, self.rods[-1].lower[0] / (y-self.z[-1]), 0])
            for i in range(len(self.rods)-2, self.horizon, -1):
                row = row @ (IDENTITY - self.transfers[i-1] / (y-self.z[i-1]))
            denominator = self.z[self.horizon-1]-y
        else:
            raise ValueError("side must be left or right")
        return 1 + (1 + row[1]*self.spins[0] + row[2]*self.spins[1])/denominator

    def corner_product(self, i):
        if i not in self.axis_corners():
            raise ValueError("the selected endpoint is incident to the horizon")
        v, w = self.rods[i].inverse[2, 1:], self.rods[i+1].inverse[2, 1:]
        det = v[0]*w[1] - v[1]*w[0]
        return det**2 * self.pressure(self.z[i], "left" if i < self.horizon else "right")

    def time_measure(self, side):
        """Positive weight candidates read from the actual exterior time matrix residues."""
        if side == "right":
            rod = 0
            # The horizon upper node is excluded, other contributing upper rods precede it.
            return [(self.z[i], -self.adapted(rod, self.z[i], i)[0, 0])
                    for i in range(self.horizon)]
        if side == "left":
            rod = len(self.rods)-1
            return [(self.z[i], self.adapted(rod, self.z[i], i)[0, 0])
                    for i in range(self.horizon, len(self.z))]
        raise ValueError("side must be left or right")


def _exact(x):
    value = sp.sympify(x)
    assert not value.has(sp.Float)
    return sp.cancel(value)


def verify_off_shell(model):
    """Original-matrix evaluations, including all unadapted transfers on both sides."""
    for y in [sp.Rational(-7, 3), sp.Rational(17, 6), sp.Rational(59, 5)]:
        if y in model.z:
            continue
        Q = sp.Matrix(product([model.transition(i, y) for i in range(len(model.z))]))
        for side, expected in [("right", Q[0, 0]), ("left", Q.inv()[0, 0])]:
            P = _exact(model.pressure(y, side))
            assert P == expected
            rod_range = (range(model.horizon+1, len(model.rods)) if side == "right"
                         else range(model.horizon))
            for i in rod_range:
                K = sp.Matrix(model.adapted(i, y))
                assert _exact(K[1:, 1:].det()) == -P
        assert Q.det() == 1


def verify_signed(model):
    assert all(l > 0 for l in model.lengths)
    assert all(_exact(x) == 0 for x in model.symmetry())
    assert all(_exact(x) == 0 for x in model.lower_gauges())
    r = tuple(_exact(x) for x in model.endpoint_residues())
    for i in range(len(model.z)):
        assert (-1 if i != model.horizon else 1)*r[2*i] > 0
        assert (-1 if i+1 == model.horizon else 1)*r[2*i+1] > 0
    y = sp.symbols("y")
    for side in ("left", "right"):
        weights = [(_exact(z), _exact(w)) for z, w in model.time_measure(side)]
        assert all(w >= 0 for _, w in weights)
        horizon_weight = (2*r[2*model.horizon] if side == "right"
                          else -2*r[2*(model.horizon-1)+1])
        assert 0 < horizon_weight <= 1
        assert _exact(horizon_weight*(1+sum(w for _, w in weights))) == 1
        z_horizon = model.z[model.horizon-1 if side == "left" else model.horizon]
        sign = 1 if side == "right" else -1
        s = sign*(y-z_horizon)
        P = 1+1/s+sum(w*sign*(z_horizon-z)/(s*sign*(y-z)) for z, w in weights)
        assert _exact(P - model.pressure(y, side)) == 0
    for i in model.axis_corners():
        assert _exact(-4*r[2*i]*r[2*i+1] - model.corner_product(i)) == 0
    for i, row in enumerate(model.diagonal_spectral_residues()):
        scalar = sum(_exact(w)/(y-z) for z, w in zip(model.z, row))
        num = sp.Poly(sp.fraction(sp.cancel(scalar))[0], y)
        lo = model.z[i-1] if i else -sp.oo
        hi = model.z[i] if i < len(model.z) else sp.oo
        sample = hi-1 if i == 0 else lo+1 if i == len(model.z) else (lo+hi)/2
        assert num.count_roots(lo, hi) == 0
        assert sp.sign(scalar.subs(y, sample)) == (-1 if i == model.horizon else 1)
    verify_off_shell(model)
    return r


def controls():
    Q = sp.Rational
    zero = (Q(0), Q(0))
    def axis(v, u, d, f0=0, f1=0):
        return Axis(v, u, Q(d), Q(f0), Q(f1))
    a = axis((1, 0), (0, 1), 2)
    b = axis((0, 1), (1, 0), 3)
    # Positive-length Weyl data include a corner beyond two earlier finite axes.
    six = GeneralRodSystem([a, b], [b], zero, zero)
    seven = GeneralRodSystem([a, b], [a, b], zero, zero)
    for model in (six, seven):
        verify_signed(model)
        print(len(model.rods), "rods, signed static, all corners and open rods",
              tuple(_exact(model.corner_product(i)) for i in model.axis_corners()))
    split = GeneralRodSystem([axis((1, 1), (0, 1), Q(5, 7), 0, Q(-1, 7))],
                             [axis((-1, 1), (1, 0), Q(5, 7), 0, Q(1, 7))], zero, zero)
    verify_signed(split)
    rotating = GeneralRodSystem(
        [axis((1, 0), (0, 1), Q(9, 25), Q(1, 5))], [axis((0, 1), (1, 0), 1)],
        (Q(1), Q(0)), (Q(4, 5), Q(0)))
    verify_signed(rotating)
    assert any(w > 0 for _, w in rotating.time_measure("right"))
    assert any(w > 0 for _, w in rotating.time_measure("left"))
    ring = GeneralRodSystem([], [axis((0, 1), (1, 0), Q(9, 7))],
                            (Q(8, 7), Q(0)), (Q(1, 2), Q(0)))
    verify_signed(ring)
    assert tuple(ring.balance()) == (0,) and ring.corner_product(2) == Q(16, 9)
    # Two angular momenta, two finite axes before and after H, determinant three at
    # the first right axis corner, and spatial shear on an earlier rod.
    mixed = GeneralRodSystem(
        [axis((1, 2), (0, 1), Q(4, 3), Q(1, 7), Q(2, 9)),
         axis((2, 3), (1, 1), Q(5, 6), Q(-1, 5), Q(1, 8))],
        [axis((1, 2), (0, 1), Q(3, 2), Q(2, 11), Q(-2, 7)),
         axis((-1, 1), (1, 0), Q(2, 3), Q(-1, 4), Q(3, 10))],
        (Q(1, 3), Q(-2, 5)), (Q(2, 9), Q(1, 4)))
    verify_off_shell(mixed)
    assert any(_exact(v) != 0 for v in mixed.symmetry())
    actual = mixed.endpoint_residues()
    assert any(_exact(-4*actual[2*i]*actual[2*i+1]-mixed.corner_product(i)) != 0
               for i in mixed.axis_corners())
    print("split index-two control, balanced ring, and two-spin mixed-frame seven-rod control passed")


if __name__ == "__main__":
    controls()
