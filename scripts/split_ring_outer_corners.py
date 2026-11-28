"""Exact native exterior moments for the split-chain outer-corner obstruction."""

import sympy as sp

from five_rod_system import IDENTITY
from general_balanced_corner_controls import alternating
from general_index_form import mixed, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed


def zero(expr):
    expr = sp.sympify(expr)
    assert not expr.has(sp.Float)
    assert sp.cancel(expr) == 0


def check_side(model, residues, left):
    """Use the inward coordinate starting at the chosen exterior junction."""
    sign = 1 if left else -1
    outer = 0 if left else len(model.rods) - 1
    inner = outer + sign
    first = 0 if left else len(model.z) - 1
    horizon_pole = model.horizon if left else model.horizon - 1
    origin = model.z[first]
    distances = [sign * (z - origin) for z in model.z]
    Y, Z = distances[horizon_pole], max(distances)
    beta = (model.rods[outer].upper if left else model.rods[outer].lower)[0]
    ell, s = ([-2*residues[0], 2*residues[1]] if left
              else [2*residues[-1], -2*residues[-2]])
    direction = model.rods[inner].inverse[2]
    a = direction[2 if left else 1]
    assert direction[1 if left else 2] == 1

    # Compute all three native rows without assuming symmetry of the transfers
    # beyond the exact signed-data checks performed by the caller.
    frame = [(outer, IDENTITY[0] - beta * model.rods[outer].inverse[2]),
             (outer, model.rods[outer].inverse[2]), (inner, direction)]
    grams = []
    for i, z in enumerate(model.z):
        residue = sp.Matrix(3, 3, lambda p, q:
                            sign * mixed_rows(model, frame[p], frame[q], z, i))
        if i == first:
            assert residue == sp.diag(0, -ell, s)
        else:
            expected_sign = 1 if i == horizon_pole else -1
            assert residue.rank() <= 1
            assert (expected_sign * residue).is_positive_semidefinite
        grams.append(residue)
    column = sp.Matrix([-beta, 1, a])
    M = column * column.T + sp.diag(-1, -ell, s-1)
    assert -sum((g for i, g in enumerate(grams) if i != first), sp.zeros(3)) == M
    zero(M.det() - (ell*a**2 - (s-1)*(1-ell+ell*beta**2)))
    assert M.det() <= 0

    y = sp.Symbol("y")
    adj = model.rods[inner].inverse[2] @ model.transition(first, y, inverted=left)
    adj = adj @ model.rods[outer].basis
    basis = sp.Matrix([[1, 0, -beta], [0, 0, 1], list(adj)])
    zero(basis.det()**2 - 1/(y-origin)**2)
    exterior = sp.Matrix(model.adapted(outer, y))
    row = sp.Matrix([[1, 0, -beta]])
    g = sp.cancel((row * exterior * row.T)[0])
    zero(g.subs(y, origin) - 1/(ell*s))
    pole_sum = sum((gram[0, 0]/(sign*(y-origin)-x)
                    for gram, x in zip(grams, distances) if x), sp.S.Zero)
    zero(g - 1 - pole_sum)
    shifted = sum((Y/x-1)*(-gram[0, 0]) for gram, x in zip(grams, distances)
                  if x != 0 and x != Y)
    zero(1 - beta**2 - Y*(1-1/(ell*s)) - shifted)

    # Undo the time shift to verify the three moments and the minimization.
    undo = sp.Matrix([[1, beta], [0, 1]])
    pairs = [undo * gram[:2, :2] * undo.T for gram in grams]
    assert sum(pairs, sp.zeros(2)) == sp.diag(1, -1)
    far = sp.S.Zero
    for x, pair in zip(distances, pairs):
        if x > Y:
            assert pair[0, :] == sp.zeros(1, 2)
            far -= pair[1, 1]
    if Y < Z:
        far_index = len(model.z) - 1 if left else 0
        far_inner = len(model.rods) - 2 if left else 1
        # This mixed native residue crosses every interior rod before reaching
        # the far corner. Its terminal transfer has unit angular coefficient.
        entry = mixed(model, outer, far_inner, model.z[far_index], far_index)
        assert sign * entry == -1
        q_far = -2*residues[-2] if left else 2*residues[1]
        assert -pairs[far_index][1, 1] == 1/q_far
    assert 0 <= far <= 1 - ell/(1+ell*beta**2)
    r = (Z-Y)/Z
    assert Y*(1-1/(ell*s)) <= 1-beta**2 + r*beta**2*(1-ell/(1+ell*beta**2))
    return far


def scalar_algebra():
    p, r, t, k, beta = sp.symbols("P r t k beta", positive=True)
    t0 = 1+1/(p*(p-1))
    zero(k**2+p*(1-k*beta)**2 -
         ((1+p*beta**2)*(k-p*beta/(1+p*beta**2))**2+p/(1+p*beta**2)))
    zero(1-t+r*t*(1-p/(1+p*t)) - ((1-r)*(1-t)+r/(1+p*t)))
    zero(r/(1+p*t0) - r*(p-1)/p**2)
    zero((p-1)/p**2/(1-1/p**2) - 1/(p+1))
    zero((p+1)*(p**2-1)-p**3 - (p**2-p-1))
    u = sp.Symbol("u")
    bound = 1 - sp.sqrt(3)/2
    zero(bound*(u**2-1)-(u-2) - bound*(u-2-sp.sqrt(3))**2)


def remaining_regime():
    q = sp.Rational
    p, other = q(100), q(2)
    d, e, h = q(1, 3000), q(1, 2), q(1, 100000)
    y, w, z = d+h, e+h, d+e+h
    t, reflected_t = q(199, 100), 1 + 1/(p-1) - 1/other
    for residue, opposite, time, other_time, length, opposite_length, weight, opposite_weight, slope in (
        (p, other, t, reflected_t, d, e, y, w, 1),
        (other, p, reflected_t, t, e, d, w, y, 0),
    ):
        assert (residue-1)*(1-residue+residue*time) >= residue*slope**2
        assert 1/opposite <= 1-residue/(1+residue*time)
        assert weight*(1-1/residue**2) <= (1-opposite_length/z)*(1-time) + opposite_length/z/(1+residue*time)
        assert length*(residue**2-1) >= 1+opposite_weight*opposite*other_time/z
    assert p > other+1 and t > 1 and reflected_t < 1 and e > y


def main():
    scalar_algebra()
    remaining_regime()
    q = sp.Rational
    static = (q(0), q(0))
    models = [
        alternating((q(2, 3),), (q(1, 3), q(1))),
        alternating((q(10, 9), q(1, 3)), (q(1, 3), q(10, 9))),
        GeneralRodSystem([Axis((1, 1), (0, 1), q(5, 7), 0, q(-1, 7))],
                         [Axis((-1, 1), (1, 0), q(5, 7), 0, q(1, 7))], static, static),
        GeneralRodSystem([Axis((1, 0), (0, 1), q(9, 25), q(1, 5))],
                         [Axis((0, 1), (1, 0), q(1))], (q(1), q(0)), (q(4, 5), q(0))),
    ]
    for model in models:
        residues = verify_signed(model)
        masses = [check_side(model, residues, side) for side in (True, False)]
        print(f"{len(model.rods)} rods: opposite-side axial pole weights", *masses)

    three_right = alternating((q(3, 4),), (q(1, 3), q(7, 15), q(119, 120)))
    r = verify_signed(three_right)
    far_nodes = range(three_right.horizon + 1, len(three_right.z))
    weights = tuple(-three_right.adapted(0, three_right.z[i], i)[2, 2] for i in far_nodes)
    assert weights == (q(32, 625), 0, q(43, 125))
    assert check_side(three_right, r, True) == sum(weights)
    check_side(three_right, r, False)
    print("Seven rods with three right axes: individual far weights", weights)

    ring = GeneralRodSystem([], [Axis((0, 1), (1, 0), q(9, 7))],
                            (q(8, 7), q(0)), (q(1, 2), q(0)))
    r = verify_signed(ring)
    assert -2*r[-2] == 2*r[-1] == q(4, 3)
    assert ring.right_axes[-1].direction == (0, 1)
    assert check_side(ring, r, False) == 0
    print("Both native orientations, all scalar reductions and the balanced four-rod control passed.")


if __name__ == "__main__":
    main()
