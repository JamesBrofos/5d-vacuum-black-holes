"""Verify the repeated-axis horizon transfer and endpoint mass estimate on native LT data."""
import sympy as sp

from general_index_form import mixed, mixed_rows
from bubble_five_rod import check_spherical_moments, check_original_frames
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import two_spin_control


def verify(model, label):
    assert model.horizon == 1 and len(model.right_axes) >= 1
    assert list(model.rods[0].inverse[2]) == list(model.rods[2].inverse[2])
    h = model.h
    j2 = model.spins[1]
    def row(index):
        return index, model.rods[index].inverse[2]

    def check_zero(value):
        expr = sp.sympify(value)
        assert not expr.has(sp.Float)
        assert sp.cancel(expr) == 0

    # The canonical row in the left frame uses the two intervening native transitions.
    y = sp.Symbol('y')
    p_h = sp.Matrix(model.transition(0, y, True))
    p_1 = sp.Matrix(model.transition(1, y, True)) * p_h
    left, horizon, first = [sp.Matrix([model.rods[i].inverse[2]]) for i in range(3)]
    for entry in (y-h)*first*p_1 - y*left - j2*horizon*p_h:
        check_zero(entry)
    residues = verify_signed(model)
    assert len(residues) == 2*len(model.z)
    mixed_mass = []
    for i, x in enumerate(model.z):
        cross = mixed(model, 0, 2, x, i)
        if i <= 1:
            assert cross == 0
            continue
        mass = -cross
        c2 = -mixed(model, 0, 0, x, i)
        d2 = -mixed(model, 2, 2, x, i)
        cb = -mixed_rows(model, row(0), row(1), x, i)
        check_zero((x-h)*mass - x*c2 - j2*cb)
        check_zero(mass**2 - c2*d2)
        if j2 == 0:
            check_zero(mass - (x-h)*d2/x)
            assert mass >= 0
        mixed_mass.append(mass)
    assert sum(mixed_mass) == 1
    ell, hm, hp = -2*residues[0], -2*residues[1], 2*residues[2]
    w1, w2 = model.velocities
    beta = model.rods[0].upper[0]
    residue_product = ell*hp
    shifted = cb_shift = c_total = 0
    for i in range(2, len(model.z)):
        x = model.z[i]
        c2 = -mixed(model, 0, 0, x, i)
        b2 = -mixed_rows(model, row(1), row(1), x, i)
        cb = -mixed_rows(model, row(0), row(1), x, i)
        c_total += c2
        cb_shift += cb - w2*c2
        shifted += b2-2*w2*cb+w2**2*c2
    check_zero(c_total - (1-residue_product))
    check_zero(cb_shift - residue_product*(w2-beta))
    check_zero(shifted - (1-hm-w1**2-residue_product*(w2-beta)**2))
    gamma = j2*beta
    check_zero(j2**2-residue_product*gamma*(h+gamma))
    check_zero(sum(x*weight for x, weight in model.time_measure('left')) - (1-h-gamma))
    q1, qk = -2*residues[4], -2*residues[-2]
    assert q1 == -mixed(model, 2, 2, model.z[2], 2)
    last = len(model.z)-1
    check_zero(-mixed(model, 0, 0, model.z[last], last)*qk - 1)
    r_index = len(model.rods)-1
    V = (r_index, model.rods[r_index].inverse[2]+w1*model.rods[r_index].inverse[0])
    V_weights = [mixed_rows(model, V, V, x, i) for i, x in enumerate(model.z)]
    assert V_weights[0] == V_weights[1] == 0
    check_zero(sum(V_weights) - (1-w1**2))
    check_zero(V_weights[-1]-2*residues[-1]*(1+w1*model.rods[-1].lower[0])**2)
    if len(model.right_axes) > 1:
        check_zero(V_weights[2]*2*residues[5]-1)
        assert all(weight >= 0 for weight in V_weights)
    if j2 == 0:
        d, total = model.lengths[1], sum(model.lengths[1:])
        inner, outer = d*q1/(h+d), (h+total)/(total*qk)
        assert mixed_mass[0] == inner and mixed_mass[-1] == outer
        if len(mixed_mass) == 1:
            assert inner == outer == 1
        else:
            assert inner + outer <= 1
            first_l, last_l = 2*residues[5], 2*residues[-1]
            delta = max(abs((q-l)/(q+l)) for q,l in ((q1, first_l), (qk, last_l)))
            theta = sp.sqrt((1-delta)/(1+delta))
            assert sp.simplify(theta*(sp.sqrt(d*(d+1))/(h+d)
                +(h+total)/sp.sqrt(total*(total+1)))) <= 1
    print(label, 'individual mixed masses', tuple(mixed_mass))


def main():
    check_spherical_moments()
    check_original_frames()
    q = sp.Rational
    zero = q(0), q(0)
    def left(length):
        return Axis((0, 1), (1, 0), q(length))
    def right(length):
        return Axis((1, 0), (0, 1), q(length))
    ring = GeneralRodSystem([], [left('9/7')], (q(8, 7), q(0)), (q(1, 2), q(0)))
    verify(ring, 'four-rod balanced ring')
    for sign1 in (-1, 1):
        for sign2 in (-1, 1):
            verify(two_spin_control(sign1, sign2), 'balanced two-spin PS ring')
    for axes in [[left('1/4'), right('1/3'), left('1/5')],
                 [left('1/4'), right('1/3'), left('1/5'), right('1/7'), left('1/8')]]:
        model = GeneralRodSystem([], axes, zero, zero)
        verify(model, f'{len(model.rods)}-rod signed static ring')


if __name__ == '__main__':
    main()
