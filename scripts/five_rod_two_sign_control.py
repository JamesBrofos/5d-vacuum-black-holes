"""Exact two-sign, jointly balanced counterexample at winding two."""

import sympy as sp

from five_rod_system import five


def check():
    w = sp.Symbol("w")
    field = sp.QQ.alg_field_from_poly(sp.Poly(w**2 - 55, w))
    v, zero, one = field.unit, field.zero, field.one
    d = 4 * (28*v + 55) / 495
    e = (32*v + 275) / 165
    h = (77 - 4*v) / 110
    x, t = (77 - 58*v) / 660, e/2
    f = (255262*v + 1746175) / 178200
    g = (44977*v + 358069) / 29700
    model = five(2, d, e, one, zero, 1-h, zero, f, x, g, t)
    assert model.h == h
    gauges = model.lower_gauges()
    assert gauges[3] == zero and gauges[5] == zero
    assert all(value == zero for value in model.symmetry()[-2:])
    left, _, _, dm, dp, em, ep, rm = model.endpoint_residues()
    assert dp == -(2*v + 7)/36 and em == -dp
    assert ep == -(2*v + 13)/51 and rm == -ep
    assert dm == -320*(2*v + 13)/459 and left == (10*v - 73)/19
    assert all(value == zero for value in model.balance())

    # Choose the positive embedding. 741/100 < sqrt(55) < 742/100.
    lower, upper = sp.Rational(741, 100), sp.Rational(742, 100)
    assert lower**2 < 55 < upper**2
    for value in (d, e, h, em, rm, -dm, left):
        # All seven expressions are affine in sqrt(55).
        slope, constant = (sp.Rational(k.numerator, k.denominator) for k in value.to_list())
        assert min(slope*lower + constant, slope*upper + constant) > 0
    print("n=2, j2=0: positive lengths, two positive residues, two spatial gauges,")
    print("the two retained spectral skews, and both exact corner balances. r_D^- < 0.")


if __name__ == "__main__":
    check()
