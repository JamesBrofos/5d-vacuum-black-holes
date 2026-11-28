"""Check the reduced left residues, time identity and a signed rotating split witness."""

import sympy as sp

from five_rod_split import SplitSystem


def main():
    d, e, j, w, f = sp.symbols("d e j w f")
    zero = sp.S.Zero
    model = SplitSystem(0, 0, d, e, j, zero, w, zero, f, zero, zero, zero)
    h = model.h
    left, lower = model.endpoint_residues()[:2]
    X = j*f
    assert sp.cancel(-2*left - (d+h)/(d+h+e)) == 0
    assert sp.cancel(2*lower - 1 - ((1+e)*d+1+e-X)/(d*(d+h))) == 0
    # The horizon/D gauges are homogeneous in the odd fields. The surviving
    # horizon time entry gives the scalar identity directly with j undivided.
    gauges = model.lower_gauges()
    target = d*j*j-X*(1+e-X)
    assert sp.cancel(target + d*j*h*gauges[2]) == 0
    Q = sp.Rational
    point = SplitSystem(0, 0, Q(9,25), Q(1), Q(1), zero, Q(4,5), zero,
                        Q(1,5), zero, zero, zero)
    assert all(v == 0 for v in point.symmetry())
    assert all(v == 0 for v in point.lower_gauges())
    assert list(point.endpoint_residues()) == [-Q(7,39), Q(27,4), -Q(25,2), -Q(1,3),
                                               Q(1,4), Q(7,25), -Q(39,50), Q(25,36)]
    print("Split left residues, undivided time gauge and rational rotating witness passed.")


if __name__ == "__main__":
    main()
