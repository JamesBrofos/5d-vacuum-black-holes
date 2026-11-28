"""Check the left exterior time-axis minor, spin bound and pressure comparison."""

import sympy as sp

from five_rod_system import five


def check():
    ell, f = sp.symbols("ell f")
    z = sp.Matrix([f, 1])
    block = sp.diag(1, -1) + ell*z*z.T
    assert sp.expand(block.det() - (ell*(1 - f**2) - 1)) == 0
    h, l, k = sp.symbols("h l k", positive=True)
    pressure = 1 + 1/l + k/(l*(h + l))
    assert sp.cancel(pressure/(1 + 1/l) - 1 - k/((h + l)*(1 + l))) == 0

    Q = sp.Rational
    for n, d, e, x, t, expected in [(0, Q(1,6), Q(1,2), -Q(1,12), Q(1,6), Q(24,35)),
                                     (2, Q(1), Q(1), -Q(1,2), Q(0), Q(2,3))]:
        z = Q(0)
        system = five(n, d, e, z, z, z, z, z, x, z, t)
        assert not any(system.symmetry()) and not any(system.lower_gauges())
        rr = system.endpoint_residues()
        assert all(a*b > 0 for a, b in zip(rr, (-1,-1,1,1,-1,1,-1,1)))
        y = sp.symbols("y")
        K = sp.Matrix(system.adapted(0, y))
        two = K.extract((0,2), (0,2)).applyfunc(sp.cancel)
        coeff = two.applyfunc(lambda v: sp.limit(y*(v - sp.limit(v, y, sp.oo)), y, sp.oo))
        assert coeff == sp.diag(1, -1)
        parts = [two.applyfunc(lambda v: sp.cancel((y-a)*v).subs(y,a)) for a in system.z]
        assert sum(parts, sp.zeros(2)) == coeff
        assert all((sg*M).is_positive_semidefinite for sg,M in zip((-1,1,-1,-1),parts))
        assert -2*rr[0] == expected < 1
    off = five(0, *map(Q, (1,1,0,0,0,0,0,0,0,5)))
    assert -2*off.endpoint_residues()[0] == Q(7,6)
    assert any(off.symmetry())
    print("Left time-axis minor, pressure comparison, two signed controls and sign-failure control pass.")


if __name__ == "__main__":
    check()
