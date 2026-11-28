"""Exact static family and an exhaustive static slice of the five-rod matrix system."""

import sympy as sp

from five_rod_system import five


def static_system(n, d, e, f, g):
    zero = sp.S.Zero
    return five(n, d, e, zero, zero, zero, zero, zero, f, zero, g)


def check_family():
    n, t = sp.symbols("n t", positive=True)
    winding = n * (n - 1)
    e = t / (winding - t**2)
    d = t * e
    system = static_system(n, d, e, -d/n, sp.S.Zero)
    assert all(sp.factor(v) == 0 for v in (*system.lower_gauges(), *system.symmetry()))
    expected = (-winding/(2*(winding+t)), -sp.S.Half, sp.S.Half, n**2*(t+1)/(2*t),
                -n/(2*t), (n-1)/(2*t), -(winding+t)/(2*t), 1/(2*(t+1)))
    assert all(sp.factor(a-b) == 0 for a, b in zip(system.endpoint_residues(), expected, strict=True))
    gaps = (1/(2*t), (winding*(t+1)+t**2)/(2*t*(t+1)))
    assert all(sp.factor(a-b) == 0 for a, b in zip(system.balance(), gaps, strict=True))
    print("All symmetry coefficients, all lower gauges, eight residues and two gaps verified symbolically.")


def check_static_slice():
    f, g, x = sp.symbols("f g x")
    unit = sp.S.One
    system = static_system(2, unit, unit, f, g)
    gauges = [sp.expand(v) for v in system.lower_gauges() if sp.expand(v) != 0]
    basis = sp.groebner(gauges, g, f)
    cubic = 6*f**3 + 27*f**2 + 33*f + 7
    g_value = -24*f**3 - 78*f**2 - 51*f - 9
    assert list(basis) == list(sp.groebner([g-g_value, (2*f+1)*cubic], g, f, domain=sp.QQ))
    assert all(basis.reduce(sp.expand(v))[1] == 0 for v in system.symmetry())
    # A nonzero residue has constant sign on an interval containing none of its roots.
    # For each irrational branch use a violated axis sign, with Sturm counts for
    # the cubic and for the corresponding univariate residue numerator.
    residues = system.endpoint_residues()
    intervals = [(-244779, -244778, 4, 1), (-178524, -178523, 0, 1), (-26698, -26697, 4, 1)]
    for lo, hi, index, wrong_sign in intervals:
        a, b = sp.Rational(lo, 100000), sp.Rational(hi, 100000)
        assert sp.Poly(cubic, f).count_roots(a, b) == 1
        residue = sp.Poly(residues[index].subs(g, g_value), f)
        assert residue.count_roots(a, b) == 0
        assert wrong_sign * residue.eval(a) > 0
    p = static_system(2, unit, unit, -sp.S.Half, sp.S.Zero)
    assert all(v == 0 for v in (*p.symmetry(), *p.lower_gauges()))
    expected = tuple(map(sp.Rational, ("-1/3", "-1/2", "1/2", 4, -1, "1/2", "-3/2", "1/4")))
    assert tuple(p.endpoint_residues()) == expected
    assert tuple(p.balance()) == (sp.S.Half, sp.Rational(5, 4))
    # Test the sign of the actual adapted diagonal on the whole of each open rod.
    # y runs over (0, ∞). Positivity of numerator and denominator coefficients
    # after cancellation suffices on each semi-infinite or finite interval.
    y = sp.symbols("y", positive=True)
    charts = (-y, y/(1+y), (1+2*y)/(1+y), (2+3*y)/(1+y), 3+y)
    for i, (chart, sign) in enumerate(zip(charts, (1, -1, 1, 1, 1), strict=True)):
        entry = sp.cancel(p.adapted(i, x)[2, 2])
        num, den = sp.fraction(sp.cancel(sign*entry.subs(x, chart)))
        if sp.LC(den, y) < 0:
            num, den = -num, -den
        for poly in (num, den):
            assert all(value > 0 for value in sp.Poly(poly, y).coeffs())
    print("Static unit-length n=2 slice: all four real branches classified; surviving branch has gaps 1/2, 5/4.")
    print("All five open-rod signature tests pass at that point.")


if __name__ == "__main__":
    check_family()
    check_static_slice()
