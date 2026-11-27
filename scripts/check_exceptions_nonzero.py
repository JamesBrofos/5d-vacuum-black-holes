"""Exact exceptional-fiber checks for notes/exceptions-nonzero.md."""

import sympy as sp

from lens_system import (
    balance, denominator, f0, f1, horizon_rod_length, j1, j2, lam_d,
    moduli_equations, n, w1, w2,
)
from residues import assert_equal, horizon_numerator, residues

w, v, eta = sp.symbols("w v eta", nonzero=True)
u, s = sp.symbols("u s", positive=True)
Q = u*v
B = eta*u*(1-v)
X = 1 - 1/eta
d = (Q-1)*(1+X) - (s-1)*B
h = v*(1-u)
point = {
    w1: w, w2: (u-1+X)/(n*w), j1: (Q+B)/w, j2: -n*B/w,
    f0: (u-1)/(n*w), f1: -d/n, lam_d: d,
}


def on_fiber(expr):
    """Use w²=u and n²=s after substituting all seven physical parameters."""
    expr = expr.xreplace(point).subs({u: w**2, s: n**2})
    num, den = sp.fraction(sp.cancel(expr))
    return sp.factor(num.expand().subs({w**2: u, n**2: s}) /
                     den.expand().subs({w**2: u, n**2: s}))


def check_physical_equations():
    for equation in moduli_equations():
        assert_equal(on_fiber(equation), 0)
    assert_equal(on_fiber(denominator()), s*d*v)
    assert_equal(on_fiber(horizon_rod_length()), h)
    axis = residues()
    assert_equal(on_fiber(axis["R-"]), B/(2*(h+d)))
    left = (1-Q)*(h+d+h*B/Q)
    assert_equal(on_fiber(axis["L+"]), -left/(2*h*(h+d)))
    assert_equal(on_fiber(balance()), d*(2*(h+d)+(1-v)*(1+(s-2)*eta*u)))


def interval_substitution(expr, var, lo, hi, positive_var):
    """Clear (1+y)^degree after replacing var by (lo+hi*y)/(1+y)."""
    poly = sp.Poly(expr, var)
    return sum(
        coeff*(lo+hi*positive_var)**power*(1+positive_var)**(poly.degree()-power)
        for (power,), coeff in poly.terms()
    )


def check_two():
    """Check the three coefficient polynomials and their signs on both k intervals."""
    q, z, m, c, y = sp.symbols("q z m c y")
    upper = on_fiber(horizon_numerator(0, h, lam_d)).subs(s, 4)
    poly = sp.cancel(-4*u**2*eta**3*upper/((1-u)*(1-u*v)))
    poly = sp.cancel(poly.subs(v, q/u).subs(u, q+z*(1-q)))
    coeffs = sp.Poly(interval_substitution(poly, q, 0, 1, m), m)
    assert coeffs.degree() == 2
    polys = [sp.cancel(coeffs.nth(0)/z), coeffs.nth(1), coeffs.nth(2)]
    for lo, hi, upper_z in [
        (0, sp.Rational(1, 3), sp.Integer(1)),
        (sp.Rational(1, 3), sp.Rational(1, 2), (1-2*eta)/(3*eta**2)),
    ]:
        for poly in polys:
            z_degree = sp.degree(poly, z)
            transformed = sp.cancel(
                sp.denom(upper_z)**z_degree*interval_substitution(poly, z, 0, upper_z, y)
            )
            cert = sp.Poly(interval_substitution(transformed, eta, lo, hi, c), c, y)
            assert min(cert.coeffs()) > 0 and cert.TC() > 0


def check_limiting_family():
    endpoint = {u: sp.Rational(361, 400), eta: sp.Rational(2, 5), v: 1}
    for length, expected in [
        (0, 1521*(1444*s-12555)/(462080000*s)),
        (h, 177957*(19*s-81)/(2432000000*s)),
    ]:
        assert_equal(on_fiber(horizon_numerator(length, h, lam_d)).subs(endpoint), expected)
    assert_equal(h.subs(endpoint), sp.Rational(39, 400))
    assert_equal(d.subs(endpoint), sp.Rational(39, 800))
    sample = {
        n: 3, w1: sp.Rational(19, 20), w2: -sp.Rational(213, 380),
        j1: sp.Rational(949943, 1000000), j2: -sp.Rational(57, 500000),
        lam_d: sp.Rational(1940253, 40000000), f0: -sp.Rational(13, 380),
        f1: -sp.Rational(646751, 40000000),
    }
    for eq in moduli_equations():
        assert_equal(eq.subs(sample), 0)
    assert horizon_rod_length().subs(sample) > 0 and lam_d.subs(sample) > 0
    assert_equal((1 - w1*(w1-n*f0)).subs(sample), 0)
    axis = residues()
    assert all(sign*axis[label].subs(sample) > 0 for label, sign in {
        "L+": -1, "H-": -1, "H+": 1, "D-": 1, "D+": -1, "R-": 1,
    }.items())
    ratio = balance()/(lam_d*(lam_d+horizon_rod_length()))
    assert_equal(ratio.subs(sample), sp.Rational(11693834, 5839863))
    ring = {n: 0, w1: sp.Rational(1, 2), j1: sp.Rational(8, 7),
            lam_d: sp.Rational(9, 7), j2: 0, w2: 0, f0: 0, f1: 0}
    assert_equal(ratio.subs(ring), 0)
    assert_equal((1 - w1*(w1-n*f0)).subs(ring), sp.Rational(3, 4))



def sample_near_endpoint():
    """Evaluate original equations and endpoint signs at two scales on the missed fiber."""
    signs = {"L+": -1, "H-": -1, "H+": 1, "D-": 1, "D+": -1, "R-": 1}
    rod_residues = residues()
    for winding in (3, 10):
        for digits in (8, 24):
            gap = sp.Rational(1, 10**digits)
            params = {n: winding, s: winding**2, w: sp.Rational(19, 20),
                      u: sp.Rational(361, 400), eta: sp.Rational(2, 5), v: 1-gap}
            sample = {n: winding, **{key: value.subs(params) for key, value in point.items()}}
            for equation in moduli_equations():
                assert_equal(equation.subs(sample), 0)
            assert all(sign*rod_residues[label].subs(sample) > 0 for label, sign in signs.items())
            length = horizon_rod_length().subs(sample)
            assert length > 0 and sample[lam_d] > 0
            ratio = balance().subs(sample)/(sample[lam_d]*(length+sample[lam_d]))
            assert ratio > 2
            print(f"n={winding}, 1-v=1e-{digits}, ratio excess={sp.N(ratio-2, 60)}")


if __name__ == "__main__":
    check_physical_equations()
    check_two()
    check_limiting_family()
    sample_near_endpoint()
    print("Exceptional reconstruction, strict ratio, n=2 exclusion and |n|≥3 limits passed.")
