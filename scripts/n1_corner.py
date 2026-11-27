"""Check the j₁=1, j₂=0 approach to the n=1 Myers–Perry corner exactly.

Run with uv run python scripts/n1_corner.py. Decimal examples use 100 digits.
"""

import mpmath as mp
import sympy as sp

from lens_system import balance, f0, f1, horizon_rod_length, j1, j2, lam_d, moduli_equations, n, w1, w2
from residues import residues


def check_path():
    d, t = sp.symbols("d t", positive=True)
    equation = (1 + d)**2 * t**2 - d * (t + 1 + d)
    point = {n: 1, j1: 1, j2: 0, lam_d: d, f1: -d/(1+t),
             f0: d/((1+t)*(1+d)), w2: d/((1+t)*(1+d)),
             w1: (1+d/(1+t))/(1+d)}
    h = d*t/((1+d)*(1+t))
    c_over_d_squared = ((1+t+d)/(1+d)**2 + 2*t/(1+d) + 2 + t)/(1+t)

    def remainder(poly):
        return sp.factor(sp.rem(poly, equation, t))

    for expression in [*moduli_equations(), horizon_rod_length()-h,
                       balance()-d**2*c_over_d_squared]:
        numerator = sp.cancel(expression.subs(point, simultaneous=True)).as_numer_denom()[0]
        assert remainder(numerator) == 0

    for key, residue in residues().items():
        sign = -1 if key in ("L+", "H-", "D+") else 1
        num, den = sp.cancel(sign*residue.subs(point, simultaneous=True)).as_numer_denom()
        # Each reduced numerator and denominator is positive for t,d>0.
        for factor in (remainder(num), remainder(den)):
            for poly in factor.as_numer_denom():
                assert all(c > 0 for c in sp.Poly(poly, d, t).coeffs())


def corner_values(d):
    t = (d + mp.sqrt(d*d + 4*d*(1+d)**3))/(2*(1+d)**2)
    h = d*t/((1+d)*(1+t))
    ratio = ((1+t+d)/(1+d)**2 + 2*t/(1+d) + 2+t)/(1+t)
    return h, d*d*ratio


def check_doubly_spinning_samples():
    """Continue a short distance from the exact j₂=0 solution with 160 digits."""
    variables = (lam_d, j2, f0, f1, w1, w2)
    fixed = {n: 1, j1: 1}
    equations = sp.lambdify(variables, [e.subs(fixed) for e in moduli_equations()], "mpmath")
    fields = [horizon_rod_length(), balance(), *residues().values()]
    evaluate = sp.lambdify(variables, [e.subs(fixed) for e in fields], "mpmath")
    with mp.workdps(160):
        for length in ("1e-8", "1e-24"):
            d = mp.mpf(length)
            spin2 = d**2
            t = (d + mp.sqrt(d*d + 4*d*(1+d)**3))/(2*(1+d)**2)
            ernst1 = -d/(1+t)
            ernst0 = -ernst1/(1+d)
            seed = (ernst0, ernst1, (1-ernst1)/(1+d), ernst0)

            def residual(*point):
                e1, e2, e3, e4 = equations(d, spin2, *point)
                return (e1, e2, e3/d, e4/d**2)

            point = mp.findroot(residual, seed, tol=mp.mpf("1e-110"), maxsteps=40)
            h, c, *endpoints = evaluate(d, spin2, *point)
            assert max(abs(e) for e in residual(*point)) < mp.mpf("1e-100")
            assert all(value*sign > 0 for value, sign in zip(
                endpoints, (-1, -1, 1, 1, -1, 1), strict=True))
            assert c > d*(h+d) > 0
            print(f"d={length}  j₂={mp.nstr(spin2, 4)}  C/d²={mp.nstr(c/d**2, 25)}")


if __name__ == "__main__":
    check_path()
    print("Exact checks passed for the equations, six strict signs, horizon length and balance.")
    with mp.workdps(100):
        for length in ("0.002", "1e-8", "1e-24", "1e-60"):
            d = mp.mpf(length)
            h, c = corner_values(d)
            print(f"d={length}  h={mp.nstr(h, 20)}  C={mp.nstr(c, 20)}  C/d²={mp.nstr(c/d**2, 20)}")
    check_doubly_spinning_samples()
