"""Eliminate all static fluxes and lengths in the six surveyed five-rod windings."""

import sympy as sp

from five_rod_system import five


def normalized_system(n, d, y, u, v):
    zero = sp.S.Zero
    data = five(n, d, d*y, zero, zero, zero, zero, zero, d*u, zero, d*v)
    gauges = data.lower_gauges()
    assert all(sp.cancel(gauges[i]) == 0 for i in (0, 1, 2, 4))
    # The lower-gauge components are residues in the doubled spectral coordinate.
    residuals = (gauges[3], gauges[5], *data.balance())
    factors = (1+y, y, 2*d*y, 2*d*y*(1+y))
    equations = [sp.cancel(r*c) for r, c in zip(residuals, factors, strict=True)]
    assert all(q.is_polynomial() for q in equations)
    return data, equations


def check():
    d, y, u, v = sp.symbols("d y u v")
    for n in (-2, -1, 0, 1, 2, 3):
        data, equations = normalized_system(n, d, y, u, v)
        basis = sp.groebner(equations, v, u, d, y, domain=sp.QQ)
        eliminated, = (p for p in basis if p.free_symbols <= {y})
        if n != 0:
            positive_factor = sp.Poly(sp.cancel(eliminated/y**2), y)
            assert min(positive_factor.all_coeffs()) > 0
            print(f"n={n}: y^2 times a strictly positive polynomial of degree "
                  f"{positive_factor.degree()} in y.")
        if n == 1:
            first, second, third, fourth = equations
            assert sp.expand(first+second+fourth-(2*d+1)*(v+y)) == 0
            assert sp.expand(second.subs(v,-y)-y*((2*d+1)*u+d)) == 0
            assert sp.expand((third+fourth).subs(v,-y)+3*d*y*(u+1)) == 0
        if n == 0:
            # A positive root survives both corner equations. Its inner upper
            # axis residue has the opposite sign to the required sign.
            quartic = y**4 - 2*y**3 + 4*y**2 - 3*y - 1
            assert sp.expand(eliminated-y**2*quartic) == 0
            assert sp.Poly(quartic, y).count_roots(0, 1) == 0
            length = (y**3-2*y**2+5*y-4)/3
            flux_d = (y+1)*(y**2-y+2)/3
            flux_e = -(2*y**3-3*y**2+2*y+4)/9
            for variable, value in ((d, length), (u, flux_d), (v, flux_e)):
                assert basis.reduce(sp.expand(y**2*(variable-value)))[1] == 0
            reduced = sp.cancel(data.endpoint_residues()[4].subs({d:length, u:flux_d, v:flux_e}))
            num, den = sp.fraction(reduced)
            assert sp.rem(num*sp.invert(den, quartic, y), quartic, y) == (y**3+4*y-1)/6
            print("n=0: positive length forces y>1 and r_D^+=(y^3+4y-1)/6>0.")


if __name__ == "__main__":
    check()
