"""Check the joint-balance sign restrictions for positive winding and j2 = 0."""

import sympy as sp
from flint import fmpz_mpoly_ctx
from sympy.polys.fields import field

from five_rod_system import five


def matrix_identities():
    n, d, e, j, w, v, f, x, g, t = sp.symbols("n d e j w v f x g t")
    rod = five(n, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    h = rod.h
    Y, Z, s = h + d, h + d + e, d + e
    L = d*t + (d+t)*x
    rL, _, _, rD, _, rE, _, rR = rod.endpoint_residues()
    GD, GE = rod.lower_gauges()[3::2]
    K = j*(f + g - h*v)
    P = n*d + (n-1)*e + (n**2-1)*x + n*(n-2)*t
    qY, qZ = ((d+1)*P-K)/Y, ((s+1)*P-K)/Z
    u, z = d+n*x, t/e
    nu1 = (e+u*(1-z)+(n-1)*t)/s
    nu2 = (x*(1-z)+t)/s
    assert sp.cancel(2*Y*Z*rL - n*L - h*(n*(t+x)-t-Y)) == 0
    assert sp.cancel(2*h*L*rD + d*n*s - h*(d+t)*GD) == 0
    assert sp.cancel(GE - 2*t*rE + e*u*(d+1)/(d*Y)) == 0
    assert sp.cancel(2*d*e*rE + u*((n-1)*e*(d+1)/Y+qY) + x*Y) == 0
    assert sp.cancel(2*Z*rR-(s+1)*nu1) == 0
    assert sp.cancel(Z*qZ - e*P - Y*qY) == 0

    # Spatial block of A_E(Z) A_D(Z) M(Z). Its skew is exactly nu.q.
    D, E = sp.Matrix([[n, 1]]), sp.Matrix([[n-1, 1]])
    AD = sp.eye(2)-sp.Matrix([-x,u])*D/s
    AE = sp.eye(2)-sp.Matrix([-t,e+(n-1)*t])*E/e
    block = AE*AD*sp.Matrix([[0,qZ],[0,Z]])
    assert sp.cancel(block[0,1]-block[1,0]-nu1*qZ-nu2*Z) == 0

    a, b, zz, uu = sp.symbols("a b z u")
    left = n*L+h*(n*(t+x)-t-Y)
    # Both joint residue values have already been imposed at this point.
    reduced = left.subs({x:(uu-d)/n, t:e*zz}).expand()
    outer_balance = e + uu*(1-zz) + (n-1)*e*zz - b*Z
    assert sp.factor((reduced - Y*outer_balance - Y*Z*(a*zz**2+b-1))
                     .subs(uu,a*Y*zz)) == 0


def negative_jump():
    names = ["a", "b", "z", "m"]
    _, a, b, z, m = field(" ".join(names), sp.QQ)
    n = m+2
    d, s = a**2/(1-a**2), b**2/(1-b**2)
    e = s-d
    delta = b-a*z+a*z*z
    Y = e*(1-b+(n-1)*z)/delta
    Z, t, u = Y+e, e*z, a*Y*z
    x = (u-d)/n
    P = n*d+(n-1)*e+(n**2-1)*x+n*(n-2)*t
    qY = (-d*e/a-x*Y)/u-(n-1)*e*(d+1)/Y
    qZ = (e*P+Y*qY)/Z
    outer_skew = b*qZ+x*(1-z)+t

    ctx = fmpz_mpoly_ctx.get(names)
    A, B, W, M = ctx.gens()
    def integer_poly(poly):
        assert all(c.denominator == 1 for c in poly.values())
        return ctx.from_dict({k:int(c) for k,c in poly.items()})

    numerator = integer_poly(outer_skew.numer)
    factors = numerator.factor()[1]
    assert len(factors) == 2 and (B,1) in factors
    Q, multiplicity = next((p,k) for p,k in factors if p != B)
    assert multiplicity == 1 and Q.degrees() == (3,3,4,3)
    denominator = integer_poly(outer_skew.denom)
    expected = (M+2)*W*(B-1)*(B+1)*(A-1)*(A+1)*(A*W**2-A*W+(M+1)*W+1)
    assert denominator in (expected,-expected)

    # b = B/(1+B), a = A*b/(1+A),
    # z = -W/[(1+B)(1+M)(1+W)]. These substitutions exhaust the negative chart.
    da, _, dz, _ = Q.degrees()
    total = max(i+j+k for (i,j,k,l),c in Q.terms())
    transformed = sum(
        c*(-1)**k*A**i*B**(i+j)*W**k*M**l *
        (1+A)**(da-i)*(1+B)**(total-i-j-k)*(1+W)**(dz-k)*(1+M)**(dz-k)
        for (i,j,k,l),c in Q.terms()
    )
    assert len(transformed) == 811
    assert min(transformed.coeffs()) == 1 and max(transformed.coeffs()) == 6757
    assert any(k[3] == 0 for k,c in transformed.terms())
    print("Negative-jump quartic has 811 positive coefficients after substitution.")


if __name__ == "__main__":
    matrix_identities()
    negative_jump()
