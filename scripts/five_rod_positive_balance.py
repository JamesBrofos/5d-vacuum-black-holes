"""Exact positive-coefficient certificates on the remaining positive-jump charts."""

import json
from fractions import Fraction
from math import lcm
from pathlib import Path

import sympy as sp
from flint import fmpz_mpoly_ctx


def expressions(n, H, U, k, z):
    m = n - 1
    scaled_p = (1+(n*n-1)*U)*z+n*m*k+n*n*(n-2)*k*z
    first = k+U*z*(1-z)+m*k*z
    second = U**2*k*scaled_p-H**2*z**2*(n*k*(1+m*z)-(1-U)*U)
    F = -first*second-U**2*z*(H*z+k)**2*(n*k-(1-U)*(1-z))
    A = H*z*(k*(1+m*z)-U*(1-z+z*z))-U*k
    G = 1-U-(m+U)*k
    return F, [A, G, 1-U, 1-m*k]


def verify_reduction():
    n, H, U, k, z = sp.symbols("n H U k z")
    e, a, x = k/z, U/(H*z), (U-1)/n
    b = (e+U*(1-z)+(n-1)*k)/(H+e)
    P = n+(n-1)*e+(n**2-1)*x+n*(n-2)*k
    qY = (-e/a-x*H)/U-(n-1)*e/(a**2*H)
    qZ = (e*P+H*qY)/(H+e)
    F, (A, G, _, _) = expressions(n,H,U,k,z)
    assert sp.cancel(F+n*U**2*z*(H*z+k)**2*(b*qZ+x*(1-z)+k)) == 0
    assert sp.cancel(A-(b-a)*H*z**2*(H+e)) == 0
    assert sp.expand(G+n*(k+(1+k)*x)) == 0


def verify_certificate():
    ctx = fmpz_mpoly_ctx.get(["M", "V", "U", "k", "w"])
    M, V, U, k, w = ctx.gens()
    F, generators = expressions(M+2,V+1,U,k,w)
    path = Path(__file__).with_name("five_rod_positive_coefficients.json")
    rows = json.loads(path.read_text())

    def transform(p, chart):
        if chart == "upper":
            return p.compose(M,V,U,k,1+w)
        degree = p.degrees()[4]
        return sum(c*M**i*V**j*U**l*k**h*w**r*(1+w)**(degree-r)
                   for (i,j,l,h,r),c in p.terms())

    for chart, count in (("lower",703),("upper",744)):
        data = rows[chart]
        assert len(data) == count
        lhs = transform(F,chart)
        factors = [transform(p,chart) for p in generators]
        coefficients = [Fraction(int(row[9]), int(row[10])) for row in data]
        assert all(c > 0 for c in coefficients)
        denominator = lcm(*(c.denominator for c in coefficients))
        rhs = ctx.constant(0)
        for row, coefficient in zip(data,coefficients,strict=True):
            assert all(isinstance(i,int) and i >= 0 for i in row[:9])
            term = ctx.from_dict({tuple(row[4:9]):int(denominator*coefficient)})
            for g,j in zip(factors,row[:4],strict=True):
                term *= g**j
            rhs += term
        assert rhs == denominator*lhs
        assert any(row[4] == 0 and row[8] == 0 for row in data)
        print(f"{chart} chart verified, {count} strictly positive coefficients")

if __name__ == "__main__":
    verify_reduction()
    verify_certificate()
