"""Construct the two nonpositive-winding Bézout cofactors by exact elimination.

The endpoint polynomials are recovered from the axis chart. Each coefficient
of the two cofactors is a signed minor of the Sylvester matrix in z. This
checks their product identity in the original polynomial ring, independently
of the nested integer evaluation used by Lean.
"""

from flint import fmpz_mpoly_ctx
import sympy as sp
from sympy.polys.fields import field

from five_rod_slice_lean import determinant
from five_rod_winding_elimination import d_gauge


def endpoint_pair(negative):
    names = ["a", "b", "z", "m"] if negative else ["a", "b", "z"]
    _, a, b, z, *extra = field(" ".join(names), sp.QQ)
    context = fmpz_mpoly_ctx.get(names)
    n = -extra[0] - 1 if negative else 0
    d, s = a**2/(1-a**2), b**2/(1-b**2)
    e = s-d
    t = e*z
    if negative:
        y = e*(1-b+(n-1)*z)/(b-a*z+a*z**2)
        u = a*y*z
        x = (u-d)/n
    else:
        u = d
        y = d/(a*z)
        x = -d*t/(d+t)
    p = n*d+(n-1)*e+(n**2-1)*x+n*(n-2)*t
    qy = (-d*e/a-x*y)/u-(n-1)*e*(d+1)/y
    qz = (e*p+y*qy)/(y+e)
    k = (d+1)*p-y*qy
    inner = d_gauge(n,d,e,y-d,x,t,k) if negative else s*(1-z)-b*(y+e)
    outer = ((n-1)*e-u)*qz+(e-x)*(y+e)-e*s/b

    pair = []
    for equation in (inner, outer):
        numer = equation.numer
        assert all(c.denominator == 1 for c in numer.values())
        polynomial = context.from_dict({k: int(c) for k,c in numer.items()})
        factors = polynomial.factor()[1]
        pair.append(max(factors, key=lambda factor: factor[0].degrees()[2])[0])
    return context, pair[0], pair[1]


def coefficient(context, polynomial, power):
    terms = {}
    for degrees, value in polynomial.terms():
        if degrees[2] == power:
            index = list(degrees)
            index[2] = 0
            terms[tuple(index)] = value
    return context.from_dict(terms)


def verify(negative):
    context, p, q = endpoint_pair(negative)
    z = context.gen(2)
    dp, dq = p.degrees()[2], q.degrees()[2]
    assert (dp, dq) == ((7, 4) if negative else (2, 3))
    columns = [polynomial*z**i for polynomial, bound in ((p, dq), (q, dp))
               for i in range(bound)]
    size = len(columns)
    matrix = [[coefficient(context, col, k) for col in columns] for k in range(1, size)]
    minors = []
    for j in range(size):
        minor = [row[:j]+row[j+1:] for row in matrix]
        minors.append((-1)**j * determinant(minor))
    cofactor_p = sum(value*z**i for i,value in enumerate(minors[:dq]))
    cofactor_q = sum(value*z**i for i,value in enumerate(minors[dq:]))
    resultant = p.resultant(q, "z")
    identity = cofactor_p*p+cofactor_q*q
    assert identity == resultant
    assert len(resultant.factor()[1]) == (16 if negative else 8)
    print("n <= -1" if negative else "n = 0",
          f"degrees ({dp},{dq}), {len(minors)} signed minors,",
          f"{sum(len(poly) for poly in minors)} monomials before removing common content,",
          "exact Bézout identity verified.", flush=True)


if __name__ == "__main__":
    verify(False)
    verify(True)
