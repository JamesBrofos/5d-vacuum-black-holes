"""Singly spinning joint-balance elimination for all n <= -1 and separately n = 0."""

import sympy as sp
from flint import fmpz_mpoly_ctx
from sympy.polys.fields import field

from five_rod_system import five


def d_gauge(n, d, e, h, x, t, K):
    L = d*t + d*x + t*x
    return ((h**2-n*K+n**3*(t+x))*L
            + n**2*(2*d**2*t+2*d**2*x+2*d*e*t+2*d*e*x-2*d*t**2+2*e*t*x-2*t**2*x)
            + n*(d**3+2*d**2*e-d**2*t+d*e**2-2*d*e*t-2*d*t*x-d*x**2+e**2*x-2*e*t*x-t*x**2))


def matrix_checks():
    n,d,e,j,w,v,f,x,g,t = sp.symbols("n d e j w v f x g t")
    model = five(n,d,e,j,sp.S.Zero,w,v,f,x,g,t)
    h, Y, Z, s = model.h, model.h+d, model.h+d+e, d+e
    u, K = d+n*x, j*(f+g-h*v)
    P = n*d+(n-1)*e+(n**2-1)*x+((n-1)**2-1)*t
    qY, qZ = ((d+1)*P-K)/Y, ((s+1)*P-K)/Z
    rDp, rEm, rEp, rRm = model.endpoint_residues()[4:]
    GD, GE = model.lower_gauges()[3], model.lower_gauges()[5]
    assert sp.cancel(d*h*s*GD - d_gauge(n,d,e,h,x,t,K)) == 0
    assert sp.cancel(2*d*e*rEm + u*((n-1)*e*(d+1)/Y+qY) + x*Y) == 0
    assert sp.cancel(-2*e*s*rEp - (((n-1)*e-u)*qZ+(e-x)*Z)) == 0
    assert sp.cancel(2*s*Z*rRm - (s+1)*(u+e+(t/e)*((n-1)*e-u))) == 0
    assert sp.cancel(GE - 2*t*rEm + e*u*(d+1)/(d*Y)) == 0
    assert sp.cancel(Z*qZ-e*P-Y*qY) == 0


def proof(negative):
    symbols = ["a","b","z","m"] if negative else ["a","b","z"]
    _, a, b, z, *extra = field(" ".join(symbols),sp.QQ)
    ctx = fmpz_mpoly_ctx.get(symbols)
    A,B,W,*M = ctx.gens()
    n = -extra[0]-1 if negative else 0
    d, s = a**2/(1-a**2), b**2/(1-b**2)
    e = s-d
    t = e*z
    if negative:
        Y = e*(1-b+(n-1)*z)/(b-a*z+a*z**2)
        u = a*Y*z
        x = (u-d)/n
    else:
        u = d
        Y = d/(a*z)
        x = -d*t/(d+t)
    Z = Y+e
    P = n*d+(n-1)*e+(n**2-1)*x+((n-1)**2-1)*t
    qY = (-d*e/a-x*Y)/u-(n-1)*e*(d+1)/Y
    K = (d+1)*P-Y*qY
    qZ = (e*P+Y*qY)/Z
    first = d_gauge(n,d,e,Y-d,x,t,K) if negative else s*(1-z)-b*Z
    second = ((n-1)*e-u)*qZ+(e-x)*Z-e*s/b

    def numerator(r):
        assert all(c.denominator==1 for c in r.numer.values())
        return ctx.from_dict({k:int(c) for k,c in r.numer.items()})

    def transformed(p):
        power = max(k[0]+k[1] for k,c in p.terms())
        return sum(c*A**k[0]*B**(k[0]+k[1])*(1+A)**(p.degrees()[0]-k[0])
                   *(1+B)**(power-k[0]-k[1])*(M[0]**k[3] if negative else 1)
                   for k,c in p.terms())

    def signed(p):
        f = transformed(p)
        return ((min(f.coeffs())>0 or max(f.coeffs())<0)
                and (not negative or any(k[3]==0 for k,c in f.terms())))

    reduced = []
    for i,expr in enumerate((first,second)):
        remaining = []
        for p,mult in numerator(expr).factor()[1]:
            if p.degrees()[2] == 0:
                assert signed(p)
            elif negative and i==1 and p.degrees()[2]==1:
                assert p == A*(B+M[0]+1)*W-(M[0]+2)*B
            else:
                remaining.append((p,mult))
        assert len(remaining) == 1 and remaining[0][1] == 1
        reduced.append(remaining[0][0])
    resultant = reduced[0].resultant(reduced[1],"z")
    assert resultant
    factors = resultant.factor()[1]
    for p,mult in factors:
        if not signed(p):
            assert negative
            k = M[0]+2
            assert p == k**2*A*B-k*A+1
    print("n <= -1" if negative else "n = 0",
          "degrees", [p.degrees()[2] for p in reduced],
          "resultant sign-certified on 0<a<b<1;", len(factors), "distinct factors.")


if __name__ == "__main__":
    matrix_checks()
    proof(False)
    proof(True)
