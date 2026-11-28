"""Static primitive five-rod chains approaching the sharp outer pressure ratio."""

import numpy as np
import sympy as sp

from axis_corner_endpoint import product, transfer
from five_rod_system import RodSystem


def system(m, t):
    p = m*t+1
    d, e = m*t, t
    x = -m*d/p
    z = sp.S.Zero
    r = RodSystem((0,m),(d,e),((z,x),(z,z)),(z,z),(z,z))
    inv = sp.Matrix([[1,0,0],[0,m,1],[0,p,t]])
    assert sp.expand(inv.det()+1)==0
    r.rods[2].inverse = np.array(inv)
    r.rods[2].basis = np.array(inv.inv())
    r.rods[0].upper = z,t*d/p
    r.rods[-1].lower = z,-m*e
    return r


def symbolic_endpoints():
    m,t = sp.symbols("m t",positive=True)
    r = system(m,t)
    for val in (*r.symmetry(),*r.lower_gauges()):
        assert sp.cancel(val)==0
    # Residues in k. D has horizon index mt+1 and both ordinary corner determinants are units.
    p,d,e = m*t+1,m*t,t
    expected = (-(d+1)/(2*(d+e+1)),-sp.Rational(1,2),sp.Rational(1,2),
                p*p*(d+e)/(2*d),-e*p/(2*d),(d+1)/(2*p*e),
                -(d+e+1)/(2*e),e/(2*(d+e)))
    for actual,wanted in zip(r.endpoint_residues(),expected,strict=True):
        assert sp.cancel(actual-wanted)==0
    q,u = -2*expected[-2],2*expected[-1]
    assert sp.cancel(q/u-(m+1)**2-(m+1)/t)==0
    assert sp.cancel(-4*expected[4]*expected[5]-(1+1/d))==0
    assert sp.cancel(q*u-(1+1/(d+e)))==0
    return r,m,t


def positive_coefficients(expr,variables):
    poly = sp.Poly(expr,*variables)
    return all(c>0 for c in poly.coeffs())


def whole_rods(r,m,t):
    y,x=sp.symbols("y x")
    # sign of the common denominator and of the physical diagonal on each interval
    den_sign = [1,-1,1,-1,1]
    required = [1,-1,1,1,1]
    counts = []
    for i,a in enumerate(r.rods):
        back = product(transfer(r,k,y,True) for k in reversed(range(i)))
        forward = product(transfer(r,k,y,False) for k in range(i,len(r.z)))
        inv=sp.Matrix(a.inverse)
        raw=-inv*back*sp.diag(-1,1,-1)*forward.T*inv.T
        assert all(sp.cancel(entry)==0 for entry in raw-raw.T)
        if i==0:
            spectral=sp.diag(-1,1,-1)*forward
            assert all(sp.cancel(entry)==0 for entry in spectral-spectral.T)
        num=sp.factor(raw[2,2])
        pol=sp.Poly(num,y)
        low=r.z[i-1] if i else 0
        high=r.z[i] if i<4 else 0
        if i==0:
            cert=num.subs(y,-x)
        elif i==4:
            cert=num.subs(y,low+x)
        else:
            cert=sp.cancel((1+x)**pol.degree()*num.subs(y,(low+high*x)/(1+x)))
        top,bottom=sp.fraction(sp.factor(cert*den_sign[i]*required[i]))
        assert positive_coefficients(sp.expand(top),(x,m,t)), (i,sp.factor(top))
        assert positive_coefficients(sp.expand(bottom),(x,m,t)), (i,sp.factor(bottom))
        counts.append((len(sp.Poly(top,x,m,t).terms()),len(sp.Poly(bottom,x,m,t).terms())))
    print("Positive coefficient counts per open rod (numerator, denominator):",counts)


if __name__=="__main__":
    r,m,t=symbolic_endpoints()
    whole_rods(r,m,t)
    print("Unimodular frames, full skew and gauges, eight signed residues, two products and sharp ratio pass.")
