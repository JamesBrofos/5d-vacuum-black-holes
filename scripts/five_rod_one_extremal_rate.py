"""Exact identities for the unrestricted winding-one extremal gap estimate."""

import sympy as sp


def check():
    d, e, h = sp.symbols("d e h", positive=True)
    p, r, q, u = sp.symbols("p r q u", positive=True)
    z, gamma = sp.symbols("z gamma")
    Y, S, Z = h+d, d+e, h+d+e
    v0, vh = sp.Matrix([-Y, Y+e*z, Z]), sp.Matrix([-d, d+e*z, S])
    A = sp.Matrix([[p+q*(1-z)**2, q*(1-z)-1, 1],
                   [q*(1-z)-1, q-1-r, r*z], [1, r*z, 1-u-r*z**2]])
    B = 1-z**2
    first = (v0.T*A*vh)[0]
    second = (vh.T*A*vh)[0]
    assert sp.expand(first - (d*Y*(p-r*(1-z)**2) + e**2*B - S*Z*(u-q*z**2))) == 0
    assert sp.cancel(second - d/Y*first - h*e/Y*(e*B-S*(u-q*z**2))) == 0
    assert sp.expand(first - (Y*(d*(p-r*(1-z)**2)-e*B) - Z*(S*(u-q*z**2)-e*B))) == 0

    j, k, w = sp.symbols("j k w")
    ay, az = 1+w*(j+k)/Y, 1+w*(j+k)/Z
    by, bz = w*k/Y, w*k/Z
    theta, mu = d/S, Y/Z
    assert sp.cancel(az/ay - mu*(Z+w*(j+k))/(Y+w*(j+k))) == 0
    assert sp.cancel(theta*az/ay*by-bz - w*k/Z*(theta*(Z+w*(j+k))/(Y+w*(j+k))-1)) == 0

    def pressure(l):
        return 1 + 1/l + gamma/(l*(h+l))
    sqdiff = Z**2*pressure(S)-Y**2*pressure(d)
    assert sp.cancel(sqdiff - e*(1+2*h+d+S-h*(h+gamma)/(d*S))) == 0
    assert sp.cancel(S**2*pressure(S) - (S**2+S+S*gamma/Z)) == 0
    assert sp.cancel(h/Z + h*(h+gamma)/(S*Z) - (h*pressure(S)-h)) == 0
    assert sp.cancel(pressure(d)/(1+1/d) - pressure(S)/(1+1/S)
                     - gamma*e*(1+h+d+S)/((h+d)*(1+d)*(h+S)*(1+S))) == 0
    c = sp.symbols("c")
    assert sp.expand(4*c*(1-c) - sp.Rational(15,16)
                     - (c-sp.Rational(3,8))*(sp.Rational(5,2)-4*c)) == 0
    assert sp.factor(1-z*(1-z) - sp.Rational(3,4)) == (2*z-1)**2/4
    assert (sp.Rational(5,2))**2 > sp.Rational(15,16)
    print("Both winding-one contractions, coefficient limits, pressure difference and rate constant pass.")


if __name__ == "__main__":
    check()
