"""Eliminate both spatial jumps at joint balance; check all large-rod limits."""

import sympy as sp

from five_rod_joint_identity import SpatialCorners, pressure


def square():
    n,d,e,h,j,k,w,x,t,r,u = sp.symbols("n d e h j k w x t r u")
    red = SpatialCorners(n,d,e,h,j,k,w,x,t)
    s = d+e
    A,B = [(v*red.p(red.Y))[0] for v in (red.D,red.E)]
    Ap,Bp = [(v*red.p(red.Z))[0] for v in (red.D,red.E)]
    QY, QZ = (d+x)*A/d-B, (d+x)*Ap/s-Bp
    H, ell, m = e*Ap/s, d*Ap, s*A
    k0 = ell*B-m*Bp
    assert sp.cancel(m*QZ-ell*QY-k0) == 0
    ll, mm, kk, yy = sp.symbols("ell m K Q")
    disc = (ll*r+kk)**2-4*ll*(r-yy)*(ll*yy+kk)
    assert sp.expand(disc-(2*ll*yy-ll*r+kk)**2) == 0
    theta = d*red.Y/(s*red.Z)
    assert sp.cancel((QZ-theta*QY-theta*B+Bp).subs(n,0)) == 0


def limits():
    delta, n = sp.symbols("delta n")
    theta = 1-delta
    shift = delta*n
    offset = (theta-1)*(n-1)
    assert sp.expand((theta+offset)**2-4*theta*(1-shift)
                     -(1-n*delta)*(-3+(4-n)*delta)) == 0
    theta0 = (1-delta)**2
    assert sp.expand((theta0+1-theta0)**2-4*theta0-(1-4*(1-delta)**2)) == 0
    # A rational two-spin box centre excluded strictly using exact radicals.
    n,d,e,h,j,k,w,left = map(sp.Rational,(2,1,1,1,"1/3","1/2","1/5",0))
    red = SpatialCorners(n,d,e,h,j,k,w,0,0)
    A,B = [(v*red.p(red.Y))[0] for v in (red.D,red.E)]
    Ap,Bp = [(v*red.p(red.Z))[0] for v in (red.D,red.E)]
    s=d+e
    ell,m,H = d*Ap,s*A,e*Ap/s
    off = ell*B-m*Bp
    r = sp.sqrt(pressure(d,h,k,left))
    u = sp.sqrt(pressure(s,h,k,left))
    # This control lies in the excluded side of the necessary condition.
    val = sp.expand((ell*r+off)**2-4*ell*m*r*(u-H))
    print("Two-spin parameter test:",val, "sign",sp.sign(val))
    assert val.is_negative


if __name__ == "__main__":
    square()
    limits()
    print("Both sign-free polynomial squares and both winding limits passed.")
