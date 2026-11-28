"""Eliminate both spatial jumps at joint balance; check all large-rod limits."""

import argparse
import csv
from decimal import Decimal, localcontext
from pathlib import Path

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


def sample_test(directory):
    """Evaluate the projected test at the published decimal surface coordinates."""
    with localcontext() as ctx:
        ctx.prec = 60
        for winding in range(-3,5):
            counts = [0,0,0]
            total = 0
            with (directory / f"n{winding:+d}.csv").open() as stream:
                for point in csv.DictReader(stream):
                    n = Decimal(winding)
                    d,e,j,k,w,v,f,g = [Decimal(point[key]) for key in
                                         ("d","e","j1","j2","w1","w2","f0D","f0E")]
                    h = 1-j*w-k*v
                    s,Y,Z = d+e,h+d,h+d+e
                    r,u = [(1+1/i+k*(v-f-g)/(i*(h+i))).sqrt() for i in (d,s)]
                    A,Ap = [n+w*(n*j+k)/y for y in (Y,Z)]
                    B,Bp = [n-1+w*((n-1)*j+k)/y for y in (Y,Z)]
                    H = e*Ap/s
                    ell,m = (d*Y,s*Z) if winding==0 else (d*Ap,s*A)
                    offset = ell*B-m*Bp
                    terms = ((ell*r+offset)**2,4*ell*m*r*(u-H))
                    value = terms[0]-terms[1]
                    norm = sum(abs(x) for x in terms)
                    if norm and value < -Decimal("1e-12")*norm:
                        counts[0] += 1
                        counts[1] += point["kind"] == "DE"
                        counts[2] += point["kind"] == "ER"
                    total += 1
            print(winding,total,*counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples",type=Path)
    args = parser.parse_args()
    square()
    limits()
    print("Both sign-free polynomial squares and both winding limits passed.")
    if args.samples:
        sample_test(args.samples)
