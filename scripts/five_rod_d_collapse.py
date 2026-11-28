"""Finite D-collapse. Check the scaled diagonal and its four-rod controls."""

import sympy as sp

from five_rod_joint_identity import SpatialCorners, pair, pressure, unit


def scaled_upper(red, U):
    sigma = unit+red.t*red.E/red.e
    return pair(red.D, red.mat(red.Y, U), sigma)


def proof():
    n, d, e, j, k, w, v, f, x, g, t = sp.symbols("n d e j k w v f x g t")
    h = 1-j*w-k*v
    red = SpatialCorners(n, d, e, h, j, k, w, x, t)
    U = red.time_combination(v, f, g)
    scaled = scaled_upper(red, U)
    upper = red.entries(U)[0]
    assert sp.cancel(scaled+2*d*upper) == 0
    drop = {d:0, x:0, f:0}
    M = red.mat(red.Y,U).subs(drop)
    kappa = 1+k*(v-g)/h
    assert sp.cancel(M.det()-e*kappa) == 0
    sigma = unit + t*red.E/e
    c = sp.Matrix([-t, e+(n-1)*t])
    # Reduced skew residue at y=h of (I-cE/(y-h)) M(y).
    pole = -c*red.E*M
    assert sp.cancel(pole[0,1]-pole[1,0]-e*pair(red.E,M,sigma)) == 0
    assert red.E.col_join(red.D).det() == -1
    assert sigma.col_join(red.E).det().expand() == 1
    assert sp.cancel(sp.cancel(d*pressure(d,h,k,v-f-g)).subs(drop) - kappa) == 0


def controls():
    q = sp.Rational
    for n, e, j, w, t, want in [
            (1, q(9,7), q(8,7), q(1,2), q(0), (q(3),q(1,3),q(0))),
            (2, q(1), q(0), q(0), -q(1,3), (q(1,3),q(3),q(7,11)))]:
        h = 1-j*w
        red = SpatialCorners(n, q(0), e, h, j, q(0), w, q(0), t)
        U = red.time_combination(q(0),q(0),q(0))
        M = red.mat(h,U)
        sigma = unit+t*red.E/e
        assert pair(red.E,M,sigma) == 0
        scaled = scaled_upper(red,U)
        right = (sigma*red.p(h+e))[0]
        P = pressure(e,h,q(0),q(0))
        gap = (P-right**2)/(P+right**2)
        assert (scaled, 1/scaled, gap) == want
        print(f"n={n}: scaled upper={scaled}, doubled lower={1/scaled}, outer relative gap={gap}")


if __name__ == "__main__":
    proof()
    controls()
