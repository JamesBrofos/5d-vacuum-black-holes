"""General-winding time elimination and corner products from the five-rod matrices."""

import argparse
import csv
from pathlib import Path

import sympy as sp

from five_rod_system import RodSystem, five


def row(*entries):
    return sp.Matrix([entries])


unit = row(1, 0)
ax2 = row(0, 1)


def pair(left, mat, right):
    return (left * mat * right.T)[0]


def pressure(s, h, k, left_time):
    return 1 + 1/s + k*left_time/(s*(h+s))


class SpatialCorners:
    """The two by two spatial block after collecting the finite transfers."""

    def __init__(self, n, d, e, h, j, k, w, x, t):
        self.d, self.e, self.h, self.j, self.k, self.w = d, e, h, j, k, w
        self.x, self.t, self.X = x, t, d+x
        self.Y, self.Z = h+d, h+d+e
        self.D = row(n, 1)
        self.E = row(n-1, 1)
        self.spin = row(j, k).T
        self.P = n*d+(n-1)*e+(n**2-1)*x+((n-1)**2-1)*t

    def time_combination(self, v, f, g):
        return f+g-v-self.w*(self.P-self.j*v-self.k*self.w)

    def mat(self, y, U):
        h, j, k, w, Z = self.h, self.j, self.k, self.w, self.Z
        return sp.Matrix([[-(y-Z)*(1+j*w/y), self.P-k*w-j*U/y],
                          [-(y-Z)*k*w/y, y+1-h-j*w-k*U/y]])

    def p(self, y):
        return unit.T+self.w*self.spin/y

    def weights(self):
        JD, JE = (self.D*self.spin)[0], (self.E*self.spin)[0]
        return self.X*JD-(self.d+self.e)*JE, (self.X+self.t)*JD-self.d*JE

    def cleared(self, U):
        """Length-cleared gaps, defined as polynomials even on either collapse."""
        d, e, x, t, X, D, E, Y, Z = (self.d, self.e, self.x, self.t, self.X,
                                       self.D, self.E, self.Y, self.Z)
        inner = self.mat(Y, U)
        outer_col = self.mat(Z, U)[:, 1]
        last = e*(d+e)*unit+t*(d+e)*E+(e*x-X*t)*D
        first = Y*(e*pair(D, inner, D)-d*pair(E, inner, E)+(X+t-e)*pair(D, inner, E))
        second = Z*(((d+e)*E-X*D)*outer_col-last*self.p(Z))[0]
        return first, second

    def entries(self, U):
        """Corner residues, spatial lower gauge of E, and last-endpoint skew entry."""
        d, e, X, D, E, Y, Z, x, t = (self.d, self.e, self.X, self.D, self.E,
                                       self.Y, self.Z, self.x, self.t)
        sigma = unit+t*E/e
        left = E-X*D/d
        inner = self.mat(Y, U)
        penultimate = E-X*D/(d+e)
        last = unit+x*D/(d+e)+t*penultimate/e
        q = self.mat(Z, U)[:, 1]
        return [-pair(D, inner, sigma)/(2*d), pair(left, inner, E)/(2*e),
                -(penultimate*q)[0]/(2*e), (last*self.p(Z))[0]/2,
                pair(left, inner, sigma), (last*q)[0]]


def check_block():
    y, Z, h, j, k, w, v, f, g, P, left_spatial, rt = sp.symbols(
        "y Z h j k w v f g P left_spatial rt")
    h = 1-j*w-k*v
    U = f+g-v-w*(P-j*v-k*w)
    left = sp.Matrix([[-1, 0, v-f-g], [0, -1, left_spatial], [0, 0, y]])
    right = sp.Matrix([[-1, rt, 0], [0, y-Z, 0],
                       [0, left_spatial-(P-j*v-k*w), -1]])
    h_inverse = sp.eye(3)-sp.Matrix([1, -j, -k])*row(1, w, v)/y
    block = (h_inverse*left*sp.diag(-1, 1, -1)*right.T)[1:, 1:]
    desired = sp.Matrix([[-(y-Z)*(1+j*w/y), P-k*w-j*U/y],
                         [-(y-Z)*k*w/y, y+1-h-j*w-k*U/y]])
    assert all(sp.cancel(z) == 0 for z in block-desired)
    assert sp.cancel(desired.det()+(y-Z)*(y**2+(1-h)*y+k*(v-f-g))/y) == 0

    n, d, e, x, t = sp.symbols("n d e x t", nonzero=True)
    D, E = row(n, 1), row(n-1, 1)
    cD, cE = sp.Matrix([-x, d+n*x]), sp.Matrix([-t, e+(n-1)*t])
    sigma = unit+t*E/e
    assert (sigma*cE)[0].expand() == 0
    A = sp.eye(2)-cD*D/(d+e)
    assert all(sp.cancel(z) == 0 for z in sp.eye(2)-cE*E/e-sp.Matrix([1, 1-n])*sigma)
    left = E-(d+x)*D/d
    assert all(sp.cancel(z) == 0 for z in D*(sp.eye(2)-cE*E/e)-sigma)
    assert all(sp.cancel(z) == 0 for z in E*(sp.eye(2)-cD*D/d)-left)
    assert all(sp.cancel(z) == 0 for z in E*A-(E-(d+x)*D/(d+e)))
    assert sp.expand(D.col_join(left).det()) == 1
    assert sp.expand(sigma.col_join(E).det()) == 1
    assert sp.cancel((sigma*A).col_join(E*A).det()-e/(d+e)) == 0


def check_elimination():
    n, d, e, h, j, k, w, x, t, U = sp.symbols("n d e h j k w x t U")
    red = SpatialCorners(n, d, e, h, j, k, w, x, t)
    inner, outer = red.cleared(U)
    a, b = red.weights()
    assert sp.cancel(sp.diff(inner, U)+b) == 0
    assert sp.cancel(sp.diff(outer, U)-a) == 0
    assert sp.diff(inner, U, 2) == 0 and sp.diff(outer, U, 2) == 0

    ep = red.entries(U)
    AY, BY = (red.D*red.p(red.Y))[0], (red.E*red.p(red.Y))[0]
    AZ, BZ = (red.D*red.p(red.Z))[0], (red.E*red.p(red.Z))[0]
    QY, QZ = red.X*AY/d-BY, red.X*AZ/(d+e)-BZ
    assert sp.cancel(ep[4]-2*t*ep[1]+e*QY) == 0
    assert sp.cancel(2*ep[3]-e*AZ/(d+e)-(1-t/e)*QZ) == 0
    assert sp.cancel((QY-QZ).subs(e, 0)) == 0
    rr, ss, Q = sp.symbols("r s Q")
    assert sp.expand(rr**2-4*(rr-Q)*Q-(rr-2*Q)**2) == 0
    assert (1-sp.Rational(1, 4))/(1+sp.Rational(1, 4)) == sp.Rational(3, 5)
    assert (1-sp.Rational(1, 16))/(1+sp.Rational(1, 16)) == sp.Rational(15, 17)

    jj = SpatialCorners(n, d, e, 1-j*w, j, 0, w, x, t)
    ep = jj.entries(U)
    u = d+n*x
    assert sp.cancel(ep[4]-2*t*ep[1]+e*u*(d+1)/(d*jj.Y)) == 0
    assert sp.cancel(2*ep[3]-(d+e+1)*(u+e+(t/e)*((n-1)*e-u))/((d+e)*jj.Z)) == 0
    R, S = sp.symbols("R S", positive=True)
    E = jj.Y+(n-1)*e*R
    quadratic = jj.Y*(u+e-jj.Z/S)+R*u*((n-1)*e-u)
    discriminant = E**2-4*R*jj.Y*(jj.Z/S-e)
    assert sp.expand(discriminant-(E-2*R*u)**2-4*R*quadratic) == 0
    assert sp.expand(discriminant.subs({e: 0, S: R})+3*jj.Y**2) == 0

    red = SpatialCorners(1, d, e, 1-j*w, j, 0, w, x, t)
    inner, outer = red.cleared(0)
    X, h = d+x, 1-j*w
    previous = (X*(X+t)*((d+2*e+1)*t-e*(4*d+2*e+2*h+1))
                + e*X*((d+h)*(3*d+h)+e*(3*d+2*h))
                + t*((d+e)*(d+h)*(d+2*e+h)-e**2))
    assert sp.cancel(X*inner+(X+t)*outer-previous) == 0
    actual = red.entries(U)
    assert sp.cancel(actual[4]-2*t*actual[1]+e*X*(d+1)/(d*red.Y)) == 0
    assert sp.cancel(2*actual[3]-(d+e+1)*(X+e-X*t/e)/((d+e)*red.Z)) == 0


def check_controls():
    R = sp.Rational
    points = [(2, 3, 5, 1, 2, 3, -2, 4, -1, 1, 2),
              (-2, 1, 2, 4, 3, 1, -3, 1, 2, 4, 1),
              (1, 1, 1, 1, 0, "1/4", "-1/4", "-3/4", "1/2", "109/24", "1/4"),
              (2, 1, 1, 0, 0, 0, 0, 0, "-1/2", 0, 0)]
    for values in points:
        n, d, e, j, k, w, v, f, x, g, t = map(R, values)
        model = five(n, d, e, j, k, w, v, f, x, g, t)
        red = SpatialCorners(n, d, e, model.h, j, k, w, x, t)
        U = red.time_combination(v, f, g)
        derived = red.entries(U)
        assert list(model.endpoint_residues()[4:]) == derived[:4]
        assert model.lower_gauges()[5] == derived[4]
        rD, rE, sE, sR, gauge, last_skew = derived
        lhs1, lhs2 = red.cleared(U)
        assert lhs1 == -2*d*e*red.Y*(rD+rE)
        assert lhs2 == -2*e*(d+e)*red.Z*(sE+sR)
        alpha, beta = red.weights()
        inner0, outer0 = red.cleared(0)
        assert alpha*lhs1+beta*lhs2 == alpha*inner0+beta*outer0
        first_defect = -4*rD*rE-pressure(d, red.h, k, v-f-g)
        second_defect = -4*sE*sR-pressure(d+e, red.h, k, v-f-g)
        assert first_defect == pair(red.D, red.mat(red.Y, U), red.E)*gauge/(d*e)
        left = red.E-red.X*red.D/(d+e)
        assert second_defect == (left*red.p(red.Z))[0]*last_skew/e
        if n == 2 and d == e == 1:
            assert not any(model.symmetry()) and not any(model.lower_gauges())
            assert (first_defect, second_defect) == (0, 0)
            assert (alpha, beta) == (0, 0)
            assert (pressure(d, red.h, k, v-f-g), pressure(d+e, red.h, k, v-f-g)) == (2, R(3, 2))
        if n == 1:
            assert max(abs(z) for z in model.symmetry()) > 0
            assert (gauge, last_skew) == (R(-157, 112), R(101, 528))

    # On the exact boundary first cancel the disappearing rod, then use its
    # surviving four-rod diagonal. Evaluating two separate corner residues at
    # a coincident pole would divide by zero.
    y = sp.Symbol("y")
    for m, ell, j, w, flux in [(0, R(9, 7), R(8, 7), R(1, 2), R(0)),
                               (1, R(1), R(0), R(0), R(-1, 3))]:
        zero = R(0)
        h = 1-w*j
        short = RodSystem((m,), (ell,), ((zero, flux),), (j, zero), (w, zero))
        assert not any(short.symmetry()) and not any(short.lower_gauges())
        r, s = short.endpoint_residues()[4:6]
        assert -4*r*s == pressure(ell, h, zero, zero)
        assert (r+s == 0) == (m == 0)
        for dropD in (True, False):
            n = m+int(dropD)
            d, e, x, t = (zero, ell, zero, flux) if dropD else (ell, zero, flux, zero)
            long = five(n, d, e, j, zero, w, zero, zero, x, zero, t)
            red = SpatialCorners(n, d, e, h, j, zero, w, x, t)
            a, b = red.weights()
            inner0, outer0 = red.cleared(0)
            if m == 0:
                assert a*inner0+b*outer0 == 0
            for old, new in [(2, 3 if dropD else 2), (3, 4)]:
                assert sp.cancel(long.adapted(new, y)[2, 2]-short.adapted(old, y)[2, 2]) == 0


def scan(directory):
    for path in sorted(directory.glob("n*.csv")):
        positive = opposite = zero = count = 0
        with path.open(newline="") as stream:
            for row_data in csv.DictReader(stream):
                n, d, e, j, k, x, t = [float(row_data[key]) for key in
                                        ("n", "d", "e", "j1", "j2", "f1D", "f1E")]
                JD, JE = n*j+k, (n-1)*j+k
                prod = ((d+x)*JD-(d+e)*JE)*((d+x+t)*JD-d*JE)
                positive += prod > 0
                opposite += prod < 0
                zero += prod == 0
                count += 1
        print(f"{path.stem}: {count} samples; common orientation {positive}, "
              f"opposite {opposite}, zero {zero}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=Path, help="read the surface CSVs and test weight signs")
    args = parser.parse_args()
    check_block()
    check_elimination()
    check_controls()
    print("Exact spatial block, determinant, general weights, singly spinning specialization,")
    print("corner products and defects, static and off-shell controls, and both ring collapses passed.")
    if args.samples:
        scan(args.samples)
