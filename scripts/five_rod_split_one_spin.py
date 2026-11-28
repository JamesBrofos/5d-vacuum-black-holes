"""Verify the opposite-side single-spin projection identities and signed controls."""

import csv
from pathlib import Path

import numpy as np
import sympy as sp

from five_rod_split import SplitSystem
from five_rod_system import product

A, B, d, e, h, j, k, w, v, f, x, g, t, y = sp.symbols("a b d e h j k w v f x g t y")
Y, Z = d+h, d+h+e
beta = v-A*f-g
J = j+A*k


def equal(first, second):
    # Eliminate h by polynomial division by the mass convention, which is monic in h.
    numerator = sp.together(first-second).as_numer_denom()[0].expand()
    assert sp.rem(numerator, h+w*j+v*k-1, h).expand() == 0


def original_columns():
    model = SplitSystem(A, B, d, e, j, k, w, v, f, x, g, t)
    model.lengths = (d, h, e)
    model.z = [sp.S.Zero, d, Y, Z]
    for pole in (1, 2, 3):
        rod = model.rods[pole]
        transfers = product([model.transition(i, model.z[pole]) for i in range(pole)])
        vector = transfers @ rod.basis @ np.array([*rod.upper, 1])
        if pole == 1:
            equal(vector[2], -x/d)
        elif pole == 2:
            V = (J*x-h*k)/(h*Y)
            equal(vector[2], V)
            equal(vector[0]-beta*vector[2], -1-f*J/h)
        else:
            equal(vector[2].subs({k:0,x:0}), (e+B*t)/Z)

    # First-pole skew: remove the left residue multiple before expansion.
    left2 = 2*model.endpoint_residues()[0]
    equal(model.symmetry()[1] + beta*left2, -(d*k+J*x)/(d*Y))
    # The compressed finite products give the time column of Q exactly.
    e0 = sp.Matrix([1,0,0])
    D = sp.eye(3)+sp.Matrix([-f,d+A*x,-x])*sp.Matrix([[0,1,A]])/(y-d)
    H = sp.eye(3)+sp.Matrix([1,-j,-k])*sp.Matrix([[1,w,v]])/(y-Y)
    E = sp.eye(3)+sp.Matrix([-g,-t,e+B*t])*sp.Matrix([[0,B,1]])/(y-Z)
    time = (sp.Matrix([[-1,0,beta/y]])*D*H*E*(-e0))[0]
    equal(time, 1+(1+beta*k/y)/(y-Y)+J*(f-beta*x/y)/((y-d)*(y-Y)))
    equal(sp.cancel((y-Y)*time).subs(y,Y), 1+f*J/h-beta*(J*x-h*k)/(h*Y))
    # When the equality case eliminates the left axial projections, the right
    # lower axial residue vanishes. The identity is undivided in both spins.
    model0 = SplitSystem(A, B, d, -B*t, j, sp.S.Zero, w, v, f, sp.S.Zero, g, t)
    equal(model0.endpoint_residues()[-1], 0)


def controls():
    Q, zero = sp.Rational, sp.S.Zero
    model = SplitSystem(1,-1,Q(5,7),Q(5,7),zero,zero,zero,zero,zero,-Q(1,7),zero,Q(1,7))
    rr = list(model.endpoint_residues())
    assert rr == [-Q(3,10),Q(2),-Q(15,8),-Q(1,2),Q(1,2),Q(15,8),-Q(2),Q(3,10)]
    assert all(z == 0 for z in (*model.lower_gauges(),*model.symmetry()))
    K = sp.Matrix(model.adapted(0,y))
    c = model.rods[0].upper[1]
    W = sp.Matrix([[1,0,0],[0,0,1],[0,-1/y,1+c/y]])
    M = (W*K*W.T).applyfunc(sp.cancel)
    poles = [-M.applyfunc(lambda z: sp.cancel((y-p)*z).subs(y,p)) for p in model.z]
    assert poles[0] == sp.diag(0,-2*rr[0],-2*rr[1])
    assert all(U.rank()==1 and (sgn*U).is_positive_semidefinite for sgn,U in zip((1,-1,1),poles[1:]))
    H = sum(poles[1:],sp.zeros(3))
    assert H == sp.Matrix([0,1,1])*sp.Matrix([[0,1,1]])+sp.diag(-1,2*rr[0],2*rr[1]-1)
    path = Path(__file__).resolve().parents[1] / "data" / "five-rod-split.csv"
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    single = [r for r in rows if float(r["j2"])==0]
    assert all(-2*float(r["rLp"]) < 1 <= 2*float(r["rDm"])+1e-9 and float(r["b_LD"])<0
               for r in single)
    print(f"Original split columns and rational control passed; {len(single)} printed j2=0 rows agree.")


if __name__ == "__main__":
    original_columns()
    controls()
