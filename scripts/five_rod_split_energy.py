"""Time moments and sufficient obstructions for two-spin opposite-side five-rod data."""

import csv
from pathlib import Path

import numpy as np
import sympy as sp

from five_rod_split import SplitSystem
from five_rod_split_one_spin import A, B, J, Y, Z, beta, d, e, f, g, h, j, k, t, v, w, x, y
from five_rod_system import product


def pole_columns():
    model = SplitSystem(A, B, d, e, j, k, w, v, f, x, g, t)
    model.lengths = (d,h,e)
    model.z = [sp.S.Zero,d,Y,Z]
    D,H,E = model.rods[1:-1]
    e0 = sp.Matrix([1,0,0])
    left = sp.Matrix(model.rods[0].x(model.rods[0].upper,d,inverse=True))
    vD = sp.Matrix(model.transition(0,d)) * sp.Matrix(D.basis) * sp.Matrix([f,x,1])
    colD = left * sp.Matrix([-f,d+A*x,-x])
    assert (vD-colD).applyfunc(sp.cancel)==sp.zeros(3,1)
    hor = sp.eye(3)+sp.Matrix([1,-j,-k])*sp.Matrix([[1,w,v]])/(d-Y)
    assert sp.cancel((sp.Matrix([[0,1,A]])*hor*e0)[0]-J/h)==0
    assert sp.cancel(vD[0]-f+beta*x/d)==0
    # At the far end the last factor fixes a spatial row even off shell.
    cR = model.rods[-1].lower[1]
    XR = sp.Matrix(model.rods[-1].x(model.rods[-1].lower,sp.S.Zero))
    C = sp.diag(-1,1,-1)
    assert (-C*XR.T*sp.Matrix([0,B,1])-sp.Matrix([0,-cR,-1])).applyfunc(sp.expand)==sp.zeros(3,1)
    factor = sp.Matrix([0,-1/Z,A+model.rods[0].upper[1]/Z]).dot(sp.Matrix([0,cR,1]))
    assert sp.cancel(factor-A-(model.rods[0].upper[1]-cR)/Z)==0

    ell,Dp,Hp,b0 = sp.symbols("ell Dp Hp b0",nonzero=True)
    time = 1+(1+beta*k/y)/(y-Y)+J*(f-beta*x/y)/((y-d)*(y-Y))
    z = sp.symbols("z")
    assert sp.cancel(sp.series(time.subs(y,1/z),z,0,3).removeO().coeff(z,2)-Y-J*f-beta*k)==0
    q0 = 1-ell*b0**2/y-J**2/(h**2*Dp*(y-d))+(1+ell*b0**2+J**2/(h*h*Dp))/(y-Y)
    assert sp.cancel(q0.subs(y,Z)-1-(1+Y*ell*b0**2/Z+J**2/(h*Dp*(h+e)))/e)==0


def moment_test(row):
    a,b,d0,e1,j1,j2,w1,w2,f0,x0,g0,t0,rl,sd,rd,hm,hp,re,qe,u = row
    h0 = 1-j1*w1-j2*w2
    Y0,W,Z0=h0+d0,h0+e1,h0+d0+e1
    beta0,alpha=w2-a*f0-g0,w1-f0-b*g0
    J0,K=j1+a*j2,b*j1+j2
    cL,cR=-w2*j1+a*(d0+a*x0)-t0,w1*j2+x0-b*(e1+b*t0)
    shift=(cL-cR)/Z0
    return [
        1-h0-Y0*rl*beta0**2-W*u*alpha**2-J0**2/(h0*rd)-K**2/(h0*re),
        1/hp-1-rl*beta0**2-J0**2/(h0**2*rd),
        1/hm-1-u*alpha**2-K**2/(h0**2*re),
        rd*(f0-beta0*x0/d0)-J0/h0, re*(g0-alpha*t0/e1)-K/h0,
        qe*u-1-(1+Y0*rl*beta0**2/Z0+J0**2/(h0*rd*W))/e1,
        sd*rl-1-(1+W*u*alpha**2/Z0+K**2/(h0*re*Y0))/d0,
        1-rl-1/qe-rd*x0**2/d0**2+hp*((d0*rl*beta0-j2)/h0)**2,
        1-u-1/sd-re*t0**2/e1**2+hm*((e1*u*alpha-j1)/h0)**2,
        (a-(a+shift)/qe)**2-(sd+a*a-1-(a+shift)**2/qe)*(1-rl/(1+rl*beta0**2)-1/qe),
        (b-(b+shift)/sd)**2-(qe+b*b-1-(b+shift)**2/sd)*(1-u/(1+u*alpha**2)-1/sd),
    ]


def verify():
    rat=sp.Rational
    zero=sp.S.Zero
    points=[(1,-1,rat(5,7),rat(5,7),zero,zero,zero,zero,zero,-rat(1,7),zero,rat(1,7)),
            (0,0,rat(9,25),rat(1),rat(1),zero,rat(4,5),zero,rat(1,5),zero,zero,zero),
            (1,-1,rat(1),rat(5,4),zero,zero,zero,zero,zero,-rat(5,24),zero,rat(17,56))]
    signs=(-2,2,-2,-2,2,2,-2,2)
    for p in points:
        model=SplitSystem(*p)
        assert all(z==0 for z in (*model.lower_gauges(),*model.symmetry()))
        weighted=[s*v for s,v in zip(signs,model.endpoint_residues())]
        assert all(v>0 for v in weighted)
        assert all(sp.cancel(z)==0 for z in moment_test((*p,*weighted)))
    path=Path(__file__).resolve().parents[1]/"data/five-rod-split.csv"
    with path.open() as stream:
        count=0
        for row in csv.DictReader(stream):
            primary=[float(row[name]) for name in 'a b d e j1 j2 w1 w2 f0D f1D f0E f1E'.split()]
            residues=[s*float(row[name]) for s,name in zip(signs,'rLp rDm rDp rHm rHp rEm rEp rRm'.split())]
            deviations=moment_test((*primary,*residues))
            assert all(np.isfinite(z) and abs(z)<1e-5 for z in deviations), (count,deviations)
            count+=1
    print(f"Exact transfer columns, energy and corner controls passed; {count} data rows checked.")


if __name__=="__main__":
    pole_columns()
    verify()
