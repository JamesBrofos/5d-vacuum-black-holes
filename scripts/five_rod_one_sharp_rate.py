"""Compactified winding-one equations and sharp relative-gap coefficients."""

import sympy as sp

from five_rod_extremal_surfaces import (
    C, F, G, U, V, b, c, changes, ctx, d, determinant_bernstein, e, f, five,
    g, h, implicit_jets, j, leading, make_fraction, normalized, physical_jets,
    s, t, unknown, v, w, x,
)


def reduced_rate():
    delta, ell, H, B, F0, G0, K, R, U0, L, I, V0 = sp.symbols("delta ell H B F G K R U L I V")
    variables = (F0, G0, B, K, R, U0)
    length = ell*delta**2
    horizon = H*length
    outer = B*length*delta
    X, jump, xi = (entry*length*delta for entry in (F0, G0, K))
    S, Y = length+outer, horizon+length
    Z = horizon+S
    tau, beta = L*delta**2, I*delta**2
    W = 1-horizon-beta
    alpha = tau*W
    shift = length-jump
    gamma = -tau*xi-alpha*shift+W*beta+alpha**2

    def pressure(l):
        return 1+(1+gamma/(horizon+l))/l

    def matrix(y):
        return sp.Matrix([[(Z-y)*(1+W/y),shift-alpha-xi/y],
                          [(Z-y)*alpha/y,y+beta-tau*xi/y]])

    D, E, right = (sp.Matrix([row]) for row in ((1,1),(0,1),(1,0)))
    lower = E-(X/length)*D
    nu = right+(G0/B)*E-(length-(1-G0/B)*X)/S*D
    col = lambda y: sp.Matrix([1+W/y, alpha/y])
    lower_d = (right+(X/length-1)*D)*(sp.eye(2)-sp.Matrix([-jump,outer])*E/S)
    r, u = R/(ell*delta), U0/(ell*delta)
    equations = [
        jump*r-outer*((X/length*D-E)*col(Y))[0],
        u-(nu*col(Z))[0],
        outer*r-(lower*matrix(Y)*E.T)[0],
        (D*matrix(horizon)*lower_d.T)[0],
        (nu*matrix(Z)*E.T)[0],
        (1+delta*V0)*R**2-(1-delta*V0)*pressure(length)*(ell*delta)**2,
    ]
    regular = []
    for equation in equations:
        numerator = sp.fraction(sp.factor(equation))[0]
        power = sp.Poly(numerator,delta).terms()[-1][0][0]
        regular.append(sp.cancel(numerator/delta**power))
    k = sp.symbols("k",positive=True)
    T = (1+H)*k
    point = {delta:0,B:3*T/4,F0:T/2,G0:3*T/8,K:-T/2,
             R:k,U0:k,I:(1+H)*(k*k-ell)}
    at = lambda expression: sp.factor(expression.subs(point))
    system = sp.Matrix(regular)
    assert system.applyfunc(at) == sp.zeros(6,1)
    jac = system.jacobian(variables).applyfunc(at)
    assert sp.factor(jac.det()+27*k**6*(1+H)**7/16) == 0
    derivative = list(sp.linsolve((jac,-system.diff(delta).applyfunc(at)),variables))[0]
    normalized_pressure = sp.cancel(pressure(S)*(ell*delta)**2)
    rel = sp.cancel((normalized_pressure-U0**2)/(normalized_pressure+U0**2))
    assert at(rel)==0
    total = V0+at(rel.diff(delta))+sum(at(rel.diff(var))*dv for var,dv in zip(variables,derivative))
    assert sp.factor(total-5*((2+H)*k*k+ell)/(8*k))==0
    print("Compactified six-equation Jacobian and relative-sum derivative passed.", flush=True)


def attaining_branches():
    ctx.cap=72
    chart={**changes,h:3*s**2}
    Q=sp.Rational
    center=(1,Q(3,2),-Q(5,2),0,2,Q(3,2),3)
    model=five(1,d,e,j,sp.S.Zero,(1-h)/j,w,f,x,g,t)
    skew=model.symmetry()
    gaps=list(model.balance())
    rows=[skew[1],skew[3],skew[4],skew[7],skew[1]-skew[2],skew[7]-skew[8]]
    fractions=[normalized(entry,chart) for entry in rows+gaps+[gaps[0]-gaps[1]]]
    pivot=[]
    for idx,k in enumerate((2,0,2,2)):
        mat=-C@model.adapted(0,model.z[idx],idx).T@C
        pivot.append(make_fraction(mat[k,k]))
    residues=[make_fraction(z) for z in model.endpoint_residues()]
    gap=[make_fraction(z) for z in gaps]
    spectral=[[make_fraction(z) for z in row] for row in model.diagonal_spectral_residues()]
    for index,label in enumerate(("DE","ER","equal raw gaps"),6):
        seven=fractions[:6]+[fractions[index]]
        numerators=sp.Matrix([row[1] for row in seven])
        base={s:0,**dict(zip(unknown,center))}
        assert numerators.subs(base)==sp.zeros(7,1) and all(row[2].subs(base)!=0 for row in seven)
        jac=numerators.subs(s,0).jacobian(unknown).subs(base)
        assert jac.det()!=0
        jets=implicit_jets(list(numerators),jac,25,center)
        p=physical_jets(jets)
        p=(3*p[0],*p[1:])
        piv=[leading(q(p)) for q in pivot]
        signs=[leading(q(p)) for q in residues]
        bernstein=determinant_bernstein(spectral,p)
        assert all(q[1]!=0 for q in piv)
        assert all(sign*q[1]>0 for sign,q in zip((-1,-1,1,1,-1,1,-1,1),signs))
        assert all(q[1]>0 for q in bernstein)
        claimed=Q(15,8) if index==8 else Q(15,4)
        for i in (0,1):
            if i+6!=index:
                assert leading(gap[i](p))==(0,claimed)
        print(label, "Jacobian",jac.det(),"raw limit",claimed,
              "pivots, eight endpoints and all five rods passed.",flush=True)


if __name__ == "__main__":
    reduced_rate()
    attaining_branches()
