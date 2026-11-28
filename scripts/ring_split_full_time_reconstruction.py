"""Complete the time cofactor system and strip the rod lines from the reconstructed transfer."""
from math import gcd,prod
import numpy as np
import sympy as sp
from flint import arb,arb_mat

from general_balanced_corner_controls import alternating
from ring_family import balanced_ring, two_spin_control
from ring_split_horizon_time_projection import control


def exact_complete(model,y):
    H=model.horizon
    F=sp.Matrix(model.adapted(0,y)).applyfunc(sp.cancel)
    Q=F*sp.diag(1,-1,1)
    inv=Q.adjugate().applyfunc(sp.cancel)
    P,S,u,r=F[0,0],inv[0,0],F[0,2],inv[1,0]
    dl=prod(y-x for x in model.z[:H+1])
    dr=prod(y-x for x in model.z[H-1:])
    U,V,M=[sp.Poly(sp.cancel(x),y) for x in (dl*u,dr*r,dl*dr*(P*S-1))]
    assert U.gcd(V).degree()==0
    A=sp.cancel((S*u*u-r*r)/(P*S-1))
    aa=sp.Poly(0,y) if U.degree()==0 else (V.invert(U)*M).rem(U)
    a0=aa.as_expr()/dl
    shift=sp.cancel((r+A*a0)/(A*u))
    polynomial=sp.div(*sp.fraction(shift),y)[0]
    a=sp.cancel(a0-u*polynomial)
    c=sp.cancel((r+A*a)/u)
    B=sp.cancel((c*c-S)/A)
    recovered=sp.Matrix([[P,a,u],[a,B,c],[u,c,A]])
    assert (recovered-F).applyfunc(sp.cancel)==sp.zeros(3)
    return recovered


def exact_strip(model,F,y):
    C=sp.diag(-1,1,-1)
    nodes=model.z
    x0=nodes[0]
    residue=((y-x0)*F).applyfunc(lambda e:sp.cancel(e).subs(y,x0))
    col=residue[:,2]/residue[2,2]
    start=-sp.eye(3)+sp.Matrix([col[0],col[1],1+y-x0])*sp.Matrix([[0,0,1]])
    current=(-start*F*C).applyfunc(sp.cancel)
    for i,(x,z) in enumerate(zip(nodes,nodes[1:]),1):
        kernel=current.subs(y,x).T.nullspace()
        assert len(kernel)==1
        w=kernel[0].T
        if i==model.horizon:
            w=w/w[0]
        else:
            w=w*sp.ilcm(*[a.q for a in w])
            w=w/gcd(*map(int,w))
            if next(a for a in w if a)!=next(a for a in model.rods[i].inverse[2] if a):
                w=-w
        assert list(w)==list(model.rods[i].inverse[2])
        R=((y-z)*current).applyfunc(lambda f:sp.cancel(f).subs(y,z))
        cols=R.columnspace()
        assert len(cols)==1
        jump=cols[0]*(z-x)/(w*cols[0])[0]
        assert jump*w==sp.Matrix(model.transfers[i-1])
        current=((sp.eye(3)-jump*w/(y-x))*current).applyfunc(sp.cancel)
    terminal=sp.Matrix(model.rods[-1].x(model.rods[-1].lower,y-nodes[-1]))
    assert (current-terminal).applyfunc(sp.cancel)==sp.zeros(3)


def complete_arb(model):
    H=model.horizon
    kL,kR=len(model.left_axes),len(model.right_axes)
    dl=lambda y:prod(y-x for x in model.z[:H+1])
    dr=lambda y:prod(y-x for x in model.z[H-1:])
    both=lambda y:prod(y-x for x in model.z)
    def readings(y):
        f=model.adapted(0,y);R=model.adapted(len(model.rods)-1,y)
        # The right native axis is slot 2 of its adapted frame.
        return f[0,0],R[0,0],f[0,2],R[0,2]
    n=len(model.z)
    samples=[-arb(i+1)/7 for i in range(n)]
    def fit(values,deg):
        V=arb_mat([[x**i for i in range(deg+1)] for x in samples[:deg+1]])
        return V.solve(arb_mat([[a] for a in values[:deg+1]]))
    # Read the first two asymptotic coefficients of a directly from A and r.
    aa=[];rr=[];equations=[];rhs=[]
    for y in samples:
        P,S,u,r=readings(y)
        A=(S*u*u-r*r)/(P*S-1)
        aa.append(A*both(y));rr.append(r*dr(y))
        equations.append([r*dr(y)*y**i for i in range(kL+2)]
                         +[-u*dl(y)*y**i for i in range(kR+2)])
        rhs.append((P*S-1)*dl(y)*dr(y))
    a_poly=fit(aa,n-1);r_poly=fit(rr,kR)
    A2=a_poly[n-2,0]-sum(model.z)
    r2=r_poly[kR,0];r3=r_poly[kR-1,0]+r2*sum(model.z[H-1:])
    a2=r3+A2*r2
    for index,val in ((kL+1,r2),(kL,a2-r2*sum(model.z[:H+1]))):
        row=[arb(0)]*(kL+kR+4);row[index]=1
        equations.append(row);rhs.append(val)
    mat=arb_mat(equations)
    assert not mat.det().contains(0)
    coeff=mat.solve(arb_mat([[value] for value in rhs]))
    for y in [arb(-2)/9,(model.z[H-1]+model.z[H])/2,model.z[-1]+arb(1)/3]:
        P,S,u,r=readings(y)
        A=(S*u*u-r*r)/(P*S-1)
        a=sum(coeff[i,0]*y**i for i in range(kL+2))/dl(y)
        c=(r+A*a)/u;B=(c*c-S)/A
        inferred=np.array([[P,a,u],[a,B,c],[u,c,A]],dtype=object)
        original=model.adapted(0,y)
        for err in (inferred-original).flat:
            assert err.contains(0) and abs(err)<arb('1e-27'),err


if __name__=='__main__':
    y=sp.Symbol('y')
    for a,b in ((1,1),(1,-1),(-1,1),(-1,-1)):
        m=two_spin_control(a,b)
        exact_strip(m,exact_complete(m,y),y)
    Q=sp.Rational
    for m in (balanced_ring(Q(1,2),Q(25,12)),alternating([Q(2,7),Q(4,3)],[Q(5,8)])):
        exact_strip(m,sp.Matrix(m.adapted(0,y)).applyfunc(sp.cancel),y)
    complete_arb(control('two','1,-1,1'))
    print('Four exact whole-transfer completions, six exact rod recoveries, and rotating seven-rod matrix completion passed.')
