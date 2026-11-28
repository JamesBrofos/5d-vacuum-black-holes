"""Check exterior weighted squares, endpoint budgets and the balanced four-rod collapse."""
from itertools import combinations
from math import prod

import sympy as sp

from general_index_form import mixed, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def native(model, check):
    """Use the raw native amplitudes even on diagrams with nonzero conical gaps."""
    h=model.h
    j1,j2=model.spins
    omega=model.velocities[0]
    w=omega**2
    beta=model.rods[0].upper[0]
    gamma=j2*beta
    alpha=-model.rods[-1].lower[0]
    U=h+gamma
    Z=model.z[-1]
    end=len(model.rods)-1
    right=(end,model.rods[end].inverse[2])
    shift=(end,right[1]+omega*model.rods[end].inverse[0])
    ids=model.axis_corners()
    X=[model.z[i] for i in ids]
    s=[v-h for v in X]
    P=[model.corner_product(i) for i in ids]
    squares=[-mixed(model,0,0,v,i) for v,i in zip(X,ids)]
    upper=[mixed_rows(model,right,right,v,i) for v,i in zip(X,ids)]
    u=[mixed_rows(model,shift,shift,v,i) for v,i in zip(X,ids)]
    m=[mixed_rows(model,right,shift,v,i) for v,i in zip(X,ids)]
    residues=model.endpoint_residues()
    ell,Hm,Hp= [r*sgn for r,sgn in zip(residues[:3],(-2,-2,2))]
    T,k=ell*Hp,Hm/Hp
    ratio=prod(-residues[2*i]/residues[2*i+1] for i in ids)
    A=sum(v/y for v,y in zip(u,X))
    B=sum(v/y for v,y in zip(u,s))
    C=sum(v/y for v,y in zip(squares,s))
    CX=sum(y*v for y,v in zip(X,squares))
    G=sum(v/y-2*n+y*r for y,v,n,r in zip(X,u,m,upper))
    Q=sum(v*y for y,v in zip(X,upper))
    check(sum(m)-1)
    check(A-w-T*k)
    check(B-w-T*ratio/k)
    check(U*C-T*(1-gamma)+w*gamma*k/ratio)
    check(Q-(1-gamma*(T+w*k/ratio)+CX))
    check(G-(T*k-(1-w)-gamma*(T+w*k/ratio)+CX))
    # Each summand is the square of a two-by-two minor, independent of column signs.
    minors=[u[i]*X[j]*upper[j]/X[i]+u[j]*X[i]*upper[i]/X[j]-2*m[i]*m[j]
            for i,j in combinations(range(len(ids)),2)]
    for p,r,c in zip(P,upper,squares):
        check(r-p*c)
    check(A*Q-1-sum(minors))
    for i,v in enumerate(X):
        check((u[i]/v+v*upper[i])**2-4*m[i]**2-(u[i]/v-v*upper[i])**2)
    last=2*residues[-1]
    tau=u[-1]/Z
    delta=1-alpha*omega
    check(u[-1]-last*delta**2)
    check((u[-1]/Z-2*m[-1]+Z*upper[-1])-last*(delta-Z)**2/Z)
    if len(ids)>1:
        l2=2*residues[2*ids[0]+1]
        check(u[0]*l2-1)
        # Product of the two sums after deleting the tail still pays both first weights.
        reducedA=sum(v/y for v,y in zip(u[:-1],X[:-1]))
        reducedB=sum(v/y for v,y in zip(u[:-1],s[:-1]))
        check(A-tau-reducedA)
        check(B-tau-reducedB-u[-1]*(1/s[-1]-1/Z))
        if model.right_axes[-1].direction==(0,1) and model.right_axes[-1].complement==(1,0):
            E=model.right_axes[-1]
            z=E.f1/E.length
            lower_E=2*residues[2*ids[-2]+1]
            Y=X[-2]
            check(u[-2]/Y-2*m[-2]+Y*upper[-2]
                  -lower_E*(omega*E.f0+(delta-Y)*z)**2/Y)
        if len(ids)==3 and model.right_axes[1].direction==(1,1):
            D,E=model.right_axes[1:]
            d,b,e=model.lengths[1:]
            t,z=D.f1/b,E.f1/e
            check(last*delta-(e-b*(1-z)*t)/(b+e))
            lower_E=2*residues[2*ids[-2]+1]
            check(u[-2]-t*t/lower_E)
            check(t+lower_E*(omega*E.f0+delta*z))
    else:
        check(A*B-u[0]**2/(X[0]*s[0]))
        check(A-tau)


def algebra():
    h,S,Z,g=sp.symbols('h S Z g',positive=True)
    D=Z*(1+S)+g
    check_sympy((S*(1+Z)**2-Z*D).subs(Z,h+S)-(S+S*S-h*(h+g)-S*g))
    Q=sp.Rational
    assert Q(63,64)**2*Q(32,33)**2*(2/(1+Q(1,8192))-Q(1,32))>Q(25,16)
    assert Q(12*33,32**3)<Q(1,64)
    y=sp.symbols("y",positive=True)
    check_sympy((1-y*y)*y*y/(1/y-1)-y**4-y**3)
    X,d,h,g=sp.symbols('X d h gamma',positive=True)
    P=1+1/d+g/(d*X)
    check_sympy((X*(1+d)+g)-X*d*P)
    check_sympy((d+h)*P.subs(X,d+h)-(1+d+h+(h+g)/d))
    m,T,w,k,C=sp.symbols("m T w k C",positive=True)
    check_sympy((1/y-1)*(y*m)**2-(1-y*m*m-(1-y*m)**2)-2*y*m*(m-1))
    product=(T*k+C)*(T/k+C)
    check_sympy(C*T*(w*(k+1/k)+w*C/T)-w*(product-T**2))
    check_sympy(w*(1/g-T**2)-w*T**2*(1/g-1)-w*(1-T**2)/g)
    v=sp.symbols('v',positive=True)
    S=(1-v)/(v*(2+v))
    w2=sp.sqrt(2/(1+v))
    j2=w2*v*(1+v)/(2+v)**2
    f0=w2*(1-v)/2
    gamma=j2*(w2-f0)
    check_sympy(gamma-v*(1+v)/(2+v)**2)
    check_sympy(sp.limit(gamma,v,1)-sp.Rational(2,9))
    check_sympy(sp.limit(j2,v,1)-sp.Rational(2,9))
    check_sympy(sp.limit(S*(1+v),v,1))


def main():
    algebra()
    Q=sp.Rational
    balanced=[balanced_ring(Q(1,2),Q(3,4)+Q(4,3)),balanced_ring(Q(3,4),2),
              *(two_spin_control(i,j) for i in (-1,1) for j in (-1,1))]
    for model in balanced:
        verify_signed(model)
        native(model,check_sympy)
    for lengths in (('1/2','1/3','1/5'),('1/2','1/3','1/5','1/7','1/8')):
        axes=[Axis(((0,1),(1,0))[i%2],((1,0),(0,1))[i%2],Q(d)) for i,d in enumerate(lengths)]
        model=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(model)
        native(model,check_sympy)
    for model in certified_returning_controls():
        native(model,check_arb)
    print("Weighted exterior squares and native first and last masses passed on six balanced")
    print("four-rod controls, signed six- and eight-rod static data, and three certified rotating six-rod cubes.")
    print("The collapsing t=2 Pomeransky–Sen'kov family has exact limiting gamma=2/9.")


if __name__=='__main__':
    main()
