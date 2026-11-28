"""Exact affine contraction on the first three finite rods of a one-sided ring."""
import numpy as np
import sympy as sp
from flint import arb
from general_index_form import mixed
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb, check_sympy
from ring_one_sided_reconstruction import spatial_jump
from ring_seven_prefix_exclusion import canonical
from ring_terminal_cross_kernel import certified_returning_controls,seven_controls


def verify(model, check):
    axes=model.right_axes
    L,C,U=axes[:3]
    assert L.direction==(0,1) and abs(C.direction[0])==1
    sign=1
    for n in range(-3,4):
        direction=(n*C.direction[0],1+n*C.direction[1])
        if direction==U.direction:
            break
        if direction==tuple(-v for v in U.direction):
            sign=-1
            break
    else:
        raise AssertionError("This control needs a larger winding test range.")
    d,a=L.length,C.length
    h=model.h
    X1,X=model.z[2:4]
    u=-spatial_jump(C)[1]/a
    v0=np.array([1,n,-1],dtype=object)
    def vec(y):
        return np.array([y-X1,a*(u-n)+n*(y-X1),X-y],dtype=object)
    def entry(i,k,x,node):
        value=mixed(model,i,k,x,node)
        if check is check_arb and isinstance(value,sp.Rational):
            return arb(int(value.p))/int(value.q)
        return value
    signs=(1,1,sign)
    rows=(2,3,4)
    Grams=[np.array([[sg*sh*entry(i,k,x,node) for sh,k in zip(signs,rows)]
              for sg,i in zip(signs,rows)],dtype=object) for node,x in enumerate(model.z)]
    for node,g in enumerate(Grams):
        for v in g@vec(model.z[node]):
            check(v)
    p1,l1,p,l=[s*v for s,v in zip((-2,2,-2,2),model.endpoint_residues()[4:8])]
    future=sum(x*(x-h)*(-(v0@g@v0)) for x,g in zip(model.z[4:],Grams[4:]))
    native=vec(0)@(Grams[0]+Grams[1])@vec(h)
    expansion=(a*a*(u*u-(1+C.direction[1]*u)**2)+d*X1*(p1-l1*u*u)
           +(X-h)*X*(p*(u-n)**2-l)+future)
    check(native)
    check(expansion-native)
    if len(axes)==4:
        c=C.direction[0]
        _,_,D,E=axes
        b,e=D.length,E.length
        t,z=-spatial_jump(D)[1]/b,E.f1/e
        te=(b*t+a*u*(c-t))/(a+b)
        a0=(e-b*(1-z)*t)/(b+e)
        m=((b+e-a*u)*a0-c*a*u*(1-z))/(a+b+e)
        Y,Z=model.z[-2:]
        r,q=[-2*model.endpoint_residues()[i] for i in (-4,-2)]
        check(future-(Y-h)*Y*r*(t-te)**2-(Z-h)*Z*q*(m-a0)**2)


def main():
    Q=sp.Rational
    for k in (3,5,7):
        axes=[Axis((i%2,1-i%2),(1-i%2,i%2),Q(i+1,3*i+5)) for i in range(k)]
        m=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(m)
        verify(m,check_sympy)
    for m in certified_returning_controls():
        verify(m,check_arb)
    for label,m in seven_controls():
        _,m=canonical(m)
        verify(m,check_arb)
        print(label, "both downstream squares matched the native pivots.")
    print("The first finite affine kernel and its 0,h contraction hold at every checked rod count.")


if __name__=='__main__':
    main()
