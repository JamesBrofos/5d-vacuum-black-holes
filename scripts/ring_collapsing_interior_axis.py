"""Two local spatial rows through an isolated ordinary axis, in native coordinates."""
import sympy as sp
import numpy as np
from flint import arb
from general_index_form import mixed
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_one_sided_reconstruction import spatial_jump
from ring_terminal_cross_kernel import certified_returning_controls,seven_controls


def matrix(model, check):
    B,D,E=model.right_axes[-3:]
    sign=1
    for n in (0,-1,1):
        v=(n*D.direction[0]+E.direction[0],n*D.direction[1]+E.direction[1])
        if v==B.direction:
            break
        if v==tuple(-i for i in B.direction):
            sign=-1
            break
    else:
        raise AssertionError("No oriented neighboring frame.")
    j=len(model.z)-4
    X,Y=model.z[-3:-1]
    b=Y-X
    t=-spatial_jump(D)[1]/b
    u1,l1,u2,l2=[sgn*v for sgn,v in zip((-2,2,-2,2),model.endpoint_residues()[-6:-2])]
    Bindex,Eindex=j+1,j+3
    def zero(value):
        if isinstance(value,sp.Rational):
            assert value==0
        else:
            check(value)
    for i,x,f,g in ((j+1,X,-u1,l1*t*t),(j+2,Y,-u2*(n-t)**2,l2)):
        zero(mixed(model,Bindex,Bindex,x,i)-f)
        zero(mixed(model,Eindex,Eindex,x,i)-g)
        zero(mixed(model,Bindex,Eindex,x,i))
    indices=(Bindex,Bindex+1,Eindex)
    signs=(sign,1,1)
    h,Z=model.h,model.z[-1]
    def vec(y):
        return np.array([y-X,b*t-n*(y-X),Y-y],dtype=object)
    def native_residue(i,k,x,node):
        value=mixed(model,i,k,x,node)
        if check is check_arb and isinstance(value,sp.Rational):
            return arb(int(value.p))/int(value.q)
        return value
    earlier=sum(np.array([[sg*sh*native_residue(i,k,x,node) for sh,k in zip(signs,indices)]
            for sg,i in zip(signs,indices)],dtype=object) for node,x in enumerate(model.z[:j+1]))
    e=Z-Y
    z=E.f1/e
    A=b*(1+(D.direction[1]-z)*t)/(b+e)
    q=-2*model.endpoint_residues()[-2]
    first=b*b*((t*D.direction[0]+E.direction[0])**2-(t*D.direction[1]+E.direction[1])**2)
    for i,k in ((h,Y),(0,Y),(0,h),(h,X)):
        expected=(first+(u1-l1*(t-n)**2)*(i-X)*(k-X)
            +(u2*t*t-l2)*(i-Y)*(k-Y)+q*A*A*(i-Z)*(k-Z))
        zero(vec(i)@earlier@vec(k)-expected)
    for y in (model.h/2,model.z[-1]+1,(X+Y)/2):
        a=mixed(model,Bindex,Bindex,y)
        v=sign*mixed(model,Bindex,Eindex,y)
        w=mixed(model,Eindex,Eindex,y)
        det=(n*(y-X)-b*t)/((y-X)*(y-Y))
        zero(a*w-v*v+model.pressure(y,"right")*det*det)


def main():
    n,t=sp.symbols('n t')
    assert sp.expand((1+(t-n)**2)*(1+t*t)-n*n-(1+t*(t-n))**2)==0
    Q=sp.Rational
    for i in [3,5]:
        g=GeneralRodSystem([], [Axis((v%2,1-v%2),(1-v%2,v%2),Q(1,v+3))
            for v in range(i)], (Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(g)
        matrix(g,check_sympy)
    for g in certified_returning_controls():
        matrix(g,check_arb)
    for _,g in seven_controls():
        matrix(g,check_arb)
    print("The physical two-row determinant and both pairs of local residue readings agree")
    print("on rational static diagrams and five interval-certified rotating six- and seven-rod controls.")


if __name__=='__main__':
    main()
