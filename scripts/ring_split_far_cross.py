"""Distant ordinary mixed residues, signed six-rod readings and diagonal sector bounds."""
from decimal import Decimal
import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_index_form import mixed
from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import balanced_ring,two_spin_control
from ring_gauge_interval import certify
from ring_native_reversal import reverse


def check_model(model, check):
    if not model.left_axes or not model.right_axes:
        assert not any(model.balance())
        return
    n=len(model.z)-1
    A,E=1,n
    a,b=model.left_axes[0].direction[1],model.right_axes[-1].direction[0]
    assert model.left_axes[0].direction[0]==model.right_axes[-1].direction[1]==1
    Z=model.z[-1]
    c=(model.rods[0].upper[1]-model.rods[-1].lower[1])/Z
    check(-mixed(model,A,E,Z,n)-a-c)
    check(mixed(model,A,E,model.z[0],0)-b-c)
    if (len(model.left_axes),len(model.right_axes),a)!=(2,1,0):
        return
    s,l,h,e=model.lengths
    d,Y=model.z[2:4]
    j,k=model.spins;J=b*j+k
    _,D=model.left_axes
    E=model.right_axes[0]
    if D.direction!=E.direction:
        return
    # Read canonical (spatial R component) jumps, also when the input complement differs.
    import numpy as np
    def jump(i,axis):
        return model.rods[i].basis@np.array([-axis.f0,-axis.f1,axis.length],dtype=object)
    z=-jump(1,model.left_axes[0])[2]/s
    fD,fE=-jump(2,D)[1],-jump(4,E)[1]
    ms,mZ=j+fD*J/l,j+fE*J/e
    alpha,beta=-model.rods[-1].lower[0],model.rods[0].upper[0]
    fA=model.left_axes[0].f0
    w1,w2=model.velocities
    check(Z*c+s*z-b*(l+e)-(b*b-1)*(fD+fE)+j*w2+k*w1)
    check(J*(Z*c+s*z)-(j+b*k)*(l+e+h-1)-(b*b-1)*(l*ms+e*mZ)
          -(j*j-k*k)*(alpha+fA-b*beta))
    if b*b==1:
        check(Z*c+s*z-b*(l+e+h-1+(j-b*k)*(alpha+fA-b*beta)))
    P=-model.adapted(0,model.z[0],0)[2,2]
    check((b-z)*(s*j+l*ms)-s*J+d*Y*P*beta)


def control(b,ratio,target,seed):
    diagram=Diagram('signed angular cross',((1,0),(b,1)),((b,1),))
    row=dict(h=target,parameters=[1,1,1,'0.01',str(Decimal(ratio)/100),*seed])
    data,box=certify(diagram,row)
    j1,w2=box[:2];j2=j1*arb(ratio)
    w1=(1-arb(target)-w2*j2)/j1
    axes=[Axis(v,complement(v),arb(1),box[2+2*i],box[3+2*i])
          for i,v in enumerate((*diagram.left,*diagram.right))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    check_model(model,check_arb)
    check_model(reverse(model),check_arb)


def algebra():
    h,e=sp.symbols('h e',positive=True)
    check_sympy(((1-h)/(2+e)+h+e-sp.Rational(1,2))*(2+e)
                -(h+sp.Rational(3,2)*e+e*h+e*e))
    a=sp.Symbol('a')
    check_sympy(1-(a*a+(1-a))-a*(1-a))
    u,v,x,y=sp.symbols('u v x y')
    check_sympy((u*u+v*v)*(x*x+y*y)-(u*x+v*y)**2-(u*y-v*x)**2)


if __name__=='__main__':
    algebra()
    q=sp.Rational
    for model in (balanced_ring(q(1,2),q(25,12)),two_spin_control(),
                  alternating((q(2,5),q(5,7)),(q(1,8),)),
                  alternating((q(2,5),q(5,7),q(9,13)),(q(1,8),q(1,7)))):
        verify_signed(model)
        check_model(model,check_sympy)
    seed1=[.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722]
    seed2=[.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721]
    for b,ratio,h,seed in ((1,'-.999','0.99983734',seed1),(1,'-1','0.99983734',seed1),
                            (2,'-1.999','0.99967146',seed2)):
        control(b,ratio,h,seed)
    print('The universal opposite-corner angular readings, diagonal identity at J=0,'
          ' both signed finite-spin identities and the exclusion arithmetic pass.')
