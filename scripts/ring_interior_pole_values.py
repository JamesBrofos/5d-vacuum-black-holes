"""The finite parts of the two neighboring spatial self pairings at an interior axis."""
import sympy as sp
from flint import arb

from general_index_form import mixed
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import two_spin_control
from ring_one_sided_reconstruction import spatial_jump
from ring_partial_interval import certified_returning_controls
from ring_terminal_cross_kernel import seven_controls


def check_nodes(model, check):
    if len(model.right_axes)<2:return
    h=model.h
    gamma=model.spins[1]*model.rods[0].upper[0]
    def pressure(y):
        return 1+1/(y-h)+gamma/(y*(y-h))
    def derivative(y):
        return -1/(y-h)**2-gamma*(2*y-h)/(y*(y-h))**2
    for rod in range(3,len(model.rods)-1):
        center=model.right_axes[rod-2]
        u,v=tuple(model.rods[rod+1].inverse[2,1:]),center.direction
        before=tuple(model.rods[rod-1].inverse[2,1:])
        def det(a,b):return a[0]*b[1]-a[1]*b[0]
        sign=det(before,v)*det(u,v)
        n=int(sign*det(u,before)*det(u,v))
        assert tuple(i+n*j for i,j in zip(u,v))==tuple(sign*i for i in before)
        X,Y=model.z[rod-1:rod+1]
        b=Y-X
        t=-sum(i*j for i,j in zip(u,spatial_jump(center)))/b
        factor=t*(n-t)
        res=model.endpoint_residues()
        o1,l1,o2,l2=[sgn*val for sgn,val in zip((-2,2,-2,2),res[2*(rod-1):2*(rod+1)])]
        def regular(axis,y):
            val=0
            for idx,node in enumerate(model.z):
                if idx in (rod-1,rod):continue
                weight=mixed(model,axis,axis,node,idx)
                if check is check_arb and isinstance(weight,sp.Rational):weight=arb(int(weight.p))/int(weight.q)
                val+=weight/(y-node)
            return val
        common=o1*l2+l1*o2*factor**2
        check(b*(o1*regular(rod+1,X)-l1*t*t*regular(rod-1,X))-
              (b*derivative(X)*t*t+common-2*pressure(X)*factor))
        check(b*(l2*regular(rod-1,Y)-o2*(n-t)**2*regular(rod+1,Y))-
              (-b*derivative(Y)*(n-t)**2+common-2*pressure(Y)*factor))


if __name__=='__main__':
    Q=sp.Rational
    for k in (3,5,7):
        axes=[Axis((i%2,1-i%2),(1-i%2,i%2),Q(i+2,4*i+9)) for i in range(k)]
        m=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(m)
        check_nodes(m,check_sympy)
    for m in certified_returning_controls():check_nodes(m,check_arb)
    for _,m in seven_controls():check_nodes(m,check_arb)
    assert len(two_spin_control().right_axes)==1
    print('Both finite values verified on every ordinary middle and terminal axis of the controls.')
