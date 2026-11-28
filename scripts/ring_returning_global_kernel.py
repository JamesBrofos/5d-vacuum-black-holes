"""The affine relation among all finite angular rows on an arbitrary returning chain."""
import numpy as np
import sympy as sp

from general_index_form import mixed
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import two_spin_control
from ring_one_sided_reconstruction import spatial_jump
from ring_partial_interval import certified_returning_controls
from ring_terminal_cross_kernel import seven_controls


def compare(model,check):
    axes=model.right_axes
    rods=list(range(2,len(model.rods)-1))
    if len(axes)<2:
        return
    h=model.h
    s=list(np.cumsum([a.length for a in axes]))
    x=[h+si for si in s]
    c=[spatial_jump(a) for a in axes]
    generators=np.array([a.direction for a in axes],dtype=object)
    def vector(y):
        return np.array([y-x[0],*(-v[1] for v in c[1:-1]),x[-2]-y],dtype=object)
    def fn(i,j,y,node):
        val=mixed(model,i,j,y,node)
        if check is check_arb and isinstance(val,sp.Rational):
            from flint import arb
            return arb(int(val.p))/int(val.q)
        return val
    # Native Gram matrices at all singular nodes, including 0 and h.
    grams=[np.array([[fn(i,j,y,n) for j in rods] for i in rods],dtype=object)
           for n,y in enumerate(model.z)]
    for n,(g,y) in enumerate(zip(grams,model.z)):
        for value in g@vector(y):
            check(value)
    earlier=grams[0]+grams[1]
    v0,vh=vector(0),vector(h)
    Ph=((v0-vh)@earlier@vh)/h
    Lh=earlier[0]@vh
    E=[g[-1,-1] for g in grams[2:-1]]
    C=sum(col[0]*rod[0] for col,rod in zip(c[1:-1],generators[1:-1]))
    G=C+sum(si*e for si,e in zip(s[:-2],E[:-1]))
    res=model.endpoint_residues()
    q=-2*res[-2]
    m=-mixed(model,0,2,x[-1],len(model.z)-1)
    # g_k=1 on the returning chart, so m is A_1's amplitude divided by the E pivot square root.
    check(-Lh-Ph-(C+sum(si*e for si,e in zip(s[:-1],E))-s[-1]*q*(1-m)))
    upper=[-mixed(model,0,0,y,node) for node,y in enumerate(model.z) if node>1]
    j2=model.spins[1]
    gamma=j2*model.rods[0].upper[0]
    T=-4*res[0]*res[2]
    epsilon=h+j2*model.velocities[1]
    check(C-(s[-1]-epsilon+(h+gamma)*T-sum(si*value for si,value in zip(s,upper))))
    check(Lh**2-Ph*(-2*res[1])*j2*j2/h)
    return G


if __name__=='__main__':
    Q=sp.Rational
    for count in (3,5,7):
        axes=[Axis((i%2,1-i%2),(1-i%2,i%2),Q(i+1,3*i+5)) for i in range(count)]
        model=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(model)
        compare(model,check_sympy)
    for m in certified_returning_controls():
        print('Six-rod prefix contribution',compare(m,check_arb).str(10))
    for name,m in seven_controls():
        print(name,'prefix contribution',compare(m,check_arb).str(10))
    for i in (-1,1):
        for j in (-1,1):
            assert len(two_spin_control(i,j).right_axes)==1
    print('All native affine kernels, horizon squares and full-prefix D identities passed.')
