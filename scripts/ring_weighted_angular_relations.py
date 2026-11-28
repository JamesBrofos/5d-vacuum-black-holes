"""All affine angular relations and their weighted form on one-sided finite chains."""
import numpy as np
import sympy as sp
from flint import arb

from general_index_form import mixed
from general_rod_system import Axis,GeneralRodSystem,verify_signed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import two_spin_control
from ring_one_sided_reconstruction import spatial_jump
from ring_partial_interval import certified_returning_controls
from ring_terminal_cross_kernel import seven_controls


def verify(model,check):
    rods=model.right_axes
    k=len(rods)
    V=np.array([r.direction for r in rods],dtype=object)
    C=np.array([spatial_jump(r) for r in rods],dtype=object).T
    coords=model.z[2:]
    K=np.diag(coords)+np.triu(V@C,1)
    low=K-V@C
    eye=np.eye(k,dtype=int)
    basis=sp.Matrix(V.tolist()).T.nullspace()
    if not basis:return
    def val(v):
        if check is check_arb and isinstance(v,sp.Rational):return arb(int(v.p))/int(v.q)
        return v
    N=np.array([[val(a) for a in b] for b in basis],dtype=object).T
    def zeros(array):
        for z in array.flat:check(val(z))
    def gram(x,n):
        return np.array([[val(mixed(model,i+2,j+2,x,n)) for j in range(k)] for i in range(k)],dtype=object)
    inf=V@np.diag([1,-1])@V.T
    H=gram(0,0)+gram(model.h,1)
    factor=(-K.T)@N
    end=(model.h*eye-K.T)@N
    zeros(factor.T@H@end)
    source=factor.T@inf@end
    for i,x in enumerate(coords):
        F=gram(x,i+2)
        zeros(F@((x*eye-K.T)@N))
        upper=F[:,i]/F[i,i]
        zeros((K-x*eye)@upper)
        if i+1<k:
            lower=F[:,i+1]/F[i+1,i+1]
            zeros((low-x*eye)@lower)
        source=source-x*(x-model.h)*(N.T@F@N)
    zeros(source)


if __name__=='__main__':
    Q=sp.Rational
    for k in (3,4,5,7):
        # Static diagonal controls need matching exterior ending parity.
        axes=[Axis((i%2,1-i%2),(1-i%2,i%2),Q(2*i+3,4*i+9)) for i in range(k)]
        if k%2==0:continue
        m=GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(m)
        verify(m,check_sympy)
    for m in certified_returning_controls():verify(m,check_arb)
    for _,m in seven_controls():verify(m,check_arb)
    assert sp.Matrix([two_spin_control().right_axes[0].direction]).T.nullspace()==[]
    print('Both triangular eigenvector systems and every cross entry of the weighted form passed.')
