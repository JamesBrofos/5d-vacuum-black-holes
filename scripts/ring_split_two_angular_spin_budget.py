"""Check both angular spin rows, the first-pole projector and remote native squares."""
import numpy as np
import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_index_form import mixed_rows,mixed
from ring_exterior_duality import check_arb,check_sympy
from ring_family import balanced_ring,two_spin_control
from ring_native_reversal import reverse
from ring_split_horizon_time_projection import control


def verify(g,check):
    def cast(x):
        if check is check_arb and isinstance(x,sp.Rational):
            return arb(int(x.p))/int(x.q)
        return x
    def matrix(x):
        return np.array(x,dtype=object)
    a=g.left_axes[0].direction[1]
    assert g.left_axes[0].direction[0]==1
    H=g.horizon
    d,Y=g.z[H-1:H+1]
    p=g.endpoint_residues()
    outgoing,incoming=-2*p[0],2*p[1]
    t=(0,g.rods[0].inverse[0])
    beta=g.rods[0].upper[0]
    G0=matrix([[1,a],[a,a*a+incoming-1]])
    sums=matrix([[0,0],[0,0]])
    remote=matrix([[0,0],[0,0]])
    total=matrix([0,0]);spin=matrix([0,0]); clock=0;second=0
    for i,x in enumerate(g.z):
        if i==H:
            continue
        block=matrix([[-cast(mixed(g,j,k,x,i)) if i>=max(j,k) else 0
                       for k in range(2)] for j in range(2)])
        v=matrix([-cast(mixed_rows(g,t,(j,g.rods[j].inverse[2]),x,i)) if j<=i else 0
                  for j in range(2)])
        if i<H:
            time=-cast(g.adapted(0,x,i)[0,0])
            clock+=(Y-x)*time
            second+=(Y-x)**2*time
            spin+=(Y-x)*v
        else:
            remote+=block
        total+=v
        sums+=block
    time_sum=1+sum(w for x,w in g.time_measure('right'))
    for err in (sums-np.outer(total,total)/time_sum-G0).flat:
        check(err)
    j1,j2=g.spins
    for err in spin-matrix([j2,j1+a*j2]):
        check(err)
    first=outgoing*beta**2
    U=clock-Y*first
    S=clock**2+second-j2*j2
    det=lambda m:m[0,0]*m[1,1]-m[0,1]*m[1,0]
    def nonnegative(x):
        if not x>=0:
            check(x)
    if incoming>1:
        C=1+first-outgoing*(1+a*a/(incoming-1))
        B=S-j1*j1/(incoming-1)
        L=beta*(clock+Y)-j2+a*j1/(incoming-1)
        for val in (C,B,C*B-outgoing*L*L):
            nonnegative(val)
    qtime=U*U/(1+first)+second-Y**2*first
    zeta=outgoing*beta*(clock+Y)/(1+first)
    late_spin=spin-matrix([zeta,0])
    residual=qtime*(G0-matrix([[outgoing/(1+first),0],[0,0]])-remote)-np.outer(late_spin,late_spin)
    for val in (residual[0,0],residual[1,1],det(residual)):
        nonnegative(val)


def cases():
    Q=sp.Rational
    yield alternating([Q(1,3),Q(2,5)],[Q(5,9)]),check_sympy
    for ring in [balanced_ring(Q(1,2),Q(25,12)),*(two_spin_control(i,j) for i in (-1,1) for j in (-1,1))]:
        assert not any(ring.balance()) and len(ring.axis_corners())==1
        yield reverse(ring),check_sympy
    for kind,key in [('two','2,-1,0'),('three','1,-1,0'),('two','1,-1,1')]:
        m=control(kind,key)
        yield m,check_arb
        yield reverse(m),check_arb


if __name__=='__main__':
    for g,check in cases():
        verify(g,check)
    print('The two angular columns, first-pole projector and remote spin budgets passed.')
