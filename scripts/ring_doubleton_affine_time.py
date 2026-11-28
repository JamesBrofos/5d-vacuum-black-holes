"""Horizon mixed squares on a two-axis exterior with any number of opposite axes."""
import sympy as sp
from flint import arb

from general_index_form import mixed
from general_rod_system import verify_signed
from ring_exterior_duality import check_arb
from ring_family import balanced_ring,two_spin_control
from ring_split_horizon_time_projection import control


def verify(g):
    A,B=g.left_axes
    assert A.direction==(1,0) and B.direction[1]==1
    b=B.direction[0]
    s,l=A.length,B.length
    _,_,d,Y,*_ = g.z
    Z=g.z[-1]
    h,W,e=Y-d,Z-d,Z-Y
    p=g.endpoint_residues()
    P0,P,r0,r=-2*p[0],2*p[1],-2*p[2],2*p[3]
    z=A.f1/s
    w=b-z
    I=-g.spins[1]-z*g.spins[0]
    M=-Y*P0*g.rods[0].upper[0]
    left=g.time_measure('right')
    X=h*left[-1][1]
    Cplus=X+h*(1+sum(a for _,a in left[:-1]))
    def phi(u,v):
        return s*s*(1-z*z)+(P*z*z-P0)*u*v+(r-r0*w*w)*(s-u)*(s-v)
    remote=[]
    for k in range(4,len(g.z)-1):
        deriv=(1,b,-1)
        gamma=-sum(deriv[i]*deriv[j]*mixed(g,i,j,g.z[k],k) for i in range(3) for j in range(3))
        remote.append((g.z[k],gamma))
        assert gamma>0
    def upper(a):
        return phi(a,Z)+sum((x-a)*(Z-x)*weight for x,weight in remote)
    diff=I-M
    second=I-d*M/Y
    check_arb(W*(s/l)**2*diff*diff-X*upper(Y))
    check_arb(e*(s/(l+h))**2*second*second-Cplus*upper(d))
    difference=(upper(d)/l-upper(Y)/(l+h))*l*(l+h)/(s*s)
    remote_cost=sum(h*(x-s)*(Z-x)*v/(s*s) for x,v in remote)
    check_arb(difference-h*((P*z*z-P0)*Z/s+1-z*z)-remote_cost)
    if not X.contains(0):
        check_arb(difference-e*second*second/((l+h)*Cplus)+W*diff*diff/(l*X))
    right_in=2*p[-1]
    right=g.time_measure('left')
    V=(l+h)*left[1][1]
    U=W*right[-1][1]
    Bmass=h*right[0][1]
    left0=Y*left[0][1]
    assert (l+h)**2*r0*r>Bmass+l/(l+W)*(sum((x-d)*a for x,a in right[1:]))
    assert W*W*(-2*p[-2])*right_in>X+W/(l+W)*V+W/Z*left0
    print('number of interior opposite derivative squares',len(remote),'total tail correction',str(remote_cost)[:45])


if __name__=='__main__':
    for k in ('1,-1,1','2,-1,0','2,1,1','1,1,-1'):
        verify(control('two',k))
    Q=sp.Rational
    for g in (balanced_ring(Q(1,2),Q(25,12)),two_spin_control()):
        verify_signed(g)
        assert len(g.axis_corners())==1 and not any(g.balance())
