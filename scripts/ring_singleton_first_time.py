"""Interior shifted-time value and the first smaller-side time ratio with arbitrary tails."""
import sympy as sp
from ring_doubleton_classification import bernstein


def scalar():
    v,r,t,z=sp.symbols('v r t z')
    c=(2+3*v*v)/(4*(1+2*v*v))
    short=sp.cancel(16*(1+2*v*v)**2*(v*(1-r-v*c)**2-(1-v*(1+r))*(v*(1+r**3)-r)))
    cells=[]
    assert bernstein(short.subs(r,sp.Rational(13,20)*t),(v,t),cells)==(7,4)
    assert len(cells)==8
    print('Small ratio, exact cells:',cells)
    lo=r/(1+r**3);hi=1/(1+r);u=lo+t*(hi-lo)
    S=1-u*(1+r);D=u*u*((1+r**3)*u-r)
    num,den=sp.fraction(sp.factor((u*u*(1-r)**2-S*D/u*(1+1/(r-u)))*(r-u)/(u*(1-r)**2)))
    assert sp.factor(den-(r+1)**2*(r*r-r+1)**2)==0
    cells=[]
    assert bernstein(num.subs(r,(13+7*z)/20),(z,t),cells)==(7,3)
    assert len(cells)==3
    print('Large ratio, exact cells:',cells)
    a=sp.symbols('a')
    assert sp.expand((1+4*a)*(1+a)**2-(1+3*a)**2)==4*a**3


def native(g,exact=False):
    from flint import arb
    from general_index_form import mixed,mixed_rows
    from ring_exterior_duality import check_arb,check_sympy
    check=check_sympy if exact else check_arb
    zero=sp.S.Zero if exact else arb(0)
    H=g.horizon;N=len(g.rods)-1;residues=g.endpoint_residues()
    P0,P,r0,r1,q,qR=[
        residues[i]*factor for i,factor in ((0,-2),(1,2),(2,-2),(3,2),(-2,-2),(-1,2))]
    s=g.z[1];d,Y=g.z[H-1:H+1];Z=g.z[-1];h=Y-d;l=d-s;W=Z-d
    beta=g.rods[0].upper[0];alpha=-g.rods[-1].lower[0]
    A=g.left_axes[0];assert A.direction==(1,0) and A.complement==(0,1)
    tau=A.f0-beta*A.f1/s;ms=(Y-s)*r0*tau;mz=W*qR*alpha
    ti=g.time_measure('right');rt=g.time_measure('left');j1=g.spins[0]
    S=sum((Y-x)*v for x,v in ti[2:-1]);X=h*ti[-1][1];B=h*rt[0][1]
    V=(Y-s)*ti[1][1];U=W*rt[-1][1];E0=Y*ti[0][1]
    tl=(0,g.rods[0].inverse[0]);aa=(1,g.rods[1].inverse[2])
    G=zero;spin=zero
    for i in range(2,H):
        x=g.z[i];tt,ta,spat=[-mixed_rows(g,a,b,x,i) for a,b in ((tl,tl),(tl,aa),(aa,aa))]
        G+=(Y-x)/(x-s)*(tt-2*tau*ta+tau*tau*spat)
        spin+=(Y-x)*ta
    check(j1-ms-spin)
    remote=-mixed(g,1,1,Z,N-1)
    pred=1+tau*tau-Y/s*(P*tau*tau-P0*beta*beta)-(l+h)*(1-1/(r0*r1))+(Z-Y)/(Z-s)*tau*tau*remote
    check(G-pred)
    slack=l*(S+X)*G-(S+X-tau*(j1-ms))**2
    if S+X>0:
        assert slack>0
    else:check(slack)
    assert (l+h)**2*r0*r1>B+l/(l+W)*U
    assert W**2*q*qR>X+W/(l+W)*(V+S)
    terms=[];interior=zero
    for i in range(1,H-1):
        x=g.z[i];up=-mixed(g,1,1,x,i);low=mixed(g,N,N,x,i)
        terms.append((x,up-low))
        if i>1:interior+=(Y-x)*up
    Dy=-mixed(g,1,1,d,H-1)-mixed(g,N,N,d,H-1)
    HY=mixed(g,1,1,Y,H)+mixed(g,N,N,Y,H)
    check(Y*(P-1)**2/P-sum((Y-x)*v for x,v in terms)-(Z-Y)*(qR-remote)-h*Dy)
    check(d*(P-1)**2/P-sum((d-x)*v for x,v in terms)-W*(qR-remote)-h*HY)
    margin=(S+X)*(interior-h*mixed(g,1,1,d,H-1))-(j1-ms)**2
    if S+X>0:
        assert margin>0
    else:check(margin)
    check((j1-mz)**2-B*h*mixed(g,N,N,Y,H))
    print('Interior shifted time and both repeated-axis moments at',len(g.rods),'rods')


if __name__=='__main__':
    scalar()
    from ring_split_horizon_time_projection import control
    for key in ('1,-1,1','2,-1,-1','2,1,1','2,-1,0'):
        native(control('three',key))
    from general_balanced_corner_controls import alternating
    q=sp.Rational
    native(alternating((q(1,6),q(2,7),q(3,8),q(4,9)),(q(5,11),)),True)
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    for g in (balanced_ring(q(1,2),q(25,12)),two_spin_control()):
        verify_signed(g)
        assert not any(g.balance()) and len(g.axis_corners())==1
