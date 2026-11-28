"""Verify the six-rod two-spin mixed rows and the ordinary upper projections."""

import sympy as sp
from flint import arb

from general_index_form import mixed, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_partial_interval import certified_returning_controls


def scalar_algebra():
    d,b,e,h,a,z,t,E,x,y,J,cYwY,cZwZ = sp.symbols('d b e h a z t epsilon x y J cYwY cZwZ')
    s,S=d+b,d+b+e
    Y,Z=h+s,h+S
    k=S*b*(a-z)/(s*(b+e)*z)
    second=-s*z*t-(s+E)*x*z*z-J*cYwY
    third=S*(e-b*(a-z)*t)/(b+e)-(S+E)*y-J*cZwZ
    drift=S*e/(b+e)-Z*y+k*Y*x*z*z-(E-h)*(y-k*x*z*z)-J*(cZwZ-k*cYwY)
    assert sp.cancel(third-k*second-drift)==0
    assert sp.expand((h+S)**2-3*h*(4*S+h)/4-(S-h/2)**2)==0
    assert sp.expand(1-x*(1/y-1)-y-(1-y)*(1-x/y))==0


def native_checks(model, comparison, signed):
    if signed:
        verify_signed(model)
    h=model.h
    first,D,E=model.right_axes
    d,b,e=first.length,D.length,E.length
    s,S=d+b,d+b+e
    X,Y,Z=model.z[-3:]
    a=D.direction[1]
    t,z=D.f1/b,E.f1/e
    mY=-z*t
    mZ=(e-b*(a-z)*t)/(b+e)
    ma=[1-mY-mZ,mY,mZ]
    pole_ids=[2,3,4]
    rho=model.rods[-1].lower[1]
    native_L=lambda idx: (idx,model.rods[idx].inverse[2])
    complement=(0,model.rods[0].inverse[1])
    gauges=[ma[0],z,1]
    differences=[(b+e)*t,e,0]
    for idx,position,magnitude,gauge,offset in zip(pole_ids,(X,Y,Z),ma,gauges,differences):
        comparison(-mixed(model,0,2,position,idx)-magnitude)
        comparison(-mixed(model,0,idx,position,idx)-gauge)
        comparison(-mixed_rows(model,complement,native_L(idx),position,idx)-(rho*gauge-offset))
    if not signed and not isinstance(h, arb):
        return
    j1,j2=model.spins
    w1,w2=model.velocities
    beta,g=model.rods[0].upper
    epsilon=h+w2*j2
    Delta=j2*(beta+w1*(g-rho))
    J=j2*w1
    resid=model.endpoint_residues()
    q1,r,q=[-2*resid[2*i] for i in pole_ids]
    comparison(X*d*q1-(X*(d+epsilon)+Delta)*ma[0]-J*(b+e)*t)
    comparison(-Y*s*t*r-(Y*(s+epsilon)+Delta)*z-J*e)
    comparison(Z*S*q*ma[2]-Z*(S+epsilon)-Delta)
    for idx,position,gauge,offset in zip(pole_ids,(X,Y,Z),gauges,differences):
        upper=-mixed_rows(model,native_L(1),native_L(idx),position,idx)
        comparison(position*(upper-w2*gauge)-(beta+w1*(g-rho))*gauge-w1*offset)


def rational_zero(value):
    assert not sp.sympify(value).has(sp.Float)
    assert sp.cancel(value)==0, value


def controls():
    Q=sp.Rational
    for a in (-2,-1,0,1,2):
        axes=[Axis((0,1),(1,0),Q(3,7),Q(-1,4),Q(1,8)),
              Axis((1,a),(0,1),Q(1,5),Q(1,3),Q(-2,7)),
              Axis((0,1),(1,0),Q(4,9),Q(2,5),Q(7,19))]
        native_checks(GeneralRodSystem([],axes,(Q(5,8),Q(2,7)),(Q(3,10),Q(1,4))),rational_zero,False)
    axes=[Axis(v,w,Q(l)) for v,w,l in (((0,1),(1,0),'3/7'),((1,0),(0,1),'1/5'),
                                       ((0,1),(1,0),'1/6'))]
    native_checks(GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0))),rational_zero,True)
    for model in [balanced_ring(Q(1,2),Q(3,4)+Q(4,3)),
                  *(two_spin_control(i,j) for i in (-1,1) for j in (-1,1))]:
        verify_signed(model)
        assert len(model.right_axes)==1 and not any(model.balance())

    def interval_zero(v):
        assert isinstance(v,arb) and v.contains(0) and v.rad()<arb('1e-55'),v

    for model in certified_returning_controls():
        native_checks(model,interval_zero,False)
    print("Mixed and complementary upper projections agree at five rational angular frames,")
    print("one signed six-rod static point, and three certified rotating six-rod cubes.")


if __name__=='__main__':
    scalar_algebra()
    controls()
