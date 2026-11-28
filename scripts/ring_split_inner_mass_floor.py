"""Check the off-balance inner mass inequalities at exact projected-spin cancellation."""
import sympy as sp

from ring_exterior_duality import check_arb
from ring_split_horizon_time_projection import control


def check_inner(model):
    H=model.horizon
    d,Y=model.z[H-1:H+1]
    h=Y-d
    x,z=model.z[H-2],model.z[H+1]
    l,e=d-x,z-Y
    A=[(d-p,a) for p,a in model.time_measure('right') if p<d]
    B=[(p-Y,b) for p,b in model.time_measure('left') if p>Y]
    CL=1+sum(a for _,a in A)
    CR=1+sum(b for _,b in B)
    EL=sum((h+s)*a for s,a in A)
    ER=sum((h+t)*b for t,b in B)
    p=model.endpoint_residues()
    r,inner_l=-2*p[2*H-4],2*p[2*H-3]
    inner_r,q=-2*p[2*H+2],2*p[2*H+3]
    TL,TR=(-2*p[2*H-2])/CL,(2*p[2*H+1])/CR
    v=model.rods[H-1].inverse[2,1:]
    sigma2=sum(t*t for t in model.spins)/sum(int(t)**2 for t in v)
    check_arb(sigma2-(h+l)**2*r*A[-1][1])
    check_arb(sigma2-(h+e)**2*q*B[0][1])
    assert TL*l*r>(h/(h+l))**2*CR/CL
    assert TR*e*q>(h/(h+e))**2*CL/CR
    for u,pressure,opp,total in ((l,r*inner_l,CR,ER),(e,q*inner_r,CL,EL)):
        assert u*pressure<u+opp and u*u*pressure<u*u+u+u*total/(u+h)


if __name__=='__main__':
    Q=sp.Rational
    cap=Q(1,50)
    assert cap**2/4+cap/2+(1-cap)/6 < Q(2,3)**4
    assert Q(1,6)<Q(2,3)**4
    assert 8*Q(1,4)**2/81==Q(1,162)
    for kind,key in [('two','2,-1,0'),('three','1,-1,0')]:
        check_inner(control(kind,key))
    print('Both signed inner mass identities, the pressure comparisons and the strict scalar gap passed.')
