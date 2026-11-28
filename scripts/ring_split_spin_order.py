"""The finite-axis and shifted-time comparisons for the exterior spin order."""
import sympy as sp

from general_index_form import mixed_rows,mixed
from ring_split_two_angular_spin_budget import cases


def verify(g,check):
    H=g.horizon
    d,Y=g.z[H-1:H+1]
    p=g.endpoint_residues()
    outer,inner=-2*p[0],2*p[1]
    a=g.left_axes[0].direction[1]
    beta=g.rods[0].upper[0]
    row=(0,g.rods[0].inverse[0]-beta*g.rods[0].inverse[2])
    K=outer*beta**2
    time=g.time_measure('right')
    E=sum((Y-x)*v for x,v in time)
    U=E-Y*K
    Graw=0
    for i in range(1,H):
        x=g.z[i]
        Graw-=(Y/x-1)*mixed_rows(g,row,row,x,i)
    remote=0
    for i in range(H+1,len(g.z)):
        x=g.z[i]
        remote-=(1-Y/x)*mixed(g,0,0,x,i)
    G=1-beta**2-Y*(1-1/(outer*inner))+beta**2*remote
    check(Graw-G)
    j1,j2=g.spins
    def nonnegative(x):
        if not x>=0:
            check(x)
    nonnegative(d*U*G-(E-beta*j2)**2)
    if a==0:
        nonnegative((inner-1)*U*(Y+U/(1+K))-j1**2)


if __name__=='__main__':
    Q=sp.Rational
    assert Q(3,5)*(1+Q(3,5))<1
    assert Q(7,5)*(Q(7,5)-1)<Q(3,5)
    K=Q(2,5)
    assert 4*K*K>(1+K)*(1-K)**2
    P,U,Y,d,K=sp.symbols('P U Y d K', positive=True)
    B=(P-1)*(Y+U/(1+K))
    lo=U**2/(1+K)+Y*(K-1)*U+Y**2*K**2
    assert sp.cancel((U+Y*K)**2-U*(B+d)-lo-
                     ((K-P+1)*U**2/(1+K)+((K-P+1)*Y+Y-d)*U))==0
    for g,check in cases():
        verify(g,check)
    print('The finite-axis and shifted-time estimates, pressure constants and strict quadratic separation passed.')
