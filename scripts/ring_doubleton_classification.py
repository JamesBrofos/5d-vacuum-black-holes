"""Augmented two-pressure comparison and the costs on an arbitrary opposite list."""
from fractions import Fraction as F
from math import comb
import numpy as np
import sympy as sp


def bernstein(poly,variables,paths):
    power=sp.Poly(poly,*variables)
    degrees=tuple(int(d) for d in power.degree_list())
    grid=np.full(tuple(d+1 for d in degrees),F(0),dtype=object)
    for ix,coef in power.terms():
        grid[ix]=F(coef)
    for ax,d in enumerate(degrees):
        raw=np.moveaxis(grid,ax,0)
        new=raw.copy()
        for i in range(d+1):
            new[i]=sum(F(comb(i,j),comb(d,j))*raw[j] for j in range(i+1))
        grid=np.moveaxis(new,0,ax)
    def check(cell,path):
        if cell.min()>=0:
            paths.append(path)
            return
        assert len(path)<8,path
        ax=len(path)%len(variables)
        cur=np.moveaxis(cell,ax,0)
        l,r=cur.copy(),cur.copy()
        for i in range(degrees[ax]+1):
            l[i],r[degrees[ax]-i]=cur[0],cur[-1]
            cur=(cur[1:]+cur[:-1])/2
        for j,part in enumerate((l,r)):
            check(np.moveaxis(part,0,ax),(*path,j))
    check(grid,())
    return degrees


def scalar():
    r,k,q=sp.symbols('r k q')
    C=(k+r*q)**2;A=C-(1-r)**2;H=(1+r)*C
    G=r*H**2-A*H*(1-k*k+r**3*(1-q*q))-A*A*k*k*r*r*(1-q*q)
    cells=[]
    assert bernstein(G,(r,k,q),cells)==(8,6,6)
    assert len(cells)==3
    print('Order v >= u:',cells)
    u,t=sp.symbols('u t')
    short=u*(1-r-u/4)**2-(1-u*(1+r))*(u*(1+r**3)-r)
    cells=[]
    assert bernstein(short.subs(r,sp.Rational(7,10)*t),(u,t),cells)==(3,4)
    assert len(cells)==6
    print('Order u > v, small ratio:',cells)
    assert F(7,10)-F(10,17)>F(1,9)
    assert F(7,10)**2+F(7,10)>1
    assert F(3,10)**2*10<4*F(3,4)*F(1,2)


def measured(g,exact=False):
    from flint import arb
    from general_index_form import mixed,mixed_rows
    from ring_exterior_duality import check_arb,check_sympy
    check=check_sympy if exact else check_arb
    zero=sp.S.Zero if exact else arb(0)
    H=g.horizon;N=len(g.rods)-1
    A=(1,g.rods[1].inverse[2]);R=(N,g.rods[N].inverse[2])
    tl=(0,g.rods[0].inverse[0]);tr=(N,g.rods[N].inverse[0])
    p=g.endpoint_residues()
    s,l=[a.length for a in g.left_axes];d,Y=g.z[H-1:H+1];Z=g.z[-1]
    h=Y-d;W=Z-d;e=Z-Y;z=g.left_axes[0].f1/s
    P=2*p[1];r0,r1=-2*p[2],2*p[3];qin=2*p[-1]
    J=g.spins[0];ms=-(l+h)*mixed_rows(g,tl,A,s,1);mz=-W*mixed_rows(g,tr,R,Z,N-1)
    B=h*mixed_rows(g,tr,tr,Y,H);X=-h*mixed_rows(g,tl,tl,d,H-1)
    U=W*mixed_rows(g,tr,tr,Z,N-1);V=-(l+h)*mixed_rows(g,tl,tl,s,1)
    alpha=-g.rods[-1].lower[0]
    check(mz*alpha-U)
    nonterm=zero;spin=zero
    angularY=zero;angulard=zero;otherd=zero;otherY=zero
    for i in range(H+1,N):
        x=g.z[i];a=-mixed(g,1,1,x,i);c=mixed(g,N,N,x,i)
        angularY+=(x-Y)*a;angulard+=(x-d)*a
        if i!=N-1:
            nonterm+=(x-d)*mixed_rows(g,tr,tr,x,i)
            spin-=(x-d)*mixed_rows(g,tr,R,x,i)
            otherd+=(x-d)*c;otherY+=(x-Y)*c
    sA=l*(r0-z*z/r1);sAY=(l+h)*(r0-z*z/r1)
    HA=mixed(g,1,1,Y,H);HR=mixed(g,N,N,Y,H)
    DA=-mixed(g,1,1,d,H-1);DR=-mixed(g,N,N,d,H-1)
    check(d*(P-1)**2/P-sA-W*qin+angulard-otherd-h*(HA+HR))
    check(Y*(P-1)**2/P-sAY-e*qin+angularY-otherY-h*(DA+DR))
    check((J-ms)**2-X*h*DA)
    check((J-mz-spin)**2-B*h*HR)
    check(J-mz-spin+h*mixed_rows(g,tr,R,Y,H))
    if B+nonterm>0:
        assert (B+nonterm)*(h*HR+otherd)-(J-mz)**2>0
    assert (l+h)**2*r0*r1>B+l/(l+W)*(U+nonterm)
    assert W**2*(-2*p[-2])*qin>X+W/(l+W)*V
    # The exterior shift uses its measured outgoing/incoming pressure product.
    remote=zero
    for i in (0,1):
        x=g.z[i];remote+=(d-x)/(Z-x)*mixed(g,N,N,x,i)
    G=1-alpha**2+alpha**2*remote-W*(1-1/(-2*p[-2]*qin))
    if B+nonterm>0:
        assert (B+nonterm)*e*G-(U+B+nonterm-alpha*J)**2>0
    else:check(U+B+nonterm-alpha*J)
    print('Full common-row endpoint sums and shifted right spin with',len(g.right_axes),'right rods')


if __name__=='__main__':
    scalar()
    from ring_split_horizon_time_projection import control
    for key in ('1,-1,1','2,1,1','2,-1,0','1,1,-1'):
        measured(control('two',key))
    from general_balanced_corner_controls import alternating
    rat=sp.Rational
    measured(alternating((rat(2,7),rat(3,5)),(rat(1,4),rat(5,11),rat(2,9))),True)
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    for g in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(g)
        assert not any(g.balance()) and len(g.axis_corners())==1
