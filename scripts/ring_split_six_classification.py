"""Two local pressures and the repeated exterior-axis spin costs at six rods."""
from math import comb
import sympy as sp


def scalar():
    r,s,D=sp.symbols('r s D')
    poly=r*s*(1-r)**2-(1-s)*(1+r)**2*(s*(1-r+r*r)-r)
    discr=sp.discriminant(poly.subs(s,1-D),D)
    assert sp.factor(discr-(1-r)**2*(r**3-2*r*r-2*r-1)*(r**3+2*r*r+2*r-1))==0
    assert sp.Rational(3,8)**3+2*sp.Rational(3,8)**2+2*sp.Rational(3,8)-1>0
    assert sp.Rational(3,8)*sp.Rational(11,8)<sp.Rational(5,8)
    T,L,q=sp.symbols('T L q')
    v=(T+L)/2;u=T*L;angle=(T-L)/2
    f=(v-u)**2-(1-u-v)*(u+angle)**2
    assert sp.factor(f-u*(1-2*T)-(v+u)*(u+angle)**2)==0
    assert sp.factor((8*f/T**2-((T+L*(2*T+1))*(1+q)**2-8*q)).subs(q,L*(2*T-1)/T))==0
    assert sp.factor(4*(1+q)**3-27*q)==(q+4)*(2*q-1)**2
    assert sp.Rational(173,100)**2<3 and sp.Rational(141,100)**2<2
    assert 3*sp.Rational(173,200)+sp.Rational(141,100)>4


def independent_bernstein():
    v,t=sp.symbols('v t')
    k=1-t*t
    f=sp.Poly((1-v*k)**2-(1-v-v*v*k)*(t+v*k)**2,v,t)
    m,n=f.degree(v),f.degree(t)
    for lo,hi in ((0,sp.Rational(1,2)),(sp.Rational(1,2),1)):
        power=sp.Poly(f.as_expr().subs(v,lo+(hi-lo)*v),v,t)
        coeffs=[sum(power.nth(i,j)*sp.Rational(comb(a,i)*comb(b,j),comb(m,i)*comb(n,j))
                    for i in range(a+1) for j in range(b+1))
                for a in range(m+1) for b in range(n+1)]
        assert min(coeffs)>=0
        print('Independent capped-ellipse Bernstein check:',lo,hi,'minimum',min(coeffs))


if __name__=='__main__':
    scalar()
    independent_bernstein()
    from ring_split_lattice_moments import spinning
    from ring_split_affine_time import native
    for b,h,r,seed in [
        (1,'0.99983734','-.00999',[.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722]),
        (2,'0.99967146','-.02001',[.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])]:
        spinning(b,h,r,seed)
        native(b,h,(r,),seed)
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
