"""Finite exact comparisons for the positive winding-two six-rod split."""
from fractions import Fraction as F
from ring_split_negative_windings import sqrt_bounds


def reject(b,t0,t1,u0,u1,e0,e1):
    xlo,xhi=1-t1,1-t0
    a=1-t0*t0
    p=max((t0+sqrt_bounds(t0*t0+4*a*e0/(1+u1))[0])/(2*a),
          1/sqrt_bounds((b+2)*(1+u1))[1],F(1,2) if u0>=F(1,8) else F(0))
    v=max(1+t0,7*t0)
    U=p*u0*(v/xhi-t1)
    V=1-e0-p*xlo
    if U>=e1 or V<=0 or p*u0*(1+u0)*(v+t0)>=1:
        return 1
    # 2 p²(1-t)-p t(1-E) increases with p above the stated vertex.
    factor=F(b*(b+2),4)
    slope=factor*p*xlo-t1*(1-e0)
    if slope+factor*p*xlo>=0 and p*slope>=1-2*e0:
        return 2
    y=xhi*min(F(1,7),t1/(1+t1))
    K=(1+sqrt_bounds(y/(1-y))[1]/2)/sqrt_bounds(1-y)[0]
    rad=e1+F(1,50)
    N=min(V*sqrt_bounds(rad)[1],sqrt_bounds((e1-U)*rad)[1],e1*sqrt_bounds(1-e0)[1])
    if p>=K*e1+N:
        return 3
    return 0


def boxes(b):
    if b==2:
        mlow=F(7,30)
        tmax=F(17,20)
    else:
        mlow=F(0)
        coeff=F(8*b*(b+2)+1,7)
        while 2*mlow+coeff*mlow**2<F(49,50):
            mlow+=F(1,1000)
        mlow-=F(1,1000)
        tmax=F(99,100)
    assert 2*mlow+F(8*b*(b+2)+1,7)*mlow**2<F(49,50)
    assert tmax*tmax>(b+1)*F(4,3)*(1-tmax)
    cells=[((F(0),tmax),(u,v),(mlow,F(1)),0)
           for u,v in ((F(0),F(1,8)),(F(1,8),F(1)))]
    counts=[0]*4;maxdepth=0
    while cells:
        t,u,E,n=cells.pop()
        ruled=reject(b,*t,*u,*E)
        if ruled:
            counts[ruled]+=1;maxdepth=max(maxdepth,n)
            continue
        assert n<45,(t,u,E)
        ranges=[t,u,E]
        i=max(range(3),key=lambda i:ranges[i][1]-ranges[i][0])
        lo,hi=ranges[i];mid=(lo+hi)/2
        for ends in ((lo,mid),(mid,hi)):
            sub=ranges.copy();sub[i]=ends
            cells.append((*sub,n+1))
    print(b,'excluded cells by mass, third moment, and mixed spin:',counts[1:],'maximum depth',maxdepth)
    assert 2*F(7,30)+F(65,7)*F(7,30)**2<F(49,50)
    assert F(17,20)**2>4*(1-F(17,20))


if __name__=='__main__':
    for b in range(2,17):
        boxes(b)
    assert F(17,16)-F(1,38)>1
    from ring_split_affine_time import native
    native(2,'0.99967146',('-.01999','-.02001'),
           [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    import sympy as sp
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
