"""Two pressure comparisons finish the positive spatial-jump collapse test."""
from fractions import Fraction as F
from ring_split_negative_windings import sqrt_bounds


def excludes(b,m,M):
    """The right mass lies in [m,M] and the projected spin has lower bound j."""
    j=max(F(0),(b+1)*m-1,1-(b+1)*M)
    U=M-j*j/M
    if U<=0 or U<j/sqrt_bounds(1-m)[1]:
        return True
    Q=min(F(1,b*(b+1)),(M-j)**2/(1-M))
    A=sqrt_bounds(M)[1]/(1-Q)
    a=sqrt_bounds((1-Q)*m)[0]
    Vlo=1-M-A-U**2
    Vhi=1-m-a
    if Vhi<=0:
        return True
    if Vlo<=0:
        return False
    K=sqrt_bounds(max(j*j/M,m-U**3/Vlo,F(0)))[0]
    if K==0:
        return False
    z=sqrt_bounds(Vhi/K)[1]
    if z<1:
        return True
    return 1-(1+z)*M>A and (b-z)*Vlo/z>A


def scalar():
    for b,ends in [(3,[(1,5),(7,30),(1,4),(31,120),(4,15),(11,40),(17,60),(3,10),(1,3)]),
                   (4,[(1,6),(5,24),(1,4)])]:
        ends=[F(*pair) for pair in ends]
        assert ends[0]==F(1,b+2) and ends[-1]==F(1,b)
        assert all(m<M and excludes(b,m,M) for m,M in zip(ends,ends[1:]))
        print('All positive limits excluded at winding',b,'in',len(ends)-1,'rational intervals')
    assert F(1,5)/(1-F(1,30))**2<F(7,15)**2
    assert 1-F(1,5)-F(7,15)-F(1,25)>F(2,7)
    assert F(1,25)/F(2,7)<F(1,7)
    assert F(7,6)*F(1,5)**3<F(1,3)**4
    assert F(6*5**4,7*(5+2))>F(8,3)**4
    assert F(5,3)*F(2,7)>F(7,15)


if __name__=='__main__':
    scalar()
    from ring_split_affine_time import native
    native(2,'0.99967146',('-.01999','-.02001'),
           [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
    from ring_family import balanced_ring,two_spin_control
    from general_rod_system import verify_signed
    import sympy as sp
    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
