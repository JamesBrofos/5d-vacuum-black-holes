"""Exact retained outer pressures and the scalar horizon exclusion."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import two_spin_control, balanced_ring


def check_algebra():
    a,b,t=sp.symbols("a b t")
    u=a+(a+1)/b
    v=b+(b+1)/a
    f=(1+v)*u/(a*(a+2))+v/(b*(b+2))
    assert sp.cancel(f.subs(a,6)-1-(b+1)*(42*b*b-155*b+146)/(288*b*(b+2)))==0
    assert 155**2-4*42*146==-503
    cs=[(b+1)*(b+2), b**3-45*b*b-41*b+6, 53*b**3+109*b*b+208*b+154,
        4*(b+1)*(13*b*b+51*b+75), 50*(b+1)*(b+2)]
    num=(1+u+v+50*(f-1))*a*a*b*(a+2)*(b+2)
    assert sp.cancel(num-sp.Poly.from_list(cs,gens=a).as_expr())==0
    delta=sp.expand(4*cs[0]*cs[2]-cs[1]**2)
    assert delta==-b**6+302*b**5-871*b**4-1138*b**3+2843*b**2+4004*b+1196
    assert sp.Poly((256*b*b-871*b-1138).subs(b,t+6),t).all_coeffs()==[256,2201,2852]
    for l,r,minimum in ((0,3,1196),(3,6,10175)):
        coeff=sp.Poly(sp.cancel((1+t)**6*delta.subs(b,(l+r*t)/(1+t))),t).all_coeffs()
        assert min(coeff)==minimum and coeff[0]==delta.subs(b,r)


def check_native(model):
    rs=verify_signed(model)
    assert model.left_axes and model.right_axes
    i=model.horizon
    d,y=model.z[i-1:i+1]
    z=model.z[-1]
    e=z-y
    w=e+model.h
    ell,p=-2*rs[0],2*rs[1]
    q,u=-2*rs[-2],2*rs[-1]
    beta=model.rods[0].upper[0]
    alpha=-model.rods[-1].lower[0]
    u0,vz=ell*beta**2,u*alpha**2
    assert model.time_measure('right')[0]==(0,u0)
    assert model.time_measure('left')[-1]==(z,vz)
    assert d*(ell*p-1)>=1+w*vz/z and e*(q*u-1)>=1+y*u0/z
    assert y*u0+w*vz<=1-model.h
    assert ell!=p or q!=u


if __name__=="__main__":
    check_algebra()
    q=sp.Rational
    for control in [alternating([q(1,3)],[q(2,5),q(5,9)]),
                    GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5),0)],
                                     [Axis((0,1),(1,0),q(1),0,0)],(q(1),q(0)),(q(4,5),q(0))),
                    GeneralRodSystem([Axis((1,0),(0,1),q(1),0,0)],
                                     [Axis((0,1),(1,0),q(9,25),q(1,5),0)],
                                     (q(0),q(1)),(q(0),q(4,5)))]:
        check_native(control)
    for ring in [two_spin_control(),balanced_ring(q(1,2),q(3,4)+q(4,3))]:
        verify_signed(ring)
        assert not ring.left_axes and all(gap==0 for gap in ring.balance())
    print("Retained native time and pressure weights, both PS controls, and the 1/50 bound passed.")
