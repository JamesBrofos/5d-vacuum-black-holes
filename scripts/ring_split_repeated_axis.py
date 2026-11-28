"""The repeated horizon direction on both sides, checked in original LT rows."""
import sympy as sp

from general_balanced_corner_controls import alternating
from general_index_form import mixed, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control


def repeated_row(model):
    H = model.horizon
    A, B = model.z[H-1:H+1]
    d, g, e = [sp.Matrix([model.rods[k].inverse[2]]) for k in (H-1, H, H+1)]
    assert d == e
    J = d[1]*model.spins[0] + d[2]*model.spins[1]
    y = sp.Symbol("y")
    p = sp.Matrix(model.transition(H-1, y, True))
    q = sp.Matrix(model.transition(H, y, True))
    assert all(sp.cancel(f) == 0 for f in (y-B)*e*q*p - (y-A)*d - J*g*p)
    return J


def check_spectrum(model):
    J = repeated_row(model)
    signed = verify_signed(model)
    H = model.horizon
    D, E = H-1, H+1
    A, B = model.z[D:E]
    v1, v2 = map(sp.sympify, model.rods[D].inverse[2, 1:])
    left, right = [], []
    for i in model.axis_corners():
        x = model.z[i]
        dc = mixed(model, D, E, x, i)
        if i < D:
            dd = mixed(model, D, D, x, i)
            dh = mixed(model, D, H, x, i)
            assert sp.cancel((B-x)*dc - (A-x)*dd + J*dh) == 0
            left.append((i, dd, dc))
        else:
            ee = -mixed(model, E, E, x, i)
            eh = -mixed(model, E, H, x, i)
            assert sp.cancel((x-A)*(-dc) - (x-B)*ee + J*eh) == 0
            right.append((i, ee, -dc))
    assert sum(m for _,_,m in left) - sum(m for _,_,m in right) == v1**2-v2**2
    h=model.h
    measures_l,measures_r=map(model.time_measure, ("right","left"))
    no_l,no_r=[(x,w) for x,w in measures_l if x<A],[(x,w) for x,w in measures_r if x>B]
    cl,cr=1+sum(w for _,w in no_l),1+sum(w for _,w in no_r)
    axis_energy=sum((A-x)*w for x,w in no_l)+sum((x-B)*w for x,w in no_r)
    ell,hm,hp,rm=(-2*signed[2*D],-2*signed[2*D+1],2*signed[2*H],2*signed[2*H+1])
    tl,tr=ell*hp,rm*hm
    x_l,x_r=h*dict(measures_l)[A],h*dict(measures_r)[B]
    assert x_l*(x_l+h*cl)==J**2/tl and x_r*(x_r+h*cr)==J**2/tr
    assert 1+h==axis_energy+x_l+h*cl+x_r+h*cr
    if not any(model.balance()):
        assert tl==tr
        assert (1-axis_energy)**2>=h**2+4*J**2/tl and axis_energy<1
    if len(model.right_axes)==1 and (v1,v2)==(0,1):
        e=model.right_axes[0].length
        j,h=model.spins[1],model.h
        Z=model.z[-1]
        W=Z-A
        rm,hm=2*signed[2*H+1],-2*signed[2*D+1]
        u,q=2*signed[-1],-2*signed[-2]
        s=model.rods[-1].lower[0]**2
        time=(len(model.rods)-1,model.rods[-1].inverse[0])
        erow=(E,model.rods[E].inverse[2])
        def value(a,b,i):
            return mixed_rows(model,a,b,model.z[i],i)
        lower,upper=value(erow,time,D),value(erow,time,H)
        assert lower == -upper and lower**2==(j/h)**2
        assert value(time,time,H)==j**2/(h**2*rm)
        assert 1/hm==1+u*s+j**2/(h*h*rm)
        extra=sum(value(erow,erow,i) for i in range(D))
        assert (1+u*s)*rm*hm+extra == q-1
        rrow=(len(model.rods)-1,model.rods[-1].inverse[2])
        c0=value(time,rrow,len(model.z)-1)
        cross=value(time,rrow,H)
        assert c0**2==u**2*s
        assert abs(model.spins[0])==abs(W*c0+h*cross)
        k2=value(time,time,H)
        c2=value(rrow,rrow,H)
        sum2=sum(value(rrow,rrow,i) for i in range(D))
        assert sum2 == 1-u-c2+(c0**2+2*c0*cross+c2*k2)/(1+u*s+k2)
        if D:
            M=A*(model.corner_product(0)-1)
            U=M-1-W*u*s/Z
            assert U==j**2/(h*B*rm)
            assert j**2/B**2==rm*hm*U*(U+h*(1+u*s)/B)
    if J == 0:
        assert all(m>=0 for _,_,m in left+right)
        if len(model.right_axes) == 1 and (v1,v2)==(0,1):
            assert len(right)==1
            e = model.right_axes[0].length
            q = -2*signed[-2]
            assert q*e/(e+model.h) == 1+sum(m for _,_,m in left)
            if left:
                l = model.left_axes[-1].length
                p = left[-1][1]
                assert p == 2*signed[2*(H-2)+1] and p>0
                assert q*e/(e+model.h) >= 1+p*l/(l+model.h)
                print("split", len(model.rods), "rods", "single-right mass",
                      q*e/(e+model.h), "left masses", tuple(m for _,_,m in left))
            else:
                assert q*e/(e+model.h)==1
    return left,right


def symbolic_transfer():
    # Both sides carry finite axes, with arbitrary jumps. The local row relation
    # has no dependence on the remaining rods or mixed Gram symmetry.
    f,g,u,v,j,k,w,t = sp.symbols("f g u v j k w t")
    d,e = sp.symbols("d e", nonzero=True)
    model = GeneralRodSystem([Axis((1,2),(0,1),d,f,g)], [Axis((1,2),(0,1),e,u,v)],
                             (j,k), (w,t))
    assert repeated_row(model)==j+2*k


if __name__ == "__main__":
    Q=sp.Rational
    u=sp.Symbol("u")
    m=u*(16-u)/18
    poly=sp.Poly(sp.cancel(18**2*(u**3-(u-1)**2*m*(m-1))/u),u,domain=sp.QQ)
    assert poly.count_roots(4,16)==0 and poly.eval(5)>0
    M=Q(100**2-1,3000)
    assert 0<(M-1)*M<8<100-1
    d,e,h,P,q=Q(1,2),Q(1,3000),Q(1,100000),2,100
    Y,Z,W=d+h,d+h+e,h+e
    s0=1+1/Q(P-1)-1/Q(q)
    M=d*(P**2-1)
    U0=M-1-W*q*s0/Z
    assert U0==Q(109109,300206) and s0==Q(199,100)
    assert 0<U0*(U0+h*(1+q*s0)/Y)<Q(3,8)**2
    assert (M-1)**2*(1+e/Y)**2<Q(3,8)**2*s0
    assert (1+Q(1,20))*Q(3,8)+Q(3,8)==Q(123,160)<1
    u=sp.Symbol("u", positive=True)
    S=5*u/6
    surplus=(1+S/2)*(u+(u+1)/5+S)-u*(u+2)
    assert sp.expand(360*surplus)==-55*u**2+42*u+72
    assert Q(3,7) < Q(1,3)*(1+Q(1,3)) and (1+Q(1,3))**2<Q(11,6)
    assert Q(3,4)==Q(1,2)*(1+Q(1,2)) and (1+Q(1,2))**2<Q(5,3)*Q(6,5)**2
    symbolic_transfer()
    check_spectrum(balanced_ring(Q(1,2), Q(3,4)+Q(4,3)))
    check_spectrum(two_spin_control())
    check_spectrum(alternating((Q(2,5),Q(5,7)), (Q(1,8),)))
    check_spectrum(alternating((Q(1,6),Q(2,7),Q(3,8),Q(4,9)), (Q(5,11),)))
    check_spectrum(alternating((Q(3,8),), (Q(1,6),Q(2,7))))
    print("Repeated-row transport and both signed mixed-moment identities passed.")
