"""Exact exclusion boxes for the remaining negative-jump scalar comparison."""
from fractions import Fraction as Q
from math import isqrt
import sympy as sp


def sqrt_bounds(value):
    """Outward dyadic bounds using integer square roots only."""
    scale = 1 << 28
    n = isqrt(value.numerator*scale*scale // value.denominator)
    lower = Q(n,scale)
    return lower, (lower if lower*lower==value else Q(n+1,scale))


def excludes(b,tl,th,ul,uh):
    x0,x1 = 1-th,1-tl
    C = Q(9,8) if tl>=Q(3,4) else Q(4,3)
    if tl*sqrt_bounds(tl)[0] >= (b+1)*C*x1:
        return True
    p = max(tl/(1-tl*tl),1/sqrt_bounds((b+2)*(1+uh))[1],
            Q(1,2) if ul>=Q(1,8) else Q(0))
    jump = b*sqrt_bounds(x0)[0]+1/sqrt_bounds(x1)[1]-1/sqrt_bounds(p)[0]
    v = max(7*tl,1+tl+max(0,jump)**2)
    if p*ul*(1+ul)*(v+tl)>=1:
        return True
    coeff = v-2*th-b*b*(2*x1+uh)
    f = 1-2*th+2*b*x0+min(ul*coeff,uh*coeff)
    return f+x0*x0>0 and p*(f+x0*x0)>=x1


def finite_ranges():
    for b in range(2,22):
        boxes=[(tl,th,ul,uh,0) for tl,th in ((Q(0),Q(3,4)),(Q(3,4),Q(1)))
               for ul,uh in ((Q(0),Q(1,8)),(Q(1,8),Q(1)))]
        leaves=0
        while boxes:
            tl,th,ul,uh,depth=boxes.pop()
            if excludes(b,tl,th,ul,uh):
                leaves+=1
                continue
            assert depth<32,(b,tl,th,ul,uh)
            if th-tl>=uh-ul:
                mid=(tl+th)/2
                boxes.extend(((tl,mid,ul,uh,depth+1),(mid,th,ul,uh,depth+1)))
            else:
                mid=(ul+uh)/2
                boxes.extend(((tl,th,ul,mid,depth+1),(tl,th,mid,uh,depth+1)))
        print('winding',b,'excluded by',leaves,'outward-rational boxes')


def algebra():
    b,w,P,r,q,s,l,W,c=sp.symbols('b w P r q s l W c')
    d=s+l;g=s/(l+W)
    roots=(P*(b+w)-b-c,r-g+b*w+(1+g)*w*c,q-1-g-(b-g*w)*c)
    L=(d*w-b*W)*roots[0]+l*roots[1]+W*roots[2]
    assert sp.cancel(L-(d*w-b*W)*P*(b+w)-l*r-W*q-W*(b*b-1)+s*(1+b*w))==0
    M=(d*w-b*W)**2*P/d+l*r+W*q
    F=d*P*((b+w)**2-b*b*(1+W/d)**2)-2*s*(1+b*w)+l*r+W*q+2*W*(b*b-1)
    assert sp.cancel(2*L-M-F)==0
    assert Q(22*22,2*(22+2))>((1+2*Q(128,49))/2)**2
    assert Q(16,9)*Q(9,10)**2-1>Q(2,5)


def native():
    from flint import arb
    from general_index_form import mixed
    from general_rod_search import Diagram,complement
    from general_rod_system import Axis,GeneralRodSystem,verify_signed
    from ring_exterior_duality import check_arb
    from ring_family import balanced_ring,two_spin_control
    from ring_gauge_interval import certify

    for model in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(model)
        assert not any(model.balance()) and len(model.axis_corners())==1
    b=2;diag=Diagram('higher winding triple energy',((1,0),(b,1)),((b,1),))
    seed=[.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721]
    for ratio in ('-.01999','-.02001'):
        data,box=certify(diag,dict(h='0.99967146',parameters=[1,1,1,'0.01',ratio,*seed]))
        j1,w2=box[:2];j2=j1*arb(ratio)*100; s,l,h,e=data['lengths'][0]
        w1=(1-h-w2*j2)/j1
        axes=[Axis(v,complement(v),length,box[2+2*i],box[3+2*i])
              for i,(v,length) in enumerate(zip((*diag.left,*diag.right),(s,l,e)))]
        model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
        _,_,d,Y,Z=model.z;W=Z-d;w=-axes[0].f1/s;g=s/(l+W)
        res=data['residues'][0];P,r,q=2*res[1],2*res[3],-2*res[-2]
        c=-mixed(model,1,4,Z,4)
        R=(P*(b+w)-b-c,r-g+b*w+(1+g)*w*c,q-1-g-(b-g*w)*c)
        Qd=arb(0)
        for i,dist,val,pivot in zip((0,1,4),(d,l,W),R,(P,r,q)):
            x=model.z[i]
            quad=(1 if i!=4 else -1)*(mixed(model,2,2,x,i)-2*mixed(model,2,4,x,i)+mixed(model,4,4,x,i))
            check_arb(quad-val**2/pivot)
            Qd+=dist*quad
        L=(d*w-b*W)*R[0]+l*R[1]+W*R[2]
        check_arb(L-((d*w-b*W)*P*(b+w)+l*r+W*q+W*(b*b-1)-s*(1+b*w)))
        check_arb(Qd-2*h*res[7]-2*res[6]*(b*j1+j2)**2/h)
        assert Qd*((d*w-b*W)**2*P/d+l*r+W*q)-L**2>0


if __name__=='__main__':
    algebra()
    finite_ranges()
    native()
