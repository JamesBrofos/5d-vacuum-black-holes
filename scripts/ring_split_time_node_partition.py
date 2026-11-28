"""Isolate native time nodes and check the signed winding partition."""
import sympy as sp
from flint import arb,ctx

from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_family import two_spin_control
from ring_gauge_interval import certify
from ring_split_horizon_time_projection import control


def as_arb(x):
    if isinstance(x,sp.Rational):
        return arb(int(x.p))/int(x.q)
    return arb(x)


def enclosing_nodes(model):
    H=model.horizon
    d,Y=map(as_arb,model.z[H-1:H+1])
    left=[(as_arb(x),as_arb(a)) for x,a in model.time_measure('right')]
    right=[(as_arb(x),as_arb(b)) for x,b in model.time_measure('left')]
    assert all(a>0 for x,a in left+right)
    P=[*((x,-a) for x,a in left),(Y,1+sum(a for x,a in left))]
    S=[*((x,b) for x,b in right),(d,-1-sum(b for x,b in right))]
    def values(terms,y):
        return (1+sum(a/(y-x) for x,a in terms), -sum(a/(y-x)**2 for x,a in terms))
    def product(y):
        return values(P,y)[0]*values(S,y)[0]-1
    intervals=[]
    for i in range(len(model.z)-1):
        if i==H-1:
            continue
        a,b=map(as_arb,model.z[i:i+2])
        for k in range(2,160):
            lo,hi=a+(b-a)/2**k,b-(b-a)/2**k
            if product(lo)*product(hi)<0:
                intervals.append((lo.mid(),hi.mid()))
                break
        else:
            raise ArithmeticError('Finite time node was not bracketed.')
    j1,j2=map(as_arb,model.spins)
    if j1**2 < j2**2 or j1**2 > j2**2:
        side=1 if j1**2 < j2**2 else -1
        anchor=as_arb(model.z[-1 if side==1 else 0])
        for k in range(2,160):
            lo,hi=sorted([anchor+side*arb(2)**(-k),anchor+side*arb(2)**k])
            if product(lo)*product(hi)<0:
                intervals.append((lo.mid(),hi.mid()))
                break
        else:
            raise ArithmeticError('Exterior time node was not bracketed.')
    for a,b in intervals:
        sl=1 if product(a)>0 else -1
        assert sl*product(a)>0 and sl*product(b)<0
        for _ in range(170):
            mid=((a+b)/2).mid()
            gv=product(mid)
            if gv.contains(0):
                break
            if sl*gv>0:
                a=mid
            else:
                b=mid
        root=a.union(b)
        assert b-a<arb('1e-38') and product(root).contains(0)
        p,dp=values(P,root)
        s,ds=values(S,root)
        yield root,p,(root-d)**2*(root-Y)**2*(dp*s+p*ds)


def verify(model,equal=False):
    h=as_arb(model.h)
    H=model.horizon
    d,Y=map(as_arb,model.z[H-1:H+1])
    j1,j2=map(as_arb,model.spins)
    v=model.rods[H-1].inverse[2,1:]
    J=v[0]*j1+v[1]*j2
    assert not J.contains(0)
    D=j1
    p=[1,0]
    w=[-j2,j1,0]
    signs=[]; weights=[]
    for y,pressure,fp in enclosing_nodes(model):
        native=model.adapted(H,y)
        row=[*p,-(y-d)*j1/h]
        g=-sum(row[i]*native[i,k]*w[k] for i in range(3) for k in range(3))
        term=h*g/(D*(d-y)*(Y-y)*fp)
        mag=abs(pressure-1)/(pressure.sqrt()*abs(fp))
        assert mag>0 and not term.contains(0)
        assert (abs(term)-mag).contains(0)
        signs.append(1 if term>0 else -1)
        weights.append(mag)
    lhs=sum(a*b for a,b in zip(signs,weights))
    if equal:
        # y^-4 coefficient of PS-1 determines the finite value at infinity of f.
        L=[(p,-a) for p,a in model.time_measure('right')]
        R=[(p,b) for p,b in model.time_measure('left')]
        L.append((Y, -sum(a for _,a in L)+1))
        R.append((d, -sum(b for _,b in R)-1))
        moments=lambda vals:[arb(1),*(sum(g*as_arb(x)**i for x,g in vals) for i in range(4))]
        l,r=moments(L),moments(R)
        f0=sum(l[i]*r[4-i] for i in range(5))
        target=(1 if j1*j2>0 else -1)/f0
    else:
        target=0
    assert (lhs-target).contains(0) and abs(lhs-target)<arb('1e-22')
    print('node signs',signs,'absolute weights',[a.str(9) for a in weights])


def equal_spin_control():
    raw=['0.01284401005091875780204','-0.01284401005091875780204',
         0,'-0.002853533967069456616343','0.003579419475407528606594',
         '0.3630054173784383713914','0.002201408242085094167710',
         '-0.3319698257718231470186','0.0006929722264237197360379',
         '-0.1607459343351096105855']
    diagram=Diagram('equal-spin split',((1,0),(2,1)),((2,1),))
    h=arb('0.99967146')
    _,box=certify(diagram,dict(h='0.99967146',parameters=[1,1,1,*raw]))
    j,w2,*jump=box
    axes=[Axis(v,complement(v),arb(1),*jump[2*i:2*i+2])
          for i,v in enumerate((*diagram.left,*diagram.right))]
    return GeneralRodSystem(axes[:2],axes[2:],(j,-j),((1-h)/j+w2,w2))


if __name__=='__main__':
    ctx.prec=512
    for i,j in [(1,1),(-1,1),(1,-1),(-1,-1)]:
        m=two_spin_control(i,j)
        axes=[Axis(ax.direction,ax.complement,as_arb(ax.length),as_arb(ax.f0),as_arb(ax.f1))
              for ax in m.right_axes]
        verify(GeneralRodSystem([],axes,tuple(map(as_arb,m.spins)),tuple(map(as_arb,m.velocities))))
    verify(control('two','1,-1,1'))
    verify(equal_spin_control(),True)
