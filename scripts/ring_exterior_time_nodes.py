"""Native exterior cofactors, simple time-product roots and linear spin interpolation."""
from math import prod
from decimal import Decimal

from flint import arb
import sympy as sp

from five_rod_system import product
from general_rod_search import Diagram, complement
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_gauge_interval import certify


def rational(model):
    verify_signed(model)
    y = sp.Symbol('y')
    P = sp.Matrix(product([model.transition(i,y) for i in range(len(model.z))]))
    S = P.inv().applyfunc(sp.cancel)
    left, right = (model.adapted(i,y) for i in (0,len(model.rods)-1))
    q,s,la,ra = left[0,0],right[0,0],left[0,2],-right[0,2]
    g=sp.cancel(q*s-1)
    assert not any(sp.cancel(t) for t in
                   (q*left[2,2]+right[2,2]-la**2,s*right[2,2]+left[2,2]-ra**2,
                    g-P[1,0]*S[1,0]+P[2,0]*S[2,0]))
    dl=prod(y-x for x in model.z[:model.horizon+1])
    dr=prod(y-x for x in model.z[model.horizon-1:])
    u,v,n=(sp.Poly(sp.cancel(t),y) for t in (dl*la,dr*ra,dl*dr*g))
    assert n.rem(sp.gcd(u,v)).is_zero
    assert g.subs(y,(model.z[model.horizon]+model.z[model.horizon-1])/2)>0


def rotating(b,ratio,target,seed,initial='0.01'):
    diagram=Diagram("split exterior time nodes",((1,0),(b,1)),((b,1),))
    row=dict(h=target,parameters=[1,1,1,initial,str(Decimal(initial)*Decimal(ratio)),*seed])
    data,box=certify(diagram,row)
    j1,w2=box[:2]
    h=arb(target)
    ratio=arb(ratio)
    j2=ratio*j1
    w1=(1-h-w2*j2)/j1
    ell=data['lengths'][0]
    axes=[Axis(v,complement(v),le,box[2+2*i],box[3+2*i])
          for i,(v,le) in enumerate(zip((*diagram.left,*diagram.right),(ell[0],ell[1],ell[3])))]
    model=GeneralRodSystem(axes[:2],axes[2:],(j1,j2),(w1,w2))
    nodes=[arb(0),*model.z[1:]]
    iH=model.horizon
    la,ra=(0,len(model.rods)-1)
    left=[model.adapted(la,x,i) for i,x in enumerate(nodes)]
    right=[model.adapted(ra,x,i) for i,x in enumerate(nodes)]
    weights=([-g[0,0] for g in left[:iH]],[g[0,0] for g in right[iH:]])
    assert all(w>0 for w in (*weights[0],*weights[1]))
    _,t,d,Y,Z=nodes
    W=Z-d;e=Z-Y
    beta,alpha=model.rods[0].upper[0],-model.rods[-1].lower[0]
    P=-left[0][2,2];q=right[-1][2,2]
    def check(v,eps='1e-34'):
        assert v.contains(0) and abs(v)<arb(eps),v
    def coeff(side,mat,y):
        return sum((matrix[mat]/(y-x) for x,matrix in zip(nodes,side)),arb(0))
    def qfun(y):
        return 1+1/(y-Y)+sum((Y-x)*w/((y-x)*(y-Y)) for x,w in zip(nodes,weights[0]))
    def sfun(y):
        return 1-1/(y-d)+sum((x-d)*w/((y-d)*(y-x)) for x,w in zip(nodes[iH:],weights[1]))
    def g(y):
        return qfun(y)*sfun(y)-1
    def dl(y):
        return prod(y-x for x in nodes[:iH+1])
    def dr(y):
        return prod(y-x for x in nodes[iH-1:])
    u0=t*d*Y*P*beta
    vz=e*W*q*alpha
    # The left quadratic's value at the interior pole is a native mixed residue.
    us=left[1][0,2]*t*(t-d)*(t-Y)
    u1=(us-u0-j2*t*t)/t
    def u(y):
        return u0+u1*y+j2*y*y
    def v(y):
        return vz+j1*(y-Z)
    for y in (arb(-1),arb(1)/7,(d+Y)/2,Z+1):
        f,r=model.adapted(la,y),model.adapted(ra,y)
        check(qfun(y)-f[0,0]); check(sfun(y)-r[0,0])
        check(qfun(y)*f[2,2]+r[2,2]-f[0,2]**2)
        check(sfun(y)*r[2,2]+f[2,2]-r[0,2]**2)
        check(f[0,2]*dl(y)-u(y)); check(-r[0,2]*dr(y)-v(y))
        check(coeff(left,(0,2),y)*dl(y)-u(y))
        check(-coeff(right,(0,2),y)*dr(y)-v(y))
    assert g((d+Y)/2)>0
    def sign(value):
        if value>0:
            return 1
        if value<0:
            return -1
        raise ArithmeticError("Unresolved sign in time-node bracket.")
    intervals=[(nodes[i],nodes[i+1]) for i in range(len(nodes)-1) if i!=iH-1]
    finite=[]
    for a,c in intervals:
        for k in range(2,155):
            low,high=a+(c-a)/2**k,c-(c-a)/2**k
            if sign(g(low))!=sign(g(high)):
                finite.append((low.mid(),high.mid()))
                break
        else:
            raise ArithmeticError("Failed to bracket an interior time node.")
    if ratio!=1 and ratio!=-1:
        anchor=arb(0) if abs(ratio)<1 else Z
        orientation=-1 if abs(ratio)<1 else 1
        for k in range(2,155):
            near,far=anchor+orientation*arb(2)**(-k),anchor+orientation*arb(2)**k
            if sign(g(near))!=sign(g(far)):
                finite.append((min(near,far).mid(),max(near,far).mid()))
                break
        else:
            raise ArithmeticError("Failed to bracket the exterior time node.")
    for a,c in finite:
        sg=sign(g(a))
        for _ in range(165):
            mid=((a+c)/2).mid()
            val=g(mid)
            if val.contains(0):
                break
            if sign(val)==sg:
                a=mid
            else:
                c=mid
        root=a.union(c)
        assert c-a<arb('1e-40')
        assert g(root).contains(0)
        residual=sfun(root)*u(root)**2*(root-Z)**2-v(root)**2*root**2*(root-t)**2
        check(residual,'1e-26')
    print('Positive time masses, native coefficients and exterior interpolation agree at',
          len(finite),'isolated roots, spin ratio',ratio.str(7))


if __name__=='__main__':
    q=sp.Rational
    for model in (balanced_ring(q(1,2),q(25,12)),two_spin_control()):
        rational(model)
    rotating(1,'-.999','0.99983734',
             [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    rotating(2,'-1.999','0.99967146',
             [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
    rotating(2,'-1','0.99967146',
             [0,'-0.002853533967069456616343','0.003579419475407528606594',
              '0.3630054173784383713914','0.002201408242085094167710',
              '-0.3319698257718231470186','0.0006929722264237197360379',
              '-0.1607459343351096105855'],initial='0.01284401005091875780204')
