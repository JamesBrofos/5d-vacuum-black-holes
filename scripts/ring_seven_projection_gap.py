"""The normalized horizon time mass gap on the seven-rod winding-two diagram."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt


EPS = F(1, 32)
RMAX = 1 + EPS


def sqrt_upper(value):
    scale = 100_000
    scaled = value * scale**2
    return F(1 + isqrt(scaled.numerator // scaled.denominator), scale)


def exclude(box):
    (x,X),(z,Z),(r,R),(k,K),(alpha,Alpha) = box
    beta = 1-3*X/5
    eta = R*K/(z*(1-4*EPS)**2)
    g = (1-Z*Z)/(Z*(2-Z))
    length = max((1-Z*Z)**2,2*g-1-g*X)
    a = length*(1-eta)/(1-length*eta) if eta<1 else 0
    m_from_turn = 2-z+4*EPS-a*(2-z+4*EPS-(1-z)*R)
    mass = RMAX/14+sqrt_upper(3+5*EPS+2*EPS**2+(Alpha*RMAX)**2+RMAX**2/7+(RMAX/14)**2)
    m = min(m_from_turn,(mass-r*z-k)/beta)
    if m<=0 or m*(K+EPS**2)<max(0,r-1,1-R)**2:
        return 'turn, spin and mass'
    f = 1-EPS
    total = f*alpha+r*z+k+m*beta
    den = m*alpha*(1+x)+f*beta
    if m*(1-x*x)*den <= total*(beta*x*den+f*alpha**2*beta**2*(1+x)):
        return 'outer pressure'
    return None


def certify():
    assert (1+7*EPS)**3*(1-EPS) > (1+4*EPS)**4
    assert (F(19,10)-EPS)**2 > (1+7*EPS)**2+(1+4*EPS)**2
    box = ((F(0),F(1,2)),(F(1,2),F(1)),(F(0),F(29,10)),
           (F(0),1+7*EPS),(F(1),(3+8*EPS)/(1-EPS)))
    work = [(box,0)]
    counts = Counter()
    deepest = 0
    while work:
        item,depth = work.pop()
        reason = exclude(item)
        if reason:
            counts[reason] += 1
            deepest = max(deepest,depth)
            continue
        assert depth<42, item
        i = max(range(5),key=lambda j:(item[j][1]-item[j][0])*(5,7,2,4,3)[j])
        low,high = item[i]
        mid = (low+high)/2
        for side in ((low,mid),(mid,high)):
            work.append((item[:i]+(side,)+item[i+1:],depth+1))
    assert counts == {'outer pressure':12264,'turn, spin and mass':527} and deepest==37
    print('Exact rational exclusions',counts,'maximum depth',deepest)


def mixed_checks(g):
    from general_index_form import mixed_rows
    from ring_exterior_duality import check_arb
    A,B,D = g.left_axes
    assert (A.direction,B.direction,D.direction)==((1,0),(1,1),(2,1))
    s,t,d,Y,Z = g.z[1:]; h=Y-d
    sigma,j2 = g.spins
    tl = (0,g.rods[0].inverse[0])
    aa = (1,g.rods[1].inverse[2])
    bb = (2,g.rods[2].inverse[2])
    ll = (0,g.rods[0].inverse[2])
    res = g.endpoint_residues()
    p,r,r1,q = -2*res[0],-2*res[2],-2*res[4],2*res[-1]
    z=A.f1/s; b=-g.rods[0].upper[0]; alpha=-g.rods[-1].lower[0]
    rho=(Y-s)*r*(A.f0+b*z)/sigma
    m=Y*p*b/sigma; w=1-z; delta=2+j2/sigma
    a=1-s/t; ad=1-s/d
    ea,eb,el=[-h*mixed_rows(g,tl,row,d,3)/sigma for row in (aa,bb,ll)]
    K=(Y-t)*mixed_rows(g,tl,bb,t,2)/sigma
    y=mixed_rows(g,aa,bb,t,2)/mixed_rows(g,bb,bb,t,2)
    check_arb(K-(1-delta+eb))
    check_arb(K*y-(rho+ea-1))
    check_arb(el-ad*eb+(ad+(1-ad)*z)*ea)
    check_arb(m-(1-a)*(2-z-delta)-a*w*rho-(ad-a)*(eb-w*ea))
    left=[(Y-node)*weight for node,weight in g.time_measure('right')]
    right=[(node-d)*weight for node,weight in g.time_measure('left')]
    k=left[2]/sigma
    R=(Z-d)*q*alpha/sigma
    check_arb(K**2*sigma-k*(Y-t)*r1)
    check_arb(right[-1]-sigma*R*alpha)
    check_arb(left[0]-sigma*m*b)
    check_arb(sigma**2*((delta-2)**2-1)-
              sum((1+d-u)*v for u,v in zip(g.z[:4],left))+
              sum((1+u-Y)*v for (u,_),v in zip(g.time_measure('left'),right)))
    print('Native signed affine identity and horizon errors at delta',delta)


def positive_control():
    import json
    from decimal import Decimal
    from flint import arb
    from general_rod_search import Diagram,ROOT,complement
    from general_rod_system import Axis,GeneralRodSystem
    from ring_gauge_interval import certify
    entry=json.loads((ROOT/'data'/'ring-split-winding-three.json').read_text())['runs']['2,-1,0']
    row=dict(entry['best']['interior'])
    raw=list(map(str,row['parameters']))
    raw[5]=str(-Decimal('1.9999')*Decimal(raw[4]))
    row['parameters']=raw
    left,right=tuple(map(tuple,entry['left'])),tuple(map(tuple,entry['right']))
    data,box=certify(Diagram('seven gap positive spin control',left,right),row)
    ell=data['lengths'][0]; sigma,omega2,*jumps=box
    ratio=arb(raw[5])/arb(raw[4])
    axes=[Axis(v,complement(v),ell[i if i<3 else i+1],*jumps[2*i:2*i+2])
          for i,v in enumerate(left+right)]
    return GeneralRodSystem(axes[:3],axes[3:],(sigma,ratio*sigma),((1-ell[3])/sigma-ratio*omega2,omega2))


if __name__=='__main__':
    certify()
    from ring_split_horizon_time_projection import control
    for key in ('2,-1,-1','2,-1,0'):
        mixed_checks(control('three',key))
    mixed_checks(positive_control())
    import sympy as sp
    from general_rod_system import verify_signed
    from ring_family import balanced_ring,two_spin_control
    for g in (balanced_ring(sp.Rational(1,2),sp.Rational(25,12)),two_spin_control()):
        verify_signed(g)
        assert not any(g.balance()) and len(g.axis_corners())==1
