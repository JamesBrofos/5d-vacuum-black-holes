"""Silent time poles, their interlacing, and complete cancellation-sheet inversion."""
from math import prod

import sympy as sp
from flint import arb, arb_mat

from general_rod_system import Axis, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_one_spin_terminal_jump import L, R, generated_time_data
from ring_split_horizon_time_projection import control


def exact_silent():
    y = sp.Symbol('y')
    Q = sp.Rational
    for sides in (3,5):
        rods = [Axis(L,R,Q(1)) if i%2 == 0 else Axis(R,L,Q(1)) for i in range(sides)]
        g = generated_time_data(rods,Q(1))
        verify_signed(g)
        G = sp.factor(g.pressure(y,'right')*g.pressure(y,'left')-1)
        actual = [x for x,b in g.time_measure('left') if b==0 and x>g.z[g.horizon]]
        assert actual == list(g.z[3::2])
        assert sp.Poly(sp.fraction(G)[0],y).monic().as_expr() == sp.expand(prod(y-x for x in actual))
        F = sp.Matrix(g.adapted(0,y)).applyfunc(sp.cancel)
        for x in actual:
            res = ((y-x)*F).applyfunc(lambda a:sp.cancel(a).subs(y,x))
            assert res.rank()==1 and res[0,:]==sp.zeros(1,3)
    for g in [balanced_ring(Q(1,2),Q(25,12)),*(two_spin_control(i,j) for i in (-1,1) for j in (-1,1))]:
        verify_signed(g)
        assert len(g.axis_corners())==1 and not any(g.balance())


def complete(g):
    j1,j2=g.spins
    b=g.right_axes[0].direction[0]
    assert b>=2 and (b*j1+j2).contains(0) and abs(b*j1+j2)<arb('1e-45')
    d,Y,Z=g.z[-3:]
    left=g.time_measure('right')[:-1]
    aY=g.time_measure('right')[-1][1]
    right=g.time_measure('left')
    assert aY.contains(0) and right[0][1].contains(0)
    assert all(a>0 for _,a in left) and right[1][1]>0
    P=[*((x,-a) for x,a in left),(Y,1+sum(a for x,a in left))]
    S=[(Z,right[1][1]),(d,-1-right[1][1])]
    def value(terms,x):
        return 1+sum(a/(x-pole) for pole,a in terms)
    def G(x):
        return value(P,x)*value(S,x)-1
    def enclose(a,b):
        assert G(a)*G(b)<0
        positive=G(a)>0
        for _ in range(155):
            mid=((a+b)/2).mid()
            z=G(mid)
            if z.contains(0): break
            if (z>0)==positive: a=mid
            else: b=mid
        return a.union(b)
    xs=[x for x,a in left]
    roots=[]
    for a,bp in zip(xs,xs[1:]):
        roots.append(enclose((a+(bp-a)/2**45).mid(),(bp-(bp-a)/2**45).mid()))
    hi=Z+1
    while G(hi)>0: hi=Z+2*(hi-Z)
    roots.append(enclose((Z+arb(2)**(-55)).mid(),hi.mid()))
    dl=lambda x:(x-Y)*prod(x-k for k in xs)
    rhs=[]
    for root in roots:
        native=g.adapted(0,root)[0,2]
        signed=1 if native>0 else -1
        assert not native.contains(0)
        r=-j1/((root-d)*(root-Z))
        rhs.append(dl(root)*signed*abs(r)/value(S,root).sqrt())
    n=len(roots)
    coeff=arb_mat([[a**k for k in range(n)] for a in roots]).solve(arb_mat([[a] for a in rhs]))
    def check(x):
        assert x.contains(0) and abs(x)<arb('1e-25'),x
    check(coeff[n-1,0]-j2)
    # Fix the constant right exterior spatial potential by canceling the 1/y
    # term in the off-diagonal left exterior spatial entry.
    series=lambda terms:[arb(1),*(sum(a*pole**i for pole,a in terms) for i in range(4))]
    ps,ss=series(P),series(S)
    G3=j1*j1-j2*j2
    G4=sum(ps[k]*ss[4-k] for k in range(5))
    u3=coeff[n-2,0]+(Y+sum(xs))*j2
    a2=-(G4-G3*(d+Z))/j1+b*(u3-Z*j2)
    A2=(2*j2*u3-j2*j2-2*j1*j1*(d+Z)+G4)/G3
    potential=(-j1*(d+Z)-a2-j1*A2)/j2
    check(potential-g.rods[-1].lower[1])
    for x in (arb(-1)/3,(Y+d)/2,Z+2):
        p,s=value(P,x),value(S,x)
        u=sum(coeff[k,0]*x**k for k in range(n))/dl(x)
        r=-j1/((x-d)*(x-Z))
        v=r*(potential+b*(x-Z))
        a=(p*s-1+u*v)/r
        A=(s*u*u-r*r)/(p*s-1)
        c=(s*a*u-r*v)/(p*s-1)
        B=(s*a*a-v*v)/(p*s-1)
        F=g.adapted(0,x)
        for row,actual in zip([[p,a,u],[a,B,c],[u,c,A]],F):
            for inferred,entry in zip(row,actual): check(inferred-entry)


if __name__=='__main__':
    exact_silent()
    for name in ('2,-1,0','2,1,0'):
        complete(control('three',name))
    print('Two exact signed silent examples and two complete native cancellation inversions passed.')
