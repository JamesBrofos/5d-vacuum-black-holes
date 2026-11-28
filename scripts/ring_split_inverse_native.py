"""Enumerate native six-rod candidates in the nonzero projected-spin chart."""
from itertools import product

import sympy as sp
from flint import arb

from general_rod_search import Diagram
from ring_gauge_continuation import GaugeContinuation
from ring_gauge_interval import certify


def roots(x):
    """Real signs for exact algebraic or sign-separated Arb data."""
    if x < 0:
        return ()
    if x == 0:
        return (0,)
    if not x > 0:
        raise ArithmeticError("The square's sign is unresolved at the supplied precision.")
    a=x.sqrt() if isinstance(x,arb) else sp.sqrt(x)
    return a,-a


def candidates(lengths,magnitudes,b,balanced=True):
    """Lengths (s,l,h,e), outgoing/incoming pairs, and first right direction (b,1)."""
    s,l,h,e=lengths
    P0,P,r0,r,q,uR=magnitudes
    if not isinstance(s,arb):
        s,l,h,e=map(sp.sympify,lengths)
        P0,P,r0,r,q,uR=map(sp.sympify,magnitudes)
    d,Y,W,Z=s+l,s+l+h,e+h,s+l+h+e
    a=d*(P0*P-1)-1
    f=l*(r0*r-1)-1
    det=-s*e/(Y*Z*(l+h)*(Z-s))
    B=(a/(Z-s)-f/Z)/det
    U=(f/Y-a/(l+h))/det
    if B<=0 or U<=0:
        return
    H=1+U/W
    N2=B*(B+h*H)
    rest=1-h-U-B
    v0=Z*(Z-s)*(e*(q*uR-1)-1-rest/Z)/s
    x0=h*(1+(rest-v0)/Y+v0/(l+h))
    coeff=e*l*d/(W*(l+h)*Y)
    right=N2*(P0/P)*(r0/r)*(q/uR)
    X=2*right/(x0+roots(x0*x0+4*coeff*right)[0])
    V=v0-d*(Z-s)/(s*W)*X
    E0=rest-v0+l*Z/(s*W)*X
    if V<0 or E0<0:
        return
    alpha=roots(U/(W*uR))[0]
    F=1-1/P-uR/H
    c=e*l*H/((Z-s)*(B+h*H))
    constant=e*B*(1-alpha**2-W*(1-1/(q*uR))
                   +alpha**2*(d/(Z*P)+l*F/(Z-s)))
    center=B/(H*alpha*(1+c))
    radius2=(constant-(B/H)**2*c/(1+c))/(alpha**2*(1+c))
    for du in roots(radius2):
        t=center+du
        j1=t+W*uR*alpha+B*uR*alpha/H
        j2sq=j1*j1+(1+d)*E0+(1+l)*V+X-(1+e)*U-B
        zs=roots(r*(F-H*t*t/N2))
        for j2,z,beta,tau in product(roots(j2sq),zs,roots(E0/(Y*P0)),roots(V/((l+h)*r0))):
            if balanced and b*j1*j2>=0:
                continue
            J=b*j1+j2
            if J==0 or z==0:
                continue
            if isinstance(J,arb) and J.contains(0):
                raise ArithmeticError("The projected spin is unresolved at the supplied precision.")
            fA=tau+beta*z
            fD=(E0+V+X-beta*j2-fA*j1)/J
            fE=(U+B-alpha*j1)/J
            posD=l*((l+h)*r0*tau-j1)/J
            posE=e*(W*uR*alpha-j1)/J
            w1=alpha+fA+b*(fD+fE)
            w2=beta+fD+fE
            yield (j1,j2,w1,w2,fA,s*z,fD,posD,fE,posE)


def control(b,ratio,target,seed):
    diagram=Diagram("inverse native",((1,0),(b,1)),((b,1),))
    row=dict(h=target,parameters=[1,1,1,"0.01",format(ratio/100,".12g"),*seed])
    data,box=certify(diagram,row)
    r=data['residues'][0]
    magnitudes=(-2*r[0],2*r[1],-2*r[2],2*r[3],-2*r[-2],2*r[-1])
    lens=data['lengths'][0]
    s,l,h,e=lens
    assert -data['lo'][0,-1,0]>0
    j1=box[0];j2=arb(str(ratio))*j1
    original=(j1,j2,(1-h-box[1]*j2)/j1,box[1],*box[2:])
    guard=GaugeContinuation(diagram)
    count=matches=0
    for candidate in candidates(lens,magnitudes,b,balanced=False):
        j1,j2,w1,w2,*jumps=candidate
        mass=1-h-w1*j1-w2*j2
        assert mass.contains(0) and abs(mass)<arb("1e-32")
        # Use the same native discovery guard on every real candidate replay.
        guard.evaluate([j1,w2,*jumps],([s,l,e],h,j2/j1))
        differences=[a-b for a,b in zip(candidate,original)]
        if all(t.contains(0) and abs(t)<arb("1e-30") for t in differences):
            matches+=1
        count+=1
    assert matches==1,(count,matches)
    print("Full calibrated reconstruction",b,count,"real sign branches,",matches,"original point.")


if __name__=="__main__":
    control(1,-.999,"0.99983734",
            [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    control(2,-1.999,"0.99967146",
            [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
