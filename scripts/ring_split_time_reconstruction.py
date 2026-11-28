"""Inverse time mass and spin equations on signed six-rod controls."""
from flint import arb
import numpy as np
import sympy as sp

from general_rod_search import Diagram,Kernel
from ring_gauge_interval import certify
from ring_family import two_spin_control


def check_spectrum(b,ratio,target,seed):
    diagram=Diagram("six inverse time",((1,0),(b,1)),((b,1),))
    row=dict(h=target,parameters=[1,1,1,"0.01",format(ratio/100,".12g"),*seed])
    data,box=certify(diagram,row)
    j1=box[0];j2=arb(str(ratio))*j1
    assert not ((b+arb(str(ratio)))*j1).contains(0)
    s,l,h,e=data['lengths'][0]
    d,Y,W,Z=s+l,s+l+h,e+h,s+l+h+e
    r=data['residues'][0]
    P0,P,r0,R,q,ur=-2*r[0],2*r[1],-2*r[2],2*r[3],-2*r[-2],2*r[-1]
    first=d*(P0*P-1)-1
    second=l*(r0*R-1)-1
    determinant=-s*e/(Y*Z*(l+h)*(Z-s))
    B=(first/(Z-s)-second/Z)/determinant
    U=(second/Y-first/(l+h))/determinant
    A=1+U/W
    N2=B*(B+h*A)
    M=1-h-U-B
    v0=Z*(Z-s)*(e*(q*ur-1)-1-M/Z)/s
    const=h*(1+(M-v0)/Y+v0/(l+h))
    slope=e*l*d/(W*(l+h)*Y)
    expo=N2*(P0/P)*(r0/R)*(q/ur)
    X=2*expo/(const+(const**2+4*slope*expo).sqrt())
    V=v0-d*(Z-s)/(s*W)*X
    E0=M-v0+l*Z/(s*W)*X
    left=data['mats'][0,:,0,0,0];right=data['mats'][0,:,-1,0,0]
    def check(t):
        assert t.contains(0) and abs(t)<arb("1e-36"),t
    for t in (E0+Y*left[0],V+(l+h)*left[1],X+h*left[2],
              B-h*right[3],U-W*right[4]):
        check(t)
    alpha=-data['lo'][0,-1,0]
    F=1-1/P-ur/A
    u=j1-W*ur*alpha-B*ur*alpha/A
    ca=Kernel(diagram).base[1]@np.array([-box[2],-box[3],s],dtype=object)
    z=-ca[2]/s
    check(z*z/R-F+A*u*u/N2)
    C=e*B*alpha*alpha*l*A/((Z-s)*N2)
    RHS=e*B*(1-alpha*alpha-W*(1-1/(q*ur))+alpha*alpha*(d/(Z*P)+l*F/(Z-s)))
    check((B/A-alpha*u)*(B/A-alpha*u)+C*u*u-RHS)
    check(j2*j2-j1*j1-(1+d)*E0-(1+l)*V-X+(1+e)*U+B)
    print("reconstructed", [x.str(11) for x in (E0,V,X,B,U)], "nonzero projected spin")


def symbolic():
    s,l,h,e=sp.symbols("s l h e",positive=True)
    d,Y,W,Z=l+s,l+s+h,e+h,l+s+h+e
    assert sp.cancel(1/(Y*(Z-s))-1/(Z*(l+h))+s*e/(Y*Z*(l+h)*(Z-s)))==0
    assert sp.cancel(1+h*(l*Z/(s*W*Y)-d*(Z-s)/(s*W*(l+h)))-e*l*d/(W*(l+h)*Y))==0
    ring=two_spin_control()
    assert not ring.left_axes and not any(ring.balance())


if __name__=="__main__":
    symbolic()
    check_spectrum(1,-.999,"0.99983734",
                   [.0101879,-.00607845,.00242758,.243005,.0000547774,
                    -.433335,-.00133557,-.147722])
    check_spectrum(2,-1.999,"0.99967146",
                   [.0114204,-.0107170,.00353013,.363021,-.000259178,
                    -.331949,-.00199164,-.160721])
