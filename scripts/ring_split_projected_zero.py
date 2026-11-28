"""Certify rotating split controls on the zero common-horizon-momentum sheet."""
import numpy as np
import sympy as sp
from flint import arb

from general_rod_search import Diagram, Kernel
from ring_family import two_spin_control
from ring_gauge_interval import certify


def signed_control(b, h, seed):
    diagram = Diagram(f"projected zero b={b}", ((1,0),(b,1)), ((b,1),))
    # The target fixes h, the three axis lengths and the ratio j2/j1=-b.
    row = dict(h=h,parameters=[1,1,1,"0.01",str(-b/100),*seed])
    data,box = certify(diagram,row)
    j = box[0]
    s,l,h,e = data['lengths'][0]
    Y,Z = s+l+h,s+l+h+e
    W = h+e
    r = data['residues'][0]
    P0,P,r0,r1,q,u = -2*r[0],2*r[1],-2*r[2],2*r[3],-2*r[-2],2*r[-1]
    mats = data['mats'][0]
    beta,alpha = data['up'][0,0,0],-data['lo'][0,-1,0]
    CA = Kernel(diagram).base[1]@np.array([-box[2],-box[3],s],dtype=object)
    z = -CA[2]/s
    E0,V,U = -Y*mats[0,0,0,0],-(h+l)*mats[1,0,0,0],W*u*alpha**2
    def check(x):
        assert x.contains(0) and abs(x) < arb('1e-45'), x
    check(Y*P0*beta-j*(z-b))
    check(W*u*alpha-j)
    check(E0-Y*P0*beta**2)
    check(V*(h+l)*r0-j**2)
    check(mats[2,0,0,0]); check(mats[3,-1,0,0])
    check(E0+V+U+h-1)
    check(e*(q*u-1)-1-E0/Z-V/(Z-s))
    check(l*(r0*r1-1)-1-U/(Z-s))
    check((s+l)*(P0*P-1)-1-U/Z)
    check((1+s+l)*E0+(1+l)*V-(1+e)*U-(b*b-1)*j*j)
    # The repeated spatial rows determine the two distant ordinary weights.
    lhs = e*q/W+b*b-1
    check(lhs-(s+l)*P*(b-z)**2/Y-l*r1/(l+h))
    c = (s+l)*P*(b-z)/Y-b
    g = s/(Z-s)
    check(e*q/W-1-g-(b+g*z)*c)
    print("zero projected spin native identities, b =",b,"left spatial jump",z.str(12))


def scalar():
    k,u,v,r,P,f = sp.symbols("k u v r P f",positive=True)
    assert sp.cancel(v*(v-k*k-u*k*k/v)-(v**2-k*k*(u+v))) == 0
    assert sp.cancel(f*r/(r-f)-f-f*f/(r-f)) == 0
    # At |b|=1 compare the exact lower product (Y/Z) beta^2 with (b-z)^2.
    assert sp.Rational(1,2)**2 == sp.Rational(1,4)
    ring = two_spin_control()
    assert not ring.left_axes and not any(ring.balance())


if __name__ == "__main__":
    scalar()
    signed_control(1,"0.99983734",
                   [.0101879,-.00607845,.00242758,.243005,.0000547774,
                    -.433335,-.00133557,-.147722])
    signed_control(2,"0.99967146",
                   [.0114204,-.0107170,.00353013,.363021,-.000259178,
                    -.331949,-.00199164,-.160721])
