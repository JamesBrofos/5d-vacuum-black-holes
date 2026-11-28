"""Two mixed exterior readings and the pressure comparison away from J=0."""
import json

import numpy as np
import sympy as sp
from flint import arb

from general_rod_search import Diagram, Kernel, ROOT
from ring_gauge_interval import certify
from ring_split_projected_zero import signed_control


def scalar():
    k,U,V,m,n = sp.symbols('k U V m n',positive=True)
    alpha2 = n**2/k**2
    # n^2 = k U, and hence alpha^2 = U/k.
    diff = U/k/m**2*(k**2*V + m**4/U)-((n/m)**2*V+U*(m/n)**2)
    assert sp.cancel(diff.subs(n,sp.sqrt(k*U))) == 0
    q = sp.Rational
    assert q(2,15)*(1+sp.sqrt(q(15,17)))>q(1,4)
    assert 3*(1+sp.sqrt(q(2,105))) < q(225,64)
    assert 1/(q(17,15)**2-1) == q(225,64)
    assert alpha2.subs(n,sp.sqrt(k*U)) == U/k


def rotating():
    # Reflect the signed diagonal-winding continuation to bring the doubleton left.
    records=json.loads((ROOT/'data/ring-gauge-continuation.json').read_text())['models']
    rec=records['5-split3-a1']
    diagram=Diagram('diagonal winding',tuple(map(tuple,rec['left'])),tuple(map(tuple,rec['right'])))
    row=rec['best']['closest']
    data,box=certify(diagram,row)
    # In the reflected spatial coordinates the old right exterior is the new L.
    j1,j2=box[0]*arb(row['parameters'][4])/arb(row['parameters'][3]),box[0]
    J=j1+j2
    e,h,l,s=data['lengths'][0]
    d,Y=s+l,s+l+h
    # Reflected jumps and canonical frames follow by reversing each axis
    # (upper jumps become minus the old upper jumps) and swapping angular slots.
    # Read the effective mixed quantities directly using signed exterior amplitudes.
    P0=2*data['residues'][0,-1]
    r0=2*data['residues'][0,-3]
    beta=-data['lo'][0,-1,0]
    C=Kernel(diagram).base
    ecols=[C[i]@np.array([-box[2+2*n],-box[3+2*n],length],dtype=object)
           for i,n,length in ((1,0,e),(3,1,l),(4,2,s))]
    # Reversing the angular transfer replaces I+C v/(y-x) by its inverse,
    # which has the same spatial column after reversing y and swapping axes.
    z=-ecols[2][1]/s
    f=-ecols[1][2]
    ms=j1+f*J/l
    mats=data['mats'][0]
    V=(l+h)*mats[3,-1,0,0]
    def check(v):
        assert v.contains(0) and abs(v)<arb('1e-35'), v
    check(d*Y*P0*beta-s*J+(1-z)*(s*j1+l*ms))
    check(V*(l+h)*r0-ms**2)
    print("Two shifted readings at nonzero projected spin, reflected winding one verified.")


if __name__=="__main__":
    scalar()
    rotating()
    signed_control(2,"0.99967146",
                   [.0114204,-.0107170,.00353013,.363021,-.000259178,
                    -.331949,-.00199164,-.160721])
