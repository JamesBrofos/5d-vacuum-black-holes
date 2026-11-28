"""Third mixed-time coefficient and the interior ordinary pole in the six-rod split."""
import json

import sympy as sp
from flint import arb

from general_rod_search import Diagram,ROOT
from ring_gauge_interval import certify


def symbolic():
    b,a = sp.symbols('b a')
    s,l,h,y,z,f,j,k,t = sp.symbols('s l h y z f j k t', nonzero=True)
    for a,b in ((0,b),(a,0)):
        d,Y = s+l,s+l+h
        A,D = sp.Matrix([[1,a]]),sp.Matrix([[b,1]])
        CA,CD = sp.Matrix([s+a*s*z,-s*z]),sp.Matrix([-f,l+b*f])
        L,c = sp.Matrix([[0,1]]),sp.Matrix([-j,-k])
        J = b*j+k
        mixed = -(L*(sp.eye(2)+CA*A/(y-s))*(sp.eye(2)+CD*D/(y-d))*c)[0]/(y*(y-Y))
        residue = sp.cancel(((y-s)*mixed)).subs(y,s)
        assert sp.cancel(residue-z*(j+a*k+(f-a*l)*J/l)/(l+h)) == 0
        cubic = sp.series(mixed.subs(y,1/t),t,0,4).removeO().expand().coeff(t,3)
        assert sp.cancel(cubic-Y*k+s*z*(j+a*k)-(l+b*f)*J) == 0


def rotating_check():
    records = json.loads((ROOT/'data/ring-scalar-smaller-side.json').read_text())['models']
    key,rec = next(iter(records.items()))
    diagram = Diagram(key,tuple(map(tuple,rec['left'])),tuple(map(tuple,rec['right'])))
    row = rec['last']
    data,box = certify(diagram,row,True)
    # Its first left canonical complement is R in the search charts when a=1.
    # Re-express the physical column along L to obtain z in the complementary L gauge.
    from general_rod_search import Kernel
    kernel = Kernel(diagram)
    j1 = box[0]
    j2 = j1*arb(row['parameters'][4])/arb(row['parameters'][3])
    a,b = diagram.left[0][1],diagram.left[1][0]
    J = b*j1+j2
    s,l,h,_ = data['lengths'][0]
    _,_,_,Y,_ = data['z'][0]
    # Read the physical columns independently of the search chart's complement.
    import numpy as np
    jumps = list(box[2:])
    matrices = kernel.base[1:3]
    CA = matrices[0]@np.array([-jumps[0],-jumps[1],s],dtype=object)
    CD = matrices[1]@np.array([-jumps[2],-jumps[3],l],dtype=object)
    z = -CA[2]/s
    f = -CD[1]
    mats = data['mats'][0,:,0]
    def check(value):
        assert value.contains(0) and abs(value) < arb('1e-35'), value
    check(mats[1,0,2]-z*(j1+a*j2+(f-a*l)*J/l)/(l+h))
    moment = sum(t*(Y-t)*(-mats[i,0,2]) for i,t in enumerate(data['z'][0][:3]))
    check(moment+s*z*(j1+a*j2)-(l+b*f)*J)
    print("Certified rotating six-rod solution; ordinary and third mixed coefficients verified.")


if __name__ == "__main__":
    symbolic()
    rotating_check()
