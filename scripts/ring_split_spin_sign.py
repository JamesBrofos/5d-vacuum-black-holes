"""Check the signed left spin decomposition and the rational threshold."""
import sympy as sp
from flint import arb

from general_rod_search import Diagram
from ring_family import two_spin_control
from ring_gauge_interval import certify


def check(b,ratio,target,seed):
    d=Diagram("split sign",((1,0),(b,1)),((b,1),))
    data,box=certify(d,dict(h=target,parameters=[1,1,1,"0.01",format(ratio/100,".12g"),*seed]))
    s,l,h,e=data['lengths'][0];Y=s+l+h
    j=box[0];J=(arb(str(ratio))+b)*j
    u=-2*data['residues'][0,0];r=-2*data['residues'][0,2]
    beta=data['up'][0,0,0]
    z=box[3]/s;f=box[5]
    tau=(j+f*J/l)/((l+h)*r)
    residual=Y*u*beta-(l+h)*r*z*tau-h*data['mats'][0,2,0,0,2]-j*arb(str(ratio))
    assert residual.contains(0) and abs(residual)<arb('1e-40')


if __name__=="__main__":
    q=sp.Rational
    assert q(32,15)**2*q(2,15)==q(2048,3375)<1
    ring=two_spin_control()
    assert not ring.left_axes and not any(ring.balance())
    check(1,-.999,"0.99983734",
          [.0101879,-.00607845,.00242758,.243005,.0000547774,-.433335,-.00133557,-.147722])
    check(2,-1.999,"0.99967146",
          [.0114204,-.0107170,.00353013,.363021,-.000259178,-.331949,-.00199164,-.160721])
