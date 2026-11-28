"""Third time coefficient of the collected native exterior transfer."""
import json

import sympy as sp
from flint import arb

from five_rod_system import product
from general_balanced_corner_controls import alternating
from general_rod_search import Diagram, ROOT
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import balanced_ring, two_spin_control
from ring_gauge_interval import certify


def validate(A,B,left,right,spins,compare):
    j1,j2 = spins
    L = sum((B-x)*t for x,t in left)
    R = sum((x-A)*t for x,t in right)
    S_L = L*L+sum((B-x)**2*t for x,t in left)-j2*j2
    S_R = R*R+sum((x-A)**2*t for x,t in right)-j1*j1
    compare(S_L-S_R)
    compare(sum((1+x-B)*(x-A)*t for x,t in right)-j1*j1
           -sum((1+A-x)*(B-x)*t for x,t in left)+j2*j2)
    return S_L


def exact(model):
    verify_signed(model)
    H = model.horizon
    A,B = model.z[H-1:H+1]
    left = model.time_measure("right")
    right = model.time_measure("left")
    j1,j2 = model.spins
    def check(value):
        assert sp.cancel(value) == 0, value
    common = validate(A,B,left,right,(j1,j2),check)
    assert common >= 0
    t = sp.Symbol("t")
    zero = sp.S.Zero
    Q = sp.Matrix(product([model.transition(i,1/t) for i in range(len(model.z))])).applyfunc(sp.cancel)
    S = Q.inv().applyfunc(sp.cancel)
    for entry,degree,value in ((Q[1,0],1,-j1),(Q[2,0],2,j2),(S[1,0],2,-j1),(S[2,0],1,j2)):
        check(sp.limit(entry/t**degree,t,zero)-value)
    series = sp.series(Q[0,0]*S[0,0],t,zero,4).removeO().expand()
    check(series-1-t**3*(j1*j1-j2*j2))
    print(len(model.rods), "rods; common Cauchy difference", common)
    return common


def rotating_interval():
    records = json.loads((ROOT/'data/ring-scalar-smaller-side.json').read_text())['models']
    key,rec = next(iter(records.items()))
    model = Diagram(key,tuple(map(tuple,rec['left'])),tuple(map(tuple,rec['right'])))
    row = rec['last']
    data,box = certify(model,row,True)
    j = box[0]
    spins = j, j*arb(row['parameters'][4])/arb(row['parameters'][3])
    z = data['z'][0]
    H = len(model.left)+1
    mats = data['mats'][0]
    left = [(z[i],-mats[i,0,0,0]) for i in range(H)]
    right = [(z[i],mats[i,-1,0,0]) for i in range(H,len(z))]
    def check(val):
        assert val.contains(0) and abs(val) < arb("1e-35"), val
    common = validate(z[H-1],z[H],left,right,spins,check)
    assert common > 0
    print("two-spin six rods; positive common difference", common.str(16))


if __name__ == "__main__":
    q = sp.Rational
    w,v = q(1,3),q(-1,2)
    mp = GeneralRodSystem([],[],(w*(1-v*v)/(1-w*w*v*v),v*(1-w*w)/(1-w*w*v*v)),(w,v))
    assert exact(mp) == 0
    assert exact(balanced_ring(q(1,2),q(25,12))) == 0
    assert exact(two_spin_control()) == q(5,196)
    exact(alternating((q(3,4),),(q(1,3),q(7,15),q(119,120))))
    exact(GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5))],
                           [Axis((0,1),(1,0),q(1))],(q(1),q(0)),(q(4,5),q(0))))
    rotating_interval()
