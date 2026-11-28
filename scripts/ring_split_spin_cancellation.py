"""Full signed shifted-time and spin moments at both ends of split rod systems."""
import json

import sympy as sp
from flint import arb

from general_balanced_corner_controls import alternating
from general_rod_search import Diagram, ROOT
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_family import two_spin_control
from ring_gauge_interval import certify


def compare(x):
    if isinstance(x, arb):
        assert x.contains(0) and abs(x) < arb("1e-35"), x
    else:
        assert sp.cancel(x) == 0, x


def nonnegative(x):
    if isinstance(x, arb):
        assert x > 0 or (x.contains(0) and abs(x) < arb("1e-35")), x
    else:
        assert x >= 0, x


def check_side(nodes, H, residues, beta, spin, blocks, right, J):
    # Reflect coordinates and orient the right pole signs into the left convention.
    if right:
        x = [nodes[-1]-t for t in reversed(nodes)]
        blocks = list(reversed(blocks))
        r = [-t for t in reversed(residues)]
        H = len(nodes)-H
    else:
        x = nodes
        r = residues
    assert H > 1 and len(x) > H+1
    d, Y = x[H-1:H+1]
    h = Y-d
    P = -2*r[0]
    pressure = P*2*r[1]
    D_plus, H_plus = -2*r[2*H-2], 2*r[2*H]
    T_local = D_plus*H_plus
    T = T_local
    for i in range(H-1):
        T *= -r[2*i]/r[2*i+1]
    K = P*beta**2
    energy, angular, G, interior, remote, weighted = [0]*6
    for i, (t, mat) in enumerate(zip(x,blocks)):
        if i == H:
            continue
        sign = 1 if right else -1
        time, cross, axis = [sign*mat[a,b] for a,b in [(0,0),(0,2),(2,2)]]
        if i < H:
            energy += (Y-t)*time
            angular += (Y-t)*cross
            if i:
                interior += (Y-t)*time
                G += (Y/t-1)*(time-2*beta*cross+beta**2*axis)
        else:
            compare(time)
            compare(cross)
            remote += axis
            weighted += (1-Y/t)*axis
    compare(energy-Y*K-interior)
    compare(angular**2-spin**2)
    compare(G-(1-beta**2+beta**2*weighted-Y*(1-1/pressure)))
    nonnegative(1-T-remote)
    nonnegative(d*interior*G-(energy-beta*angular)**2)
    assert 1-beta**2*T-G > 0
    if J is not None:
        nonnegative((interior+h*(1+K)/2)**2-J**2/T_local)
    return G, remote


def rational_control(model):
    r = verify_signed(model)
    H = model.horizon
    if not model.left_axes or not model.right_axes:
        assert not any(model.balance())
        return
    vx = model.rods[H-1].inverse[2,1:]
    J = None if tuple(vx) != tuple(model.rods[H+1].inverse[2,1:]) else vx@model.spins
    values = []
    for right in (False, True):
        rod = -1 if right else 0
        beta = model.rods[rod].lower[0] if right else model.rods[rod].upper[0]
        rod %= len(model.rods)
        blocks = [model.adapted(rod,t,i) for i,t in enumerate(model.z)]
        values.append(check_side(model.z,H,r,beta,model.spins[0 if right else 1],blocks,right,J))
    print(len(model.rods), "rods; shifted budgets and remote sums", values)


def rotating_six():
    records = json.loads((ROOT/'data/ring-scalar-smaller-side.json').read_text())['models']
    key, rec = next(iter(records.items()))
    diagram = Diagram(key,tuple(map(tuple,rec['left'])),tuple(map(tuple,rec['right'])))
    row = rec['last']
    data, box = certify(diagram,row,True)
    spins = [box[0],box[0]*arb(row['parameters'][4])/arb(row['parameters'][3])]
    v = diagram.right[0]
    J = v[0]*spins[0]+v[1]*spins[1]
    for right in (False, True):
        rod = -1 if right else 0
        beta = data['lo' if right else 'up'][0,rod,0]
        nodes = data['z'][0]
        blocks = data['mats'][0,:len(nodes),rod]
        check_side(nodes,len(diagram.left)+1,data['residues'][0],beta,
                   spins[0 if right else 1],blocks,right,J)


def scalar():
    q = sp.Rational
    assert q(3,2)**2-1 == q(5,4) < 2
    K,C = sp.symbols('K C')
    assert sp.expand(2*K-C*(1+K)-(K-C)-K*(1-C)) == 0
    assert sp.expand((1-C)*(4*K-1-C)-4*K*(1-C)+(1-C**2)) == 0


if __name__ == "__main__":
    q = sp.Rational
    scalar()
    rational_control(alternating((q(3,4),),(q(1,3),q(7,15),q(119,120))))
    rational_control(alternating((q(2,5),q(5,7)),(q(1,8),)))
    rational_control(GeneralRodSystem([Axis((1,0),(0,1),q(9,25),q(1,5))],
                                     [Axis((0,1),(1,0),q(1))],(q(1),q(0)),(q(4,5),q(0))))
    rational_control(two_spin_control())
    rotating_six()
