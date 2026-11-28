"""Test the two horizon readings of the last angular kernel against the first axis."""
import json
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import numpy as np
import sympy as sp

from flint import arb
from general_index_form import mixed as matrix_pair, mixed_rows
from general_rod_system import Axis, GeneralRodSystem, verify_signed
from ring_exterior_duality import check_arb, check_sympy
from general_rod_search import Diagram, complement
from ring_gauge_interval import certify
from ring_gauge_continuation import unpack
from ring_family import two_spin_control
from ring_partial_interval import certified_returning_controls


def horizon_ellipse(model,check):
    h=model.h
    w,w2=model.velocities
    j2=model.spins[1]
    gamma=j2*model.rods[0].upper[0]
    U=h+gamma
    res=model.endpoint_residues()
    T=(-2*res[0])*(2*res[2])
    hm=-2*res[1]
    total=projection=0
    for node,x in enumerate(model.z):
        if node<2:
            continue
        s=x-h
        c2=-matrix_pair(model,0,0,x,node)
        cd=-matrix_pair(model,0,2,x,node)
        d2=-matrix_pair(model,2,2,x,node)
        total+=s*s*d2-2*s*(s+U)*cd+(s+U)**2*c2
        projection+=s*cd-(s+U)*c2
    check(projection-(h+j2*w2-U))
    check(total-projection**2-T*gamma*U*(1-w*w-hm))


def native(model, compare):
    def check(x):
        if isinstance(x, sp.Basic):
            check_sympy(x)
        else:
            compare(x)
    def mixed(*args):
        x = matrix_pair(*args)
        if compare is check_arb and isinstance(x,sp.Rational):
            return arb(int(x.p))/int(x.q)
        return x
    horizon_ellipse(model,check)
    k = len(model.right_axes)
    if k < 2:
        verify_signed(model)
        assert k == 1
        return
    n = len(model.z)
    ids = (n - 2, n - 1, n)
    Y, Z = model.z[-2:]
    h = model.h
    s, S, e = Y-h, Z-h, Z-Y
    D, E = model.right_axes[-2:]
    z, a = E.f1/e, D.direction[1]
    assert D.direction[0] == 1 and E.direction == (0,1)
    j2 = model.spins[1]
    w, w2 = model.velocities
    gamma = j2*model.rods[0].upper[0]
    alpha = -model.rods[-1].lower[0]
    delta = 1-alpha*w
    res = model.endpoint_residues()
    p,r,q,u = [sgn*x for sgn,x in zip((-2,2,-2,2),res[-4:])]
    m = -mixed(model,0,2,Z,n-1)
    t = mixed(model,2,ids[0],Y,n-2)/p
    old = [np.array([[mixed(model,i,j,x,k0) for j in ids] for i in ids],dtype=object)
           for k0,x in enumerate(model.z[:-2])]
    cross = [np.array([mixed(model,2,j,x,k0) for j in ids],dtype=object)
             for k0,x in enumerate(model.z[:-2])]
    deriv = np.array((1,-a,-1),dtype=object)
    def vector(x):
        return np.array((x-Y,e*z-a*(x-Y),Z-x),dtype=object)
    def phi(i,j):
        return sum(vector(i) @ g @ vector(j) for g in old)
    beta = [deriv @ g @ deriv for g in old]
    for k0,(g,x) in enumerate(zip(old,model.z)):
        for entry in g @ vector(x):
            check(entry)
        if k0 > 1:
            for entry in cross[k0]:
                check(entry)
    check(t+r*(delta*z+w*E.f0))
    check(m-u*delta)
    check(-mixed(model,0,2,Y,n-2)+z*t)
    for left in (0,h,Y,Z):
        for right in (0,h,Y,Z):
            check(phi(left,right) - (e*e*(1-z*z)
                  +(p-r*(a-z)**2)*(Y-left)*(Y-right)
                  -(u-q*z*z)*(Z-left)*(Z-right)))
    V = (n, model.rods[n].inverse[2]+w*model.rods[n].inverse[0])
    rrow=(n,model.rods[n].inverse[2])
    erow=(n-1,model.rods[n-1].inverse[2])
    eps=h+j2*w2
    for node in range(2,n-1):
        coord=model.z[node]
        si=coord-h
        D_i=coord*(1+si)+gamma
        B_i=coord*(si+eps)+Z*(S*(q*m-1)-eps)
        for row in (rrow,V,erow):
            def pair(col):
                val=mixed_rows(model,row,col,coord,node)
                if compare is check_arb and isinstance(val,sp.Rational):
                    return arb(int(val.p))/int(val.q)
                return val
            check(j2*w*(Z-coord)*pair(erow)-B_i*pair(rrow)+D_i*pair(V))
    initial_mix = []
    for node in range(2,n-2):
        x = model.z[node]
        pair = []
        for index in ids:
            val = mixed_rows(model,(index,model.rods[index].inverse[2]),V,x,node)
            pair.append(arb(int(val.p))/int(val.q)
                        if compare is check_arb and isinstance(val,sp.Rational) else val)
        initial_mix.append((x,np.asarray(pair,dtype=object) @ deriv))
    check(sum(v for _,v in initial_mix)-(m+(a-z)*t))
    check(sum((Y-x)*v for x,v in initial_mix)-e*(1-m))
    check(sum((x-h)*v for x,v in initial_mix)-(S*m+s*(a-z)*t-e))
    for endpoint,xi in enumerate((0,h)):
        read = sum(c @ vector(xi) for c in cross)
        local = (Y-xi)*p*t+z*((Z-xi)*q*m-e)
        check(read-local)
        if endpoint == 1:
            check(read+s*p*r*w*E.f0+e*z*(alpha*w+gamma*delta/(Y*Z)))
            check(read**2+h*h*(-2*res[1])*(j2/h)**2*beta[0])
            sign_moment = (phi(0,h)-phi(h,h))/h
            dropped = sum((x-h)*b for x,b in zip(model.z[2:-2],beta[2:]))
            check(sign_moment+h*beta[0]-dropped)
        else:
            check(read**2-h*h*(2*res[3])*beta[1])
            sign_moment = (phi(0,0)-phi(0,h))/h
            dropped = sum(x*b for x,b in zip(model.z[2:-2],beta[2:]))
            check(sign_moment-h*beta[1]-dropped)
    return initial_mix


def seven_controls():
    source = Path(__file__).resolve().parents[1] / "data/ring-gauge-continuation.json"
    rows = json.loads(source.read_text())["models"]
    for key in ("3-one4-coordinate","4-one4-winding"):
        row = rows[key]["best"]["closest"]
        shape = tuple(map(tuple,rows[key]["right"]))
        with redirect_stdout(StringIO()):
            _,box = certify(Diagram(key,(),shape),row)
        m = len(shape)
        v = [arb(value) for value in row["parameters"]]
        x = unpack(box,v[:m],arb(row["target"]),v[m+1]/v[m])
        axes = [Axis(direction,complement(direction),x[i],*x[m+4+2*i:m+6+2*i])
                for i,direction in enumerate(shape)]
        yield key,GeneralRodSystem([],axes,x[m:m+2],x[m+2:m+4])


def main():
    Q = sp.Rational
    for count in (3,5,7):
        axes = [Axis((i%2,1-i%2),(1-i%2,i%2),Q(i+1,3*i+5)) for i in range(count)]
        model = GeneralRodSystem([],axes,(Q(0),Q(0)),(Q(0),Q(0)))
        verify_signed(model)
        native(model,check_sympy)
    for sign1 in (-1,1):
        for sign2 in (-1,1):
            native(two_spin_control(sign1,sign2),check_sympy)
    for model in certified_returning_controls():
        native(model,check_arb)
    for name,model in seven_controls():
        pairs = native(model,check_arb)
        weighted = sum((x-model.h)*v for x,v in pairs)
        if "coordinate" in name:
            assert pairs[0][1] > arb(".5427") and pairs[0][1] < arb(".5428")
            assert pairs[1][1] > arb("-.0661") and pairs[1][1] < arb("-.0660")
            assert weighted < 0
        else:
            assert all(v>0 for _,v in pairs) and weighted>0
        print(name, "earlier signed mixed weights", [v.str(8) for _,v in pairs])
    print("Both signs and exterior readings of the terminal kernel agree at the native poles")
    print("on six-, eight- and ten-rod static diagrams and three certified rotating six-rod data.")
    print("Each balanced four-rod spin-sign control has only one ordinary node.")


if __name__ == '__main__':
    main()
