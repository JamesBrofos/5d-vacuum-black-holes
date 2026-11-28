"""Certify actual simultaneous balance at specified subsets of the three corners."""
import argparse
from itertools import combinations
import json
from math import prod
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx
import numpy as np

from general_rod_search import Diagram
from ring_gauge_continuation import GaugeContinuation, unpack
from ring_implicit_balance_search import derivatives, objective
from ring_partial_balances import OUTPUT
from split_ring_interval_control import positive_on_rods


def certify(d):
    row=d['best']['closest']
    target=d['target_kind']
    mixed=isinstance(target,str) and target.startswith('corner and product ')
    dual=target in ('two projected exterior masses','two projected exterior masses and unit product')
    if dual:
        from ring_dual_spin_search import dual_values
        from ring_dual_product import TARGET, values as dual_product
        def projected(k,data):
            return dual_product(k,data) if target==TARGET else dual_values(k,data)[:2]
        count=3 if target==TARGET else 2
    else:
        count=1 if target=='residue product' else 2 if mixed else len(target)
    model=Diagram('one-sided exact partial balance',tuple(map(tuple,d['left'])),tuple(map(tuple,d['right'])))
    job=GaugeContinuation(model)
    k=job.kernel
    m=k.m
    x=[arb(str(v)) for v in row['parameters']]
    h=arb(str(row['target']))
    geom=[*x[:m],x[m+1]/x[m]]
    y=[x[m],x[m+3],*x[m+4:]]
    n=len(y)
    params=(geom[:m],h,geom[-1])
    # Choose independent geometry coordinates using a conditioned midpoint minor.
    if dual:
        _,J=derivatives(job,y,params,projected)
        J=J[:,[*range(m),m+1]]
    else:
        _,J=derivatives(job,y,params)
        d0=job.evaluate(y,params)[0]
        linear=objective(k,d0,target)[1]
        J=linear@J[:,[*range(m),m+1]]
    free=max(combinations(range(m+1),count),key=lambda c:abs(np.linalg.det(J[:,c])))
    dim=n+count
    center=[*y,*(geom[i] for i in free)]
    def evaluate(z,jet=False):
        coords=geom.copy()
        for i,v in zip(free,z[n:]):
            coords[i]=v
        p=coords[:m],h,coords[-1]
        if jet:
            x=unpack(z[:n],*p)
            data=k.evaluate(x)
            data['omega1']=x[m+2]
        else:
            data=job.evaluate(z[:n],p)[0]
        r=data['residues'][0]
        if dual:
            extra=projected(k,data)
        elif mixed:
            i=k.corners[int(target.rsplit(' ',1)[1])]
            others=[j for j in k.corners if j!=i]
            extra=[r[2*i]+r[2*i+1],
                   prod(-r[2*j] for j in others)-prod(r[2*j+1] for j in others)]
        elif target=='residue product':
            extra=[prod(-r[2*i] for i in k.corners)-prod(r[2*i+1] for i in k.corners)]
        else:
            extra=[r[2*k.corners[i]]+r[2*k.corners[i]+1] for i in target]
        return data,[*data['gauges'][0],*extra]

    def jac(z):
        cols=[]
        for i in range(dim):
            jet=[arb_series([v,int(i==j)]) for j,v in enumerate(z)]
            cols.append([f[1] for f in evaluate(jet,True)[1]])
        return arb_mat(cols).transpose()

    for _ in range(7):
        values=evaluate(center)[1]
        step=jac(center).solve(arb_mat([[v] for v in values]))
        center=[(v-step[i,0]).mid() for i,v in enumerate(center)]
    radius=arb('1e-70')
    box=[v+arb(0,radius) for v in center]
    A=jac(center).inv().mid()
    E=arb_mat([[int(i==j) for j in range(dim)] for i in range(dim)])-A*jac(box)
    corr=A*arb_mat([[v] for v in evaluate(center)[1]])
    assert not A.det().contains(0)
    for i in range(dim):
        norm=sum(abs(E[i,j]) for j in range(dim))
        assert norm<arb(1)/2 and abs(corr[i,0])+radius*norm<radius
    data,values=evaluate(box)
    assert all(v.contains(0) for v in values)
    if dual:
        assert 1-data['omega1']**2>0
    final_geom=geom.copy()
    for i,v in zip(free,box[n:]):
        final_geom[i]=v
    assert not box[0].contains(0) and not final_geom[-1].contains(0)
    assert all(v>0 for v in data['lengths'][0])
    r=data['residues'][0]
    assert all(s*v>0 for s,v in zip(k.expected,r))
    positive_on_rods(k,data)
    gaps=[-(r[2*i]+r[2*i+1])/(r[2*i+1]-r[2*i]) for i in k.corners]
    if mixed:
        single=int(target.rsplit(' ',1)[1])
        assert all(abs(g)>arb('1e-10') for j,g in enumerate(gaps) if j!=single)
    elif dual or target=='residue product':
        assert all(abs(g)>arb('.00001') for g in gaps)
    else:
        assert all(abs(g)>arb('1e-10') for j,g in enumerate(gaps) if j not in target)
    print(model.name,'h',h.str(12),'target',target,'free coordinates',free,
          'gaps',[v.str(15) for v in gaps],'all open-rod signs certified.')
    return unpack(box[:n], final_geom[:m], h, final_geom[-1])


def certified_returning_controls():
    """Signed full-matrix controls in canonical complements R, L, R."""
    from contextlib import redirect_stdout
    from io import StringIO
    from general_rod_system import Axis, GeneralRodSystem
    data=json.loads(OUTPUT.read_text())['models']
    ctx.prec,ctx.cap=640,2
    for key in ('0-0-one3-fixed horizon','1-0-one3-fixed horizon','3-0-one3-fixed horizon'):
        with redirect_stdout(StringIO()):
            box=certify(data[key])
        d,b,e,j1,j2,w1,w2,F1,g1,F2,g2,F3,g3=box
        # The source uses complement R on (1,1); replace it by L in the same transfer.
        axes=[Axis((0,1),(1,0),d,F1,g1),Axis((1,1),(0,1),b,F2,-(b+g2)),
              Axis((0,1),(1,0),e,F3,g3)]
        yield GeneralRodSystem([],axes,(j1,j2),(w1,w2))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--key',required=True)
    p.add_argument('--source',type=Path,default=OUTPUT)
    args=p.parse_args()
    ctx.prec,ctx.cap=640,2
    certify(json.loads(args.source.read_text())['models'][args.key])
