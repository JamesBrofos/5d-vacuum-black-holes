"""Arb enclosure of a signed, unbalanced solution from a returning-ring search."""
import argparse
import json
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, arb_series, ctx

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, Kernel, ROOT
from ring_multiscale_search import MODELS, OUTPUT
from split_ring_interval_control import positive_on_rods


def certify(model,row,scalar_target=False,terminal_guards=False,raw_bound=False,terminal_scalar=None):
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('Pending discovery requires verification.')
    ctx.prec,ctx.cap=512,2
    kernel=Kernel(model)
    m=kernel.m
    x=[arb(str(v)) for v in row['parameters']]
    ell=x[:m]
    h=arb(str(row.get('target',row['h'])))
    if scalar_target:
        n=len(model.left)
        assert 0<n<m
        ell=[*ell[:n-1],arb(1)/3000-sum(ell[:n-1]),*ell[n:-1],arb(1)/2-sum(ell[n:-1])]
        assert all(v>0 for v in ell)
        h=arb(1)/100000
    ratio=x[m+1]/x[m]
    if terminal_scalar:
        assert m==3 and not model.left and terminal_scalar.startswith('terminal scalar ')
        h=arb(1)/10**6
        s,S=arb(1)/9999,arb(1)/2499
        first=h**2 if 'short first' in terminal_scalar else s/8
        ell=[first,s-first,S-s]
        ratio=(1 if ratio>0 else -1)*arb(1)/(1000 if 'larger spin' in terminal_scalar else 10**6)
    center=[v.mid() for v in [x[m],x[m+3],*x[m+4:]]]
    dim=len(center)

    def evaluate(y, jets=False):
        j,w2,*jumps=y
        point=np.array([*ell,j,j*ratio,(1-h)/j-ratio*w2,w2,*jumps],dtype=object)
        data=kernel.evaluate(point,extra=not jets)
        if jets:
            return data
        r=data['residues'][0]
        raw=[-r[2*i]-r[2*i+1] for i in kernel.corners]
        gaps=[g/(abs(r[2*i])+abs(r[2*i+1])) for i,g in zip(kernel.corners,raw)]
        if (all(s*t>0 for s,t in zip(kernel.expected,r)) and
                all(ell>0 for ell in data['lengths'][0]) and
                all(abs(v)<=arb('1e-8') for v in data['skew'][0,:kernel.k].flat) and
                any(all(abs(g)<=arb('1e-8') for g in terms) for terms in (raw,gaps))):
            with (STOP_DIR/'STOP.json').open('x') as out:
                json.dump(dict(diagram=model.name,label='Arb gauge-root refinement',
                               parameters=[str(v) for v in point],raw=list(map(str,raw)),
                               relative=list(map(str,gaps))),out,indent=2)
            raise Discovery('New signed candidate during interval refinement.')
        return data,gaps

    def jacobian(y):
        cols=[]
        for i in range(dim):
            jet=[arb_series([v,int(i==j)]) for j,v in enumerate(y)]
            cols.append([v[1] for v in evaluate(jet,True)['gauges'][0]])
        return arb_mat(cols).transpose()

    for _ in range(6):
        data,_=evaluate(center)
        step=jacobian(center).solve(arb_mat([[v] for v in data['gauges'][0]]))
        center=[(v-step[i,0]).mid() for i,v in enumerate(center)]
    radius=arb('1e-70')
    box=[v+arb(0,radius) for v in center]
    approx=jacobian(center).inv().mid()
    error=arb_mat([[int(i==j) for j in range(dim)] for i in range(dim)])-approx*jacobian(box)
    assert not approx.det().contains(0)
    corrections=approx*arb_mat([[v] for v in evaluate(center)[0]['gauges'][0]])
    for i in range(dim):
        norm=sum(abs(error[i,j]) for j in range(dim))
        assert norm<arb(1)/2 and abs(corrections[i,0])+radius*norm<radius
    data,gaps=evaluate(box)
    assert all(v>0 for v in data['lengths'][0])
    assert all(s*v>0 for s,v in zip(kernel.expected,data['residues'][0]))
    positive_on_rods(kernel,data)
    assert all(abs(g)>arb('1e-12') for g in gaps)
    assert all(abs(v)<arb('1e-35') for v in data['skew'][0].flat)
    if terminal_guards:
        from ring_implicit_balance_search import terminal_margins
        margins=terminal_margins(kernel,data)[m:]
        assert not ratio.contains(0) and not box[0].contains(0)
        assert all(v>0 for v in margins)
        print('strict projected terminal margins',[v.str(15) for v in margins])
    if raw_bound:
        from ring_terminal_raw_bound import evaluate
        evaluate(kernel,data)
    if model.left and model.right:
        outer=[(2*v).str(16) for v in data['residues'][0,[0,1,-2,-1]]]
        squared=[data['up'][0,0,0]**2,data['lo'][0,-1,0]**2]
        print('signed doubled outer residues',outer,'time squares',[v.str(16) for v in squared])
    print(model.name,'h',h.str(12),'all relative gaps',[v.str(15) for v in gaps],
          'unique root of',dim,'gauges in radius 1e-70; all open rods signed.')
    return data, box


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,default=OUTPUT)
    parser.add_argument('--diagram',default='one3')
    parser.add_argument('--key',default='all')
    parser.add_argument('--scalar-target',action='store_true')
    parser.add_argument('--terminal-guards',action='store_true')
    parser.add_argument('--raw-bound',action='store_true')
    parser.add_argument('--terminal-scalar',action='store_true')
    args=parser.parse_args()
    data=json.loads(args.source.read_text())['models'][args.diagram]
    if 'left' in data:
        model=Diagram(args.diagram,tuple(map(tuple,data['left'])),tuple(map(tuple,data['right'])))
    else:
        model=next(m for m in MODELS if m.name==args.diagram)
    certify(model,data['best'][args.key],args.scalar_target,args.terminal_guards,args.raw_bound,
            data['track'] if args.terminal_scalar else None)
