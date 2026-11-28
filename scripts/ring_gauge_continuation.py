"""Multiprecision continuation of the square lower-gauge equations to small h."""
import argparse
import json
from collections import Counter
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, arb_series, ctx

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, Kernel, ROOT
from ring_multiscale_search import MODELS, OUTPUT as MULTI
from ring_survivor_search import OUTPUT as PRIOR
from split_ring_interval_control import positive_on_rods


OUTPUT=ROOT/'data/ring-gauge-continuation.json'
SCENARIOS=[
    ('one3',MULTI,'all','long terminal'),
    ('one3',MULTI,'all','all small'),
    ('one3',MULTI,'smallest h: long terminal','long terminal'),
    ('one4-coordinate',MULTI,'all','all small'),
    ('one4-winding',MULTI,'all','long terminal'),
    ('split3-a1',PRIOR,'all','scalar target'),
    ('split3-two-left',PRIOR,'all','long terminal'),
    ('split4-three-right',PRIOR,'all','long terminal'),
]


def unpack(y,ell,h,ratio):
    j,w,*jumps=y
    return np.array([*ell,j,ratio*j,(1-h)/j-ratio*w,w,*jumps],dtype=object)


def project(z):
    return [v.mid() for v in z]


class GaugeContinuation:
    def __init__(self,model):
        self.kernel=Kernel(model)
        self.stats=Counter()

    def evaluate(self,y,params,jet=False):
        p=unpack(y,*params)
        d=self.kernel.evaluate(p,extra=not jet)
        d['omega1']=p[self.kernel.m+2]
        if jet:
            return d['gauges'][0]
        self.stats['monitored']+=1
        rr=d['residues'][0]
        raw=[-(rr[2*i]+rr[2*i+1]) for i in self.kernel.corners]
        gaps=[r/(abs(rr[2*i])+abs(rr[2*i+1])) for r,i in zip(raw,self.kernel.corners)]
        signs=all(s*v>0 for s,v in zip(self.kernel.expected,rr))
        if signs and all(l>0 for l in d['lengths'][0]) and all(
                abs(v)<=arb('1e-8') for v in d['skew'][0,:self.kernel.k].flat) and any(
                all(abs(v)<=arb('1e-8') for v in trial) for trial in (raw,gaps)):
            with (STOP_DIR/'STOP.json').open('x') as out:
                json.dump(dict(diagram=self.kernel.diagram.name,parameters=[str(v) for v in p],
                               raw=list(map(str,raw)),relative=list(map(str,gaps))),out)
            raise Discovery('Candidate in high-precision continuation.')
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Shared candidate requires verification.')
        return d,raw,gaps,signs

    def jac(self,y,params):
        cols=[]
        for i in range(len(y)):
            jet=[arb_series([v,int(i==j)]) for j,v in enumerate(y)]
            cols.append([g[1] for g in self.evaluate(jet,params,True)])
        return arb_mat(cols).transpose()

    def correct(self,guess,params):
        y=project(guess)
        for _ in range(12):
            d,raw,gaps,signs=self.evaluate(y,params)
            g=d['gauges'][0]
            norm=max(abs(v) for v in g)
            if norm<arb('1e-55'):
                return y,d,raw,gaps,signs
            step=self.jac(y,params).solve(arb_mat([[v] for v in g]))
            for halves in range(9):
                next_y=project([v-step[i,0]/2**halves for i,v in enumerate(y)])
                if next_y[0].contains(0):
                    continue
                gn=self.evaluate(next_y,params)[0]['gauges'][0]
                if max(abs(v) for v in gn)<norm:
                    y=next_y
                    break
            else:
                break
        raise ArithmeticError('Newton correction stalled')

    def predict(self,y,params,next_params):
        # First-order implicit predictor in the actual lengths, h and spin ratio.
        old=[*params[0],*params[1:]]
        new=[*next_params[0],*next_params[1:]]
        jet=[arb_series([a,b-a]) for a,b in zip(old,new)]
        rhs=self.evaluate([arb_series([v]) for v in y],(jet[:-2],*jet[-2:]),True)
        step=self.jac(y,params).solve(arb_mat([[v[1]] for v in rhs]))
        return project([v-step[i,0] for i,v in enumerate(y)])


def decimal(v):
    return v.mid().str(80,radius=False)


def trace(scen,min_h,maxsteps):
    name,source,key,mode=scen
    entry=json.loads(source.read_text())['models'][name]
    row=entry['best'][key]
    model=(Diagram(name,tuple(map(tuple,entry['left'])),tuple(map(tuple,entry['right'])))
           if 'left' in entry else next(d for d in MODELS if d.name==name))
    job=GaugeContinuation(model)
    m=job.kernel.m
    physical=list(map(lambda t:arb(str(t)),row['parameters']))
    ell,start_h=physical[:m],arb(str(row['target']))
    ratio=physical[m+1]/physical[m]
    end_h=arb(str(min_h)) if mode!='scalar target' else arb('0.00001')
    exponents=[arb(2)] + [arb('.5')]*(m-2) + [arb(int(mode=='all small'))]
    ratios=[(end_h/start_h)**p for p in exponents]
    spin_factor=(end_h/start_h)**arb('.5')
    if mode=='balanced edge estimate':
        assert m==3 and not model.left
        ratios=[(end_h/start_h)**p for p in (2,1,1)]
        spin_factor=end_h/start_h
    if mode=='scalar target':
        # Interpolate the actual first side total and the opposite side total separately.
        n=len(model.left)
        assert 0<n<m
        ratios=[arb(1)/(3000*sum(ell[:n]))]*n+[arb(1)/(2*sum(ell[n:]))]*(m-n)
        spin_factor=arb(1)
    if mode.startswith('terminal scalar '):
        assert m==3 and not model.left
        s,S=arb(1)/9999,arb(1)/2499
        d=end_h**2 if 'short first' in mode else s/8
        ratios=[a/b for a,b in zip([d,s-d,S-s],ell)]
        target_ratio=arb('1e-3') if 'larger spin' in mode else arb('1e-6')
        spin_factor=target_ratio/abs(ratio)
    def params(t):
        s=arb(str(t))
        return ([v*r**s for v,r in zip(ell,ratios)],
                start_h*(end_h/start_h)**s,ratio*spin_factor**s)
    position=0.
    step=.035
    current=params(position)
    y,d,raw,gaps,signs=job.correct([physical[m],physical[m+3],*physical[m+4:]],current)
    records=[]
    while True:
        # Separate successful gauge correction from signed full-system and open-rod tests.
        signed=signs and all(abs(v)<arb('1e-28') for v in d['skew'][0].flat)
        open_rods=False
        if signed:
            try:
                positive_on_rods(job.kernel,d)
                open_rods=True
            except ValueError:
                pass
        p=unpack(y,*current)
        records.append(dict(position=position,target=decimal(current[1]),h=decimal(current[1]),
                            parameters=[decimal(v) for v in p],gaps=list(map(float,gaps)),
                            raw=list(map(float,raw)),signed=bool(signed),open_rods=open_rods))
        if position==1. or len(records)>=maxsteps:
            break
        while True:
            ahead=min(1.,position+step)
            new=params(ahead)
            try:
                guess=job.predict(y,current,new)
                out=job.correct(guess,new)
                break
            except (ZeroDivisionError,ArithmeticError,ValueError):
                job.stats['rejected']+=1
                step*=.5
                if step<1e-5:
                    out=None
                    break
        if out is None:
            break
        y,d,raw,gaps,signs=out
        position,current=ahead,new
        step=min(.09,step*1.22)
    good=[r for r in records if r['open_rods']]
    best={}
    if good:
        best['closest']=min(good,key=lambda r:max(map(abs,r['gaps'])))
        best['smallest h']=good[-1]
    return dict(left=model.left,right=model.right,track=mode,source=source.name,key=key,
                stats=dict(job.stats,corrected=len(records),open=len(good)),
                reached=position==1., last=records[-1],best=best)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--min-h',type=float,default=1e-7)
    p.add_argument('--maxsteps',type=int,default=160)
    p.add_argument('--output',type=Path,default=OUTPUT)
    p.add_argument('--only',type=int,nargs='*')
    p.add_argument('--edge-only',action='store_true')
    p.add_argument('--scalar-smaller-only',action='store_true')
    args=p.parse_args()
    ctx.prec,ctx.cap=512,2
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('Shared halt file exists.')
    result=dict(min_h=args.min_h,maxsteps=args.maxsteps,models={})
    scenarios=SCENARIOS
    if args.edge_only:
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-edge-implicit-scaling.json'
        scenarios=[('0-one3-free horizon',ROOT/'data/ring-implicit-balance-search.json',
                    'closest','balanced edge estimate')]
    if args.scalar_smaller_only:
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-scalar-smaller-side.json'
        scenarios=[('split3-two-left',PRIOR,'all','scalar target')]
    for i,s in enumerate(scenarios):
        if args.only is not None and i not in args.only:
            continue
        d=trace(s,args.min_h,args.maxsteps)
        result['models'][f'{i}-{s[0]}']=d
        print(i,s[0],d['stats'],d['reached'],[(k,float(r['target']),max(map(abs,r['gaps']))) for k,r in d['best'].items()],flush=True)
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
