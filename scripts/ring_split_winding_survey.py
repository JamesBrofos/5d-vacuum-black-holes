"""Native discovery search on the two seven-rod winding extensions and higher six-rod windings."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from bubble_search import BubbleSurvey, STOP_DIR, exact_controls
from general_rod_search import Diagram, Discovery, R
from ring_multiscale_search import LocalKernel
from ring_survivor_search import chart, ps_control


def diagram(kind,b,delta):
    v = (b,1)
    neighbor = (b+delta,1)
    if kind == 'six':
        return Diagram(f'split six winding {b}',(R,v),(v,))
    if kind == 'three':
        return Diagram(f'split seven 3+1 winding {b}, turn {delta}',(R,neighbor,v),(v,))
    return Diagram(f'split seven 2+2 winding {b}, turn {delta}',(R,v),(v,neighbor))


def trial(kind,b,delta,side,seed,cap):
    model=diagram(kind,b,delta)
    survey=BubbleSurvey(model,STOP_DIR,cap)
    survey.kernel=LocalKernel(model)
    left=len(model.left)
    m=survey.kernel.m
    rng=np.random.default_rng(np.random.SeedSequence([seed,b,delta+1,side+1,left,m]))
    left_total=np.exp(rng.uniform(np.log(.10),np.log(.95)))
    right_total=left_total*np.exp(rng.uniform(np.log(.009),np.log(.63)))
    lengths=np.r_[left_total*rng.dirichlet(np.ones(left)),right_total*rng.dirichlet(np.ones(m-left))]
    shift=side*rng.uniform(.025,.75)
    rho=-b+shift
    jscale=rng.uniform(.22,1.)/b
    q=np.r_[np.log(lengths),np.log(jscale),rho,np.log(.42),rng.normal(0,.12),rng.normal(0,.3,2*m)]
    ratio_bounds=sorted([-b+side*.002,-b+side*.90]) if side else [-b-.0001,-b+.0001]
    lo=np.r_[np.log(lengths*.25),np.log(.004/b),ratio_bounds[0],np.log(.002),-24,np.full(2*m,-140.)]
    hi=np.r_[np.log(lengths*3.0),np.log(4/b),ratio_bounds[1],np.log(.95),24,np.full(2*m,140.)]
    family=np.r_[m,m+3,np.arange(m+4,len(q))]
    free=np.r_[np.arange(m),family,([m+1] if side else [])].astype(int)
    best={}
    stats=Counter()
    target=(.003,.009,.018)[(b+delta+side)%3]
    def fit(q,variables,weight):
        state,info=survey.fit(q,variables,lo,hi,chart,weight,bool(weight))
        stats['stages']+=1
        stats['capped']+=int(info['termination']==0)
        row=survey.describe(chart(state)[0],'native split winding search')
        if row['signed_equations'] and row['open_rods']:
            stats['signed open']+=1
            name='interior' if .002<=row['h']<=.019 else 'continuation'
            if name not in best or row['maxgap']<best[name]['maxgap']:
                best[name]=row
        return state
    for h in (.42,.18,.07,.024,target):
        q[m+2]=np.log(h)
        q=fit(q,family,0.)
    for weight in (.1,.65):
        q=fit(q,free,weight)
        q=fit(q,family,0.)
    stats['monitored']=survey.stopchecks
    return dict(left=model.left,right=model.right,initial_lengths=lengths.tolist(),ratio=rho,
                target_h=target,best=best,stats=dict(stats))


def main(args):
    settings=dict(kind=args.kind,seed=args.seed,cap=args.cap,windings=args.windings)
    result=json.loads(args.output.read_text()) if args.output.exists() else dict(settings=settings,runs={})
    assert result['settings']==settings
    exact_controls()
    ps_control()
    for b in args.windings:
        for delta in ((0,) if args.kind=='six' else (-1,1)):
            for side in ((-1,1) if args.kind=='six' else (0,-1,1)):
                if (STOP_DIR/'STOP.json').exists():
                    raise Discovery('Shared candidate awaits verification')
                key=f'{b},{delta},{side}'
                if key in result['runs']:
                    continue
                row=trial(args.kind,b,delta,side,args.seed,args.cap)
                result['runs'][key]=row
                args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
                print(key,row['stats'],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kind',choices=('six','three','two'),required=True)
    parser.add_argument('--windings',nargs='+',type=int,default=[1,2,4,8,16])
    parser.add_argument('--seed',type=int,default=28111938)
    parser.add_argument('--cap',type=int,default=110)
    parser.add_argument('--output',type=Path,required=True)
    main(parser.parse_args())
