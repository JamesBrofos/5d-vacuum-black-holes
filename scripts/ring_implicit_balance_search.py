"""Descent of the native corner mismatches along the exact lower-gauge equations."""
import argparse
import json
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, arb_series, ctx
from scipy.optimize import lsq_linear

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, ROOT
from ring_gauge_continuation import GaugeContinuation, unpack
from ring_multiscale_search import MODELS, OUTPUT as MULTI
from ring_survivor_search import OUTPUT as PRIOR
from split_ring_interval_control import positive_on_rods


OUTPUT=ROOT/'data/ring-implicit-balance-search.json'
STARTS=(
    ('one3',MULTI,'all'),('one3',MULTI,'long terminal'),
    ('one4-coordinate',MULTI,'all'),('one4-winding',MULTI,'all'),
    ('split3-a1',PRIOR,'all'),('split3-two-left',PRIOR,'all'),
    ('split4-three-right',PRIOR,'all'),('split4',PRIOR,'all'),
)


def observables(k,data):
    # On the signed region the two ordinary endpoint residues have opposite signs.
    r=data['residues'][0]
    return [-(r[2*i]+r[2*i+1])/(r[2*i+1]-r[2*i]) for i in k.corners]


def derivatives(job,y,params):
    n=len(y)
    ell,h,ratio=params
    m=len(ell)
    values=[*y,*ell,h,ratio]
    cols=[]
    for i in range(len(values)):
        # dy absolute; d(log length), d(log h), d(asinh(ratio/.05)).
        scale=(1 if i<n else values[i] if i<n+m+1 else (ratio**2+arb('.0025')).sqrt())
        jets=[arb_series([a,scale if i==j else 0]) for j,a in enumerate(values)]
        data=job.kernel.evaluate(unpack(jets[:n],jets[n:n+m],*jets[-2:]))
        cols.append([f[1] for f in [*data['gauges'][0],*observables(job.kernel,data)]])
    A=arb_mat(cols[:n]).transpose()
    B=arb_mat(cols[n:]).transpose()
    fy=arb_mat([[A[i,j] for j in range(n)] for i in range(n)])
    fu=arb_mat([[B[i,j] for j in range(m+2)] for i in range(n)])
    T=-fy.solve(fu)
    gy=arb_mat([[A[n+i,j] for j in range(n)] for i in range(m)])
    gu=arb_mat([[B[n+i,j] for j in range(m+2)] for i in range(m)])
    J=gu+gy*T
    return T,np.array([[float(J[i,j]) for j in range(m+2)] for i in range(m)])


def summary(y,params,raw,gaps):
    ell,h,ratio=params
    return dict(parameters=[v.mid().str(78,radius=False) for v in unpack(y,*params)],
                target=h.mid().str(78,radius=False),h=h.mid().str(78,radius=False),
                gaps=list(map(float,gaps)),raw=list(map(float,raw)))


def objective(k,data,target):
    values=observables(k,data)
    if target=='residue product':
        cost=sum(((1+v)/(1-v)).log() for v in values)
        return np.array([float(cost)]),np.array([[float(2/(1-v*v)) for v in values]])
    if target=='terminal product below one':
        cost=sum(((1+v)/(1-v)).log() for v in values[-2:])+arb(2).log()
        gradient=[0.]*(k.m-2)+[float(2/(1-v*v)) for v in values[-2:]]
        return np.array([float(cost)]),np.array([gradient])
    if isinstance(target,str) and target.startswith('corner and product '):
        first=int(target.rsplit(' ',1)[1])
        row=np.eye(k.m)[first]
        others=np.ones(k.m)-row
        assert k.m==3
        return np.array([float(values[first]),sum(float(v) for i,v in enumerate(values)
                                                  if i!=first)]),np.stack((row,others))
    indices=list(range(k.m)) if target is None else list(target)
    return np.array([float(values[i]) for i in indices]), np.eye(k.m)[indices]


def fit(start,mode,iterations,edge=False,target_kind=None):
    name,source,key=start
    entry=json.loads(source.read_text())['models'][name]
    row=entry['best'][key]
    model=Diagram(name,tuple(map(tuple,entry['left'])),tuple(map(tuple,entry['right']))) if 'left' in entry else next(
        d for d in MODELS if d.name==name)
    job=GaugeContinuation(model)
    m=job.kernel.m
    x=[arb(str(v)) for v in row['parameters']]
    params=(x[:m],arb(str(row['target'])),x[m+1]/x[m])
    y,d,raw,gaps,signs=job.correct([x[m],x[m+3],*x[m+4:]],params)
    accepted=[]
    trust=.4
    for it in range(iterations+1):
        assert signs and all(abs(v)<arb('1e-26') for v in d['skew'][0].flat)
        ell,h,ratio=params
        params_float=np.r_[np.log(list(map(float,ell))),np.log(float(h)),np.arcsinh(float(ratio)/.05)]
        gap,linear=objective(job.kernel,d,target_kind)
        loss=float(gap@gap)
        accepted.append(summary(y,params,raw,gaps))
        if it==iterations or (target_kind is not None and loss<1e-20):
            break
        T,J=derivatives(job,y,params)
        J=linear@J
        # Keep a modest diagonal regularization in underdetermined/singular directions.
        mat=np.vstack((J,3e-4*np.eye(m+2)))
        rhs=np.r_[-gap,np.zeros(m+2)]
        lower=np.r_[np.full(m,np.log(1e-28 if edge else 1e-12)),np.log(1e-12 if edge else 1e-7),-6.]
        upper=np.r_[np.full(m,np.log(12.)),np.log(.13 if model.left else .06245),6.]
        lb=np.maximum(-trust,lower-params_float)
        ub=np.minimum(trust,upper-params_float)
        if mode=='fixed horizon':
            # Remove the horizon coordinate exactly from the linear subproblem.
            free=[i for i in range(m+2) if i!=m]
        else:
            free=list(range(m+2))
        du=np.zeros(m+2)
        du[free]=lsq_linear(mat[:,free],rhs,bounds=(lb[free],ub[free]),
                            tol=1e-12,lsmr_tol=1e-13).x
        if np.max(abs(du))<1e-9:
            break
        found=False
        for hstep in range(12):
            delta=[arb(str(float(v)/2**hstep)) for v in du]
            new=([l*v.exp() for l,v in zip(ell,delta)],h*delta[m].exp(),
                 arb('.05')*((ratio/arb('.05')).asinh()+delta[-1]).sinh())
            dy=T*arb_mat([[v] for v in delta])
            guess=[v+dy[i,0] for i,v in enumerate(y)]
            try:
                yn,dn,rn,gn,sn=job.correct(guess,new)
            except (ValueError,ArithmeticError,ZeroDivisionError):
                job.stats['backtracks']+=1
                continue
            vals=objective(job.kernel,dn,target_kind)[0] if sn else None
            threshold=1e-15*max(1,loss) if target_kind is None else 1e-14*loss
            if sn and float(vals@vals)<loss-threshold:
                try:
                    positive_on_rods(job.kernel,dn)
                except ValueError:
                    job.stats['rod_rejections']+=1
                    continue
                y,d,raw,gaps,signs=yn,dn,rn,gn,sn
                params=new
                trust=min(1.1,trust*1.3) if hstep<2 else max(.01,trust*.7)
                found=True
                break
            job.stats['backtracks']+=1
        if not found:
            trust*=.2
            # Retry at a smaller radius from the identical accepted point.
            accepted.pop()
            if trust<1e-6:
                accepted.append(summary(y,params,raw,gaps))
                break
    if not accepted:
        accepted=[summary(y,params,raw,gaps)]
    best=min(accepted,key=lambda r:max(map(abs,r['gaps']))) if target_kind is None else accepted[-1]
    return dict(left=model.left,right=model.right,mode=mode,target_kind=target_kind,stats=dict(job.stats,accepted=len(accepted)),
                best={'closest':best},last=accepted[-1],start=accepted[0],iterations=it,
                history=[dict(h=float(r['h']),lengths=list(map(float,r['parameters'][:m])),
                              gaps=r['gaps'],raw=r['raw']) for r in accepted[::5]])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--iterations',type=int,default=70)
    ap.add_argument('--output',type=Path,default=OUTPUT)
    ap.add_argument('--only',type=int,nargs='*')
    ap.add_argument('--resume-edge',action='store_true')
    args=ap.parse_args()
    ctx.prec,ctx.cap=512,2
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('Shared halt file exists.')
    result=dict(iterations=args.iterations,models={})
    starts=STARTS
    if args.resume_edge:
        if args.output==OUTPUT:
            args.output=ROOT/'data/ring-implicit-edge-search.json'
        starts=(('0-one3-free horizon',OUTPUT,'closest'),)
    for i,start in enumerate(starts):
        if args.only is not None and i not in args.only:
            continue
        modes=('free horizon',) if args.resume_edge else ('fixed horizon','free horizon')
        for mode in modes:
            d=fit(start,mode,args.iterations,args.resume_edge)
            name=f'{i}-{start[0]}-{mode}'
            result['models'][name]=d
            best=d['best']['closest']
            print(name,d['stats'],float(best['target']),max(map(abs,best['gaps'])),flush=True)
            args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
