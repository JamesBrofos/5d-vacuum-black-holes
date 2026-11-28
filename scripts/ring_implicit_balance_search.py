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


def terminal_margins(k,data):
    lengths=data['lengths'][0]
    h=lengths[0]
    s=sum(lengths[1:-1])
    S=s+lengths[-1]
    gamma=data['up'][0,k.horizon,1]*data['up'][0,0,0]
    z=data['up'][0,-2,1]/lengths[-1]
    def root(v):
        return (1+1/v+gamma/(v*(h+v))).sqrt()
    r,u=root(s),root(S)
    mu,theta=(h+s)/(h+S),s/S
    B,T=1-z*z,1-(1-z)**2
    star=(u-1)/r
    phi=(1-theta)*(1-mu)*B/u+theta*mu*r*T/u-B
    return [*observables(k,data),1-(1+mu*r)/u,z-arb('.5'),1-z,star-B,phi]


def terminal_time_margins(k,data):
    values=terminal_margins(k,data)
    lengths=data['lengths'][0]
    h,s,e=lengths[0],sum(lengths[1:-1]),lengths[-1]
    S=s+e
    gamma=data['up'][0,k.horizon,1]*data['up'][0,0,0]
    z=data['up'][0,-2,1]/e
    f=data['up'][0,-2,0]
    a=-data['lo'][0,-1,0]
    V=1-a*a
    def root(v):
        return (1+1/v+gamma/(v*(h+v))).sqrt()
    r,u=root(s),root(S)
    F=1-u*V
    floor=(h+S)*(1-1/u**2)+(h+s)/e*r*f*f
    upper=(u-1)*(V+r*f*f)
    bound=F*(z*z-1+(u-1)/r)
    square=((u-1)*f+a*z)**2
    hstar=(h+gamma)*(h+s)*(h+S)/((h+s+gamma)*(h+S+gamma))
    return [*values,F/(1+u*V),(V-floor)/(V+floor),(upper-r*V)/(upper+r*V),
            (bound-square)/(1+square+z*z+(u-1)/r),1-117*hstar]


def derivatives(job,y,params,readout=observables):
    n=len(y)
    ell,h,ratio=params
    m=len(ell)
    values=[*y,*ell,h,ratio]
    cols=[]
    for i in range(len(values)):
        # dy absolute; d(log length), d(log h), d(asinh(ratio/.05)).
        scale=(1 if i<n else values[i] if i<n+m+1 else (ratio**2+arb('.0025')).sqrt())
        jets=[arb_series([a,scale if i==j else 0]) for j,a in enumerate(values)]
        packed=unpack(jets[:n],jets[n:n+m],*jets[-2:])
        data=job.kernel.evaluate(packed)
        data['omega1']=packed[m+2]
        cols.append([f[1] for f in [*data['gauges'][0],*readout(job.kernel,data)]])
    A=arb_mat(cols[:n]).transpose()
    B=arb_mat(cols[n:]).transpose()
    fy=arb_mat([[A[i,j] for j in range(n)] for i in range(n)])
    fu=arb_mat([[B[i,j] for j in range(m+2)] for i in range(n)])
    T=-fy.solve(fu)
    outputs=A.nrows()-n
    gy=arb_mat([[A[n+i,j] for j in range(n)] for i in range(outputs)])
    gu=arb_mat([[B[n+i,j] for j in range(m+2)] for i in range(outputs)])
    J=gu+gy*T
    return T,np.array([[float(J[i,j]) for j in range(m+2)] for i in range(outputs)])


def summary(y,params,raw,gaps):
    ell,h,ratio=params
    return dict(parameters=[v.mid().str(78,radius=False) for v in unpack(y,*params)],
                target=h.mid().str(78,radius=False),h=h.mid().str(78,radius=False),
                gaps=list(map(float,gaps)),raw=list(map(float,raw)))


def objective(k,data,target):
    values=observables(k,data)
    if isinstance(target,str) and target.startswith('terminal guards '):
        weight=float(target.split()[-1])
        readout=terminal_time_margins if 'time' in target else terminal_margins
        values=np.array(list(map(float,readout(k,data))))
        # The fixed margin avoids convergence to the vacuous boundary z=1.
        violation=np.minimum(0,values[k.m:]-1e-5)
        return np.r_[weight*values[:k.m],violation],np.diag(np.r_[
            np.full(k.m,weight),(violation<0).astype(float)])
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


def fit(start,mode,iterations,edge=False,target_kind=None,extra_readout=None,
        spin_range=None,horizon_range=None,fixed_ratio=None,job_factory=GaugeContinuation):
    name,source,key=start
    entry=json.loads(source.read_text())['models'][name]
    row=entry['best'][key]
    model=Diagram(name,tuple(map(tuple,entry['left'])),tuple(map(tuple,entry['right']))) if 'left' in entry else next(
        d for d in MODELS if d.name==name)
    job=job_factory(model)
    m=job.kernel.m
    x=[arb(str(v)) for v in row['parameters']]
    initial_ratio=x[m+1]/x[m] if fixed_ratio is None else arb(str(fixed_ratio))
    params=(x[:m],arb(str(row['target'])),initial_ratio)
    y,d,raw,gaps,signs=job.correct([x[m],x[m+3],*x[m+4:]],params)
    accepted=[]
    trust=.4
    def cost(data):
        if extra_readout is None:
            return objective(job.kernel,data,target_kind)
        values=np.array(list(map(float,extra_readout(job.kernel,data))))
        return values,np.eye(len(values))
    for it in range(iterations+1):
        assert signs and all(abs(v)<arb('1e-26') for v in d['skew'][0].flat)
        ell,h,ratio=params
        params_float=np.r_[np.log(list(map(float,ell))),np.log(float(h)),np.arcsinh(float(ratio)/.05)]
        gap,linear=cost(d)
        loss=float(gap@gap)
        accepted.append(summary(y,params,raw,gaps))
        if it==iterations or (target_kind is not None and loss<1e-20):
            break
        if extra_readout is not None:
            readout=extra_readout
        elif isinstance(target_kind,str) and target_kind.startswith('terminal guards '):
            readout=terminal_time_margins if 'time' in target_kind else terminal_margins
        else:
            readout=observables
        T,J=derivatives(job,y,params,readout)
        J=linear@J
        # Keep a modest diagonal regularization in underdetermined/singular directions.
        mat=np.vstack((J,3e-4*np.eye(m+2)))
        rhs=np.r_[-gap,np.zeros(m+2)]
        lower=np.r_[np.full(m,np.log(1e-28 if edge else 1e-12)),np.log(1e-12 if edge else 1e-7),-6.]
        upper=np.r_[np.full(m,np.log(12.)),np.log(.13 if model.left else .06245),6.]
        if spin_range is not None:
            lower[-1],upper[-1]=np.arcsinh(np.array(spin_range)/.05)
        if horizon_range is not None:
            lower[m],upper[m]=np.log(horizon_range)
        lb=np.maximum(-trust,lower-params_float)
        ub=np.minimum(trust,upper-params_float)
        if mode=='fixed horizon':
            # Remove the horizon coordinate exactly from the linear subproblem.
            free=[i for i in range(m+2) if i!=m]
        else:
            free=list(range(m+2))
        if fixed_ratio is not None:
            free.remove(m+1)
        du=np.zeros(m+2)
        du[free]=lsq_linear(mat[:,free],rhs,bounds=(lb[free],ub[free]),
                            tol=1e-12,lsmr_tol=1e-13).x
        if np.max(abs(du))<1e-9:
            break
        found=False
        for hstep in range(12):
            delta=[arb(str(float(v)/2**hstep)) for v in du]
            new=([l*v.exp() for l,v in zip(ell,delta)],h*delta[m].exp(),
                 ratio if fixed_ratio is not None else arb('.05')*((ratio/arb('.05')).asinh()+delta[-1]).sinh())
            dy=T*arb_mat([[v] for v in delta])
            guess=[v+dy[i,0] for i,v in enumerate(y)]
            try:
                yn,dn,rn,gn,sn=job.correct(guess,new)
            except (ValueError,ArithmeticError,ZeroDivisionError):
                job.stats['backtracks']+=1
                continue
            vals=cost(dn)[0] if sn else None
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
