"""Continue signed seven-rod native data toward zero conical defects through the angular-only inverse chart."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey,STOP_DIR
from general_rod_search import Diagram,Discovery,ROOT,complement
from general_rod_system import Axis
from ring_multiscale_search import LocalKernel
from ring_one_sided_reconstruction import reconstruct


SOURCES=(
    ('ring-dual-partial','2-one4-coordinate-free horizon 123'),
    ('ring-dual-partial','2-one4-coordinate-free horizon 124'),
    ('ring-dual-partial','3-+1 123'),('ring-dual-partial','3-+1 124'),
    ('ring-dual-partial','3-one4-winding-free horizon 123'),
    ('ring-dual-partial','3-one4-winding-free horizon 124'),
    ('ring-dual-partial','4-+1 124'),
    ('ring-dual-product','5-5-3--1'),('ring-dual-product','6-6-3-+1'),
    ('ring-dual-product','7-7-4--1'),('ring-dual-product','8-8-4-+1'),
)


def run_start(source,label,cap,fixed):
    entry=json.loads((ROOT/'data'/f'{source}.json').read_text())['models'][label]
    row=entry['best']['closest']
    physical=np.array(row['parameters'],dtype=float)
    directions=tuple(map(tuple,entry['right']))
    m=len(directions)
    diagram=Diagram(f'inverse defect path {label}',(),directions)
    survey=BubbleSurvey(diagram,STOP_DIR,cap)
    survey.kernel=LocalKernel(diagram)
    dat=survey.kernel.evaluate(physical,extra=True)
    survey.monitor(physical,dat)
    j1,j2,omega1,omega2=physical[m:m+4]
    h=float(row['target'])
    lengths=physical[:m]
    gamma=j2*dat['up'][0,0,0]
    if gamma<=0:
        raise ValueError('The rotating starting chart has nonpositive gamma.')
    angles=physical[m+7::2]/lengths[1:]
    start=np.r_[np.log([h,*lengths,gamma]),np.arcsinh(angles)]
    residues=dat['residues'][0].reshape(-1,2)[survey.kernel.corners]
    eta=.5*np.log(-residues[:,0]/residues[:,1])
    signs=(np.sign(omega1),np.sign(j2))
    def get(x,t):
        h,*ell,gamma=np.exp(x[:m+2])
        angular=np.r_[0,np.sinh(x[m+2:])*ell[1:]]
        axes=[Axis(v,complement(v),l,0.,a) for v,l,a in zip(directions,ell,angular)]
        s=np.cumsum(ell)
        pressure=np.sqrt(1+1/s+gamma/(s*(h+s)))
        magnitudes=np.exp(t*eta)
        recovered=reconstruct(axes,h,gamma,*signs,pressure*magnitudes,pressure/magnitudes)
        j1,j2,w1,w2,f1,*f0=recovered
        jump=np.ravel(np.column_stack([f0,[f1,*angular[1:]]]))
        return np.asarray([*ell,j1,j2,w1,w2,*jump],dtype=float)
    control=get(start,1)
    error=float(max(abs(control-physical)))
    if error>3e-5:
        return dict(status='starting reconstruction discrepancy',error=error)
    # Bound the chart at small positive horizon length with sizeable outer axes allowed.
    lower=np.r_[np.log([min(h,.0001)*.999,*np.full(m,1e-12),1e-15]),np.full(m-1,-7.)]
    upper=np.r_[np.log([max(h,.00854)*1.001,*np.full(m,15.),.99999]),np.full(m-1,7.)]
    ix=np.arange(1 if fixed else 0,len(start))
    stats=Counter()
    current=start.copy()
    results=[]
    def solve(target,cap0):
        def fun(free):
            x=current.copy()
            x[ix]=free
            try:
                point=get(x,target)
            except (ValueError,ZeroDivisionError):
                stats['outside time chart']+=1
                # This branch supplies no native point.
                return np.full(2*(m+1)+m+2*(m+2)+3*(m+2),10.)
            data=survey.kernel.evaluate(point)
            survey.monitor(point,data)
            pair=data['residues'][0].reshape(-1,2)
            wanted=np.tanh(target*eta)
            gauges=data['gauges'][0]/np.repeat(np.maximum(1,2*abs(pair[:-1,1])),2)
            gaps=survey.kernel.gaps(pair.ravel())[0]-wanted
            signed=survey.kernel.expected*pair.ravel()
            wrong=np.minimum(signed,0)/(1+abs(signed))
            skew=data['skew'][0].flatten()
            return np.r_[gauges,gaps,wrong,np.arcsinh(skew)]
        sol=least_squares(fun,current[ix],bounds=(lower[ix],upper[ix]),max_nfev=cap0,
                          ftol=4e-13,xtol=2e-12,gtol=2e-13,x_scale='jac')
        nextp=current.copy()
        nextp[ix]=sol.x
        try:
            packed=get(nextp,target)
            actual=survey.describe(packed,'inverse chart conical continuation')
        except (ValueError,ZeroDivisionError):
            return dict(target=target,status='no real endpoint',evals=sol.nfev),current
        return dict(target=target,capped=sol.status==0,evals=sol.nfev,
                    residual=float(max(abs(sol.fun))),native=actual),nextp
    for target in (.97,.9,.8,.65,.5,.35,.2,.1,0.):
        row,nextp=solve(target,cap)
        results.append(row)
        if 'native' in row:
            current=nextp
    stats['monitored']=survey.stopchecks
    return dict(chart='fixed h' if fixed else 'variable h',calibration_error=error,
                directions=directions,initial_eta=eta.tolist(),stats=dict(stats),stages=results)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap',type=int,default=60)
    parser.add_argument('--fixed',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--only',type=int,nargs='*')
    args=parser.parse_args()
    out=dict(cap=args.cap,fixed=args.fixed,models={})
    if args.output.exists():
        out=json.loads(args.output.read_text())
        assert (out['cap'],out['fixed'])==(args.cap,args.fixed)
    for i,(source,key) in enumerate(SOURCES):
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Full-balance candidate is awaiting verification')
        if key in out['models'] or (args.only is not None and i not in args.only):
            continue
        result=run_start(source,key,args.cap,args.fixed)
        out['models'][key]=result
        args.output.write_text(json.dumps(out,allow_nan=False,indent=2)+'\n')
        print(key,result.get('stats',result.get('status')),flush=True)
