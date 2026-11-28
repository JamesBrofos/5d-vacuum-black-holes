"""Seek native full balance on the returning six-rod chart reconstructed from seven coordinates."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey, STOP_DIR
from general_rod_search import Diagram
from ring_six_interpolation_fit import evaluate
from ring_returning_reconstruction import recover


def compressed(value):
    return np.arcsinh(value)


def native(survey,row,check_label):
    h,d,b,e,gamma,z,t=(row[k] for k in ('h','d','b','e','gamma','z','t'))
    T,w=row['T'],row['omega1_sq']
    if T<=0 or w<=0:
        return None
    s,S=d+b,d+b+e
    p=lambda f: np.sqrt(1+1/f+gamma/(f*(h+f)))
    A=(e-b*(1-z)*t)/(b+e)
    w1=np.sqrt(w)
    packed=np.array(recover(h,d,b,e,gamma,z,t,row['J']/w1,w1,row['j1_omega1'],A,p(s),p(S)))
    packed[10]=-b-packed[10]  # Native Kernel uses complement R on D.
    data=survey.kernel.evaluate(packed,extra=True)
    survey.monitor(packed,data)
    metrics=survey.record(packed,data,check_label)
    if metrics is None:
        return None
    vals=np.r_[survey.kernel.gaps(data['residues'])[0], compressed(data['gauges'][0])]
    return vals,metrics


def run(source,n,cap,mode,output):
    scenario=json.loads(source.read_text())
    min_h=scenario['settings']['floor']
    lo=np.r_[np.log([min_h,1e-13,1e-12,1e-9,1e-13]),0.500000001,-9.]
    hi=np.r_[np.log([0.0085,.21,.21,100.,.249]),0.999999999,9.]
    survey=BubbleSurvey(Diagram('six-returning-exterior',(),((0,1),(1,1),(0,1))),STOP_DIR,cap)
    if survey.stop.exists():
        raise RuntimeError('A shared full-balance candidate awaits certification')
    out=dict(source=str(source),mode=mode,cap=cap,models=[])
    for idx,r in enumerate(scenario['models'][:n]):
        init=r['params']
        x0=np.r_[np.log([init[k] for k in ('h','d','b','e','gamma')]),init['z'],np.arcsinh(init['t'])]
        def fit(x):
            eq,mar,point=evaluate(x,r['sign'])
            val=native(survey,point,'reconstructed search')
            if val is None:
                native_res=np.full(11,2.+abs(min(mar[0],mar[1],0.)))
            else:
                native_res=val[0]
            if mode=='native':
                return np.r_[np.minimum(mar[0:2],0.),native_res]
            return np.r_[eq,np.minimum(0.,mar),native_res]
        res=least_squares(fit,np.clip(x0,lo,hi),bounds=(lo,hi),max_nfev=cap,
                          xtol=3e-12,ftol=3e-13,gtol=3e-13)
        eq,mar,point=evaluate(res.x,r['sign'])
        val=native(survey,point,'reconstructed endpoint')
        out['models'].append(dict(seed=r['seed'],sign=r['sign'],nfev=res.nfev,parameters=point,
                projected_error=float(max(abs(eq))),minimum_margin=float(min(mar)),
                native=None if val is None else val[1]))
        out['physical_evaluations']=survey.stopchecks
        output.write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
        print(idx,res.nfev, 'unphysical' if val is None else (val[1]['skew'],val[1]['maxgap']),flush=True)


if __name__=='__main__':
    pp=argparse.ArgumentParser(description=__doc__)
    pp.add_argument('--source',type=Path,required=True)
    pp.add_argument('--count',type=int,default=12)
    pp.add_argument('--cap',type=int,default=60)
    pp.add_argument('--mode',choices=('joint','native'),default='joint')
    pp.add_argument('--output',type=Path,required=True)
    args=pp.parse_args()
    run(args.source,args.count,args.cap,args.mode,args.output)
