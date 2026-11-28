"""Fit all exposed angular equations in the positive-mass coordinates of the split six-rod ring."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey,STOP_DIR
from general_rod_search import Diagram,Discovery
from ring_multiscale_search import LocalKernel
from ring_split_mass_search import branches,pack,sample


def angular_residual(row, b, zsign, packed):
    s,l,h,e,P,r,q,alpha,B,U,V,X,E,j1,j2,z,beta,tau = row
    z,tau,beta=z*zsign,tau*zsign,-beta
    d,Y,W,Z=s+l,s+l+h,e+h,s+l+h+e
    J=b*j1+j2
    T=J*J/(B*(B+h*(1+U/W)))
    _,_,_,_,_,w1,w2,_,_,_,f1D,_,f1E=packed
    c=(-s*z+b*(l+e)+(b*b-1)*(f1D+f1E)-j1*w2-j2*w1)/Z
    C=1+P*beta*beta+r*tau*tau
    g=s/(Z-s)
    B0=np.array([1,0,0])
    B1=np.array([-z,1,0])
    A=np.array([0,1,b-z])
    D=np.array([0,0,1])
    right=np.array([1,c,1+g+(b+g*z)*c])
    def square(a):
        return np.outer(a,a)
    schur=P*square(A)+r*square(D)+square([1,0,1])-square([0,1,b])-P*square(B0)-r*square(B1)
    schur=schur-square(right)/q+square(P*beta*B0+r*tau*B1)/C
    diag=schur[2,2]
    minors=diag*schur[:2,:2]-square(schur[:2,2])
    # Form the signed residual before applying a monotone scale to avoid spurious sign roots.
    values=[(b-z)*(s*j1+l*(l+h)*r*tau)-s*J+d*Y*P*beta,diag-T*C,
            minors[0,0],minors[0,1],minors[1,1],
            (s*s-P*d*Y)*(1-z*z)+r*l*(l+h)*(1-(b-z)**2)
            -e*W*g*g*(1+z*c)**2/q]
    scale=np.array([max(.001,d*Y*P),max(1,C),max(1,C),max(1,C),max(1,C),max(d*Y*P,.001)])
    return np.arcsinh(np.array(values)/scale)


def starts(args):
    rng=np.random.default_rng(args.seed)
    out={}
    for _ in range(60):
        raw=sample(rng,16000,args.interior)
        for idx,(ok,rows) in enumerate(branches(raw)):
            for i in np.flatnonzero(ok):
                row=np.array([r[i] for r in rows]); *_,j1,j2,z,beta,tau=row
                rho=-j2/j1; b=int(np.floor(rho+.5))
                if b<1 or abs(rho-b)>=min(1.,rho):continue
                for sign in (-1,1):
                    key=(b,sign,idx) if b<=5 else (6,sign,idx)
                    x=pack(row.tolist(),b,sign,sign)
                    dev=np.linalg.norm(angular_residual(row,b,sign,x))
                    bucket=out.setdefault(key,[])
                    bucket.append((dev,raw[:,i].tolist(),b,sign,idx))
    candidates=[]
    for bucket in out.values():
        bucket.sort()
        candidates.extend(bucket[:args.per_sheet])
    return sorted(candidates)


def run(args):
    jobs=starts(args)
    result=dict(settings={k:v for k,v in vars(args).items() if k!='output'},runs=[])
    lower=np.r_[np.log([1e-7,1e-7,.0001 if args.interior else 1e-7,1e-8]),-12,-12,-12]
    upper=np.r_[np.log([6.,6.,.019999,2.]),8,9,9]
    for _,seed,b,zsign,idx in jobs:
        if (STOP_DIR/'STOP.json').exists():raise Discovery('Native full-balance candidate awaits checking')
        diagram=Diagram('angular mass fit '+str(b),((1,0),(b,1)),((b,1),))
        survey=BubbleSurvey(diagram,STOP_DIR,args.cap)
        survey.kernel=LocalKernel(diagram)
        best={}
        def residual(v):
            _,rows,rad=list(branches(v,True))[idx]
            s,l,h,e,P,r,q,alpha,B,U,V,X,E,j1,j2,z,beta,tau=rows
            # Exposures crossing the square-root boundary use their real zero continuation
            # and explicit radicand penalties. The discovery guard sees each physical point.
            J=b*j1+j2
            if J==0:return np.full(16,50.)
            x=pack(list(rows),b,zsign,zsign)
            data=survey.kernel.evaluate(x)
            survey.monitor(x,data)
            native=survey.record(x,data,'native replay of angular mass fit')
            direct=angular_residual(rows,b,zsign,x)
            constraints=[rad[0]/.1,rad[1]/max(.001,B**2),rad[2],rad[3],q-P-1,
                         alpha*alpha-1-1/(P-1)+1/q,1-beta*beta,
                         beta*beta-1+1/P-1/q,tau*tau-z*z-1/(P-1)+1/r,
                         min(abs(j1),abs(j2))-abs(J)]
            residuals=np.r_[direct,np.minimum(np.arcsinh(constraints),0.)]
            if native is not None and min(rad)>=0:
                score=np.linalg.norm(residuals)
                joint=max(native['maxgap'],np.arcsinh(native['skew']),np.arcsinh(native['gauge']))
                for name,value in (('angular',score),('native',joint)):
                    if name not in best or value<best[name]['score']:
                        best[name]=dict(score=float(value),params=v.tolist(),native=native)
            return residuals
        res=least_squares(residual,np.clip(seed,lower+1e-8,upper-1e-8),bounds=(lower,upper),
                          max_nfev=args.cap,xtol=2e-12,ftol=2e-12,gtol=2e-12,x_scale='jac')
        result['runs'].append(dict(winding=b,sign=zsign,root=idx,cap=res.status==0,evaluations=res.nfev,
                                   monitored=survey.stopchecks,best=best,defects=res.fun.tolist()))
        args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        print(len(result['runs']),len(jobs),b,zsign,idx,np.linalg.norm(res.fun),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed',type=int,default=28111922)
    parser.add_argument('--cap',type=int,default=125)
    parser.add_argument('--per-sheet',type=int,default=2)
    parser.add_argument('--interior',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    run(parser.parse_args())
