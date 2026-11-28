"""Sample the balanced split inverse chart and replay every compatible primitive winding."""
import argparse
from collections import Counter
import json
from itertools import product
from math import ceil, floor
from pathlib import Path

import numpy as np
from scipy.special import expit

from bubble_search import BubbleSurvey, STOP_DIR
from general_rod_search import Diagram,Discovery


def branches(params, with_radicands=False):
    """Mass chart (s,l,h,e, conditional B,U,V fractions), in columns."""
    s,l,h,e=np.exp(params[:4])
    bfrac,ufrac,vfrac=expit(params[4:])
    d=s+l
    W,Y,Z=e+h,d+h,d+h+e
    B=(1-h)*bfrac
    U=(1-h-B)*ufrac
    V=(1-h-B-U)*vfrac
    residue=1-h-B-U-V
    H=1+U/W
    N2=B*(B+h*H)
    coef=1-h/Y
    lin=h*(1+residue/Y+V/(l+h))
    X=2*N2/(lin+np.sqrt(lin*lin+4*coef*N2))
    E=residue-X
    P=np.sqrt(1+(1+B/Y+U/Z)/d)
    r=np.sqrt(1+(1+B/(l+h)+U/(Z-s))/l)
    q=np.sqrt(np.maximum(0,1+(1+E/Z+V/(Z-s)+X/W)/e))
    alpha=np.sqrt(U/(W*q))
    F=1-1/P-q/H
    C=e*l*H/((Z-s)*(B+h*H))
    c=e*B*(1-alpha*alpha-W*(1-1/q**2)+alpha*alpha*(d/(Z*P)+l*F/(Z-s)))
    radius2=(c-(B/H)**2*C/(1+C))/(alpha*alpha*(1+C))
    center=B/(H*alpha*(1+C))
    for sign in (-1,1):
        y=center+sign*np.sqrt(np.maximum(0,radius2))
        j1=y+W*q*alpha+B*q*alpha/H
        j2sq=j1*j1+(1+d)*E+(1+l)*V+X-(1+e)*U-B
        zsq=r*(F-H*y*y/N2)
        valid=(E>0)&(q>P+1)&(d>W)&(alpha*alpha>=1+1/(P-1)-1/q)&(E<Y*P)&(radius2>=0)&(zsq>0)&(j2sq>0)&(j1>0)
        values=(s,l,h,e,P,r,q,alpha,B,U,V,X,E,j1,-np.sqrt(np.maximum(0,j2sq)),
                     np.sqrt(np.maximum(0,zsq)),np.sqrt(np.maximum(0,E)/(Y*P)),np.sqrt(V/((l+h)*r)))
        if with_radicands:
            yield valid,values,(E,radius2,zsq,j2sq)
        else:
            yield valid,values


def pack(row,b,zsign,tausign):
    s,l,h,e,P,r,q,alpha,B,U,V,X,E,j1,j2,z,beta,tau=row
    # The positive alpha convention and b>0 give beta<0 on the full-balance chart.
    beta=-beta
    z*=zsign
    tau*=tausign
    J=b*j1+j2
    fA=tau+beta*z
    fD=(E+V+X-beta*j2-fA*j1)/J
    fE=(U+B-alpha*j1)/J
    posD=l*((l+h)*r*tau-j1)/J
    posE=e*((e+h)*q*alpha-j1)/J
    w1=alpha+fA+b*(fD+fE)
    w2=beta+fD+fE
    return np.asarray([s,l,e,j1,j2,w1,w2,fA,s*z,fD,posD,fE,posE])


def sample(rng,count,interior):
    total=np.exp(rng.uniform(np.log(.008),np.log(.85),count))
    share=expit(rng.uniform(-7,7,count))
    h=np.exp(rng.uniform(np.log(.0003 if interior else 1e-7),np.log(.018),count))
    e=total*np.exp(rng.uniform(np.log(.00001),np.log(.55),count))
    # Allows rightordinary masses from tiny to order one, both small and large V.
    return np.vstack((np.log(total*share),np.log(total*(1-share)),np.log(h),np.log(e),
                      rng.uniform(-9,1,count),rng.uniform(-8,4,count),rng.uniform(-7,5,count)))


def run(args):
    stats=Counter()
    windings=Counter()
    surveys={}
    best={}
    rng=np.random.default_rng(args.seed)
    for batch in range(args.batches):
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Existing native candidate awaits verification')
        raw=sample(rng,args.batch,args.interior)
        stats['sampled']+=args.batch
        for root_no,(valid,rows) in enumerate(branches(raw)):
            ids=np.flatnonzero(valid)
            stats['scalar branches with real spin and angular roots']+=len(ids)
            for ix in ids:
                row=[float(col[ix]) for col in rows]
                j1,j2=row[-5:-3]
                ratio=-j2/j1
                margin=min(1.,ratio)
                for b in range(max(1,floor(ratio-margin)+1),ceil(ratio+margin)):
                    if b*j1+j2==0:
                        continue
                    if b not in surveys:
                        model=Diagram('mass inverse b='+str(b),((1,0),(b,1)),((b,1),))
                        surveys[b]=BubbleSurvey(model,STOP_DIR,1)
                    survey=surveys[b]
                    stats['compatible winding branches']+=1
                    windings[b]+=1
                    for zs,ts in product((-1,1),repeat=2):
                        x=pack(row,b,zs,ts)
                        data=survey.kernel.evaluate(x,extra=True)
                        survey.monitor(x,data)
                        record=survey.record(x,data,'mass-inverse native replay')
                        stats['native evaluations']+=1
                        if record is None:
                            continue
                        res=max(np.arcsinh(record['gauge']),np.arcsinh(record['skew']),record['maxgap'])
                        tag='all' if b<6 else 'high'
                        if tag not in best or res<best[tag]['error']:
                            best[tag]=dict(error=float(res),winding=b,signs=[zs,ts],root=root_no,
                                           sample=raw[:,ix].tolist(),native=record)
                        if record['signed']:
                            stats['all endpoint signs']+=1
                            if record['skew']<1e-8:
                                stats['signed symmetry to tolerance']+=1
        if (batch+1)%10==0 or batch+1==args.batches:
            obj=dict(settings={k:v for k,v in vars(args).items() if k!='output'},
                     stats=dict(stats),winding_branches=dict(windings),best=best)
            args.output.write_text(json.dumps(obj,allow_nan=False,indent=2)+'\n')
            print(batch+1,dict(stats),flush=True)


if __name__=='__main__':
    pp=argparse.ArgumentParser(description=__doc__)
    pp.add_argument('--batches',type=int,default=50)
    pp.add_argument('--batch',type=int,default=10000)
    pp.add_argument('--interior',action='store_true')
    pp.add_argument('--seed',type=int,default=28111904)
    pp.add_argument('--output',type=Path,required=True)
    run(pp.parse_args())
