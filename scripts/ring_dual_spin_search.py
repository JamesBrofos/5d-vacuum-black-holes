"""Two-spin continuation and simultaneous fitting of dual exterior masses and all gaps."""
import argparse
import json
from pathlib import Path

from flint import arb,ctx
import numpy as np

from general_rod_search import Diagram,ROOT
from ring_gauge_continuation import GaugeContinuation,unpack
from ring_implicit_balance_search import fit,observables,summary
from ring_multiscale_search import MODELS
from split_ring_interval_control import positive_on_rods

DATA=ROOT/'data'
SEEDS=DATA/'ring-dual-spin-seeds.json'
OUTPUT=DATA/'ring-dual-spin-search.json'
SOURCES=[
    ('one3','ring-partial-balances','0-0-one3-fixed horizon','closest'),
    ('one3','ring-partial-balances','1-0-one3-fixed horizon','closest'),
    ('one3','ring-partial-balances','3-0-one3-fixed horizon','closest'),
    ('one4-coordinate','ring-implicit-balance-search','2-one4-coordinate-free horizon','closest'),
    ('one4-winding','ring-implicit-balance-search','3-one4-winding-free horizon','closest'),
]
# At six rods test one nearby chart for each partial locus plus a geometrically distinct return.
# Seven-rod charts include a short initial interval with a finite last axis.
def geometry(i):
    if i==0:
        return [2.4e-6,.0021,.009],.0032,.012
    if i==1:
        return [1.1e-7,.0008,.0017],.0002,.0008
    if i==2:
        return [.00012,.012,.063],.006,.12
    if i==3:
        return [5e-7,.0013,.0032,.035],.0025,.038
    return [3e-8,.00017,.00065,.0055],.00012,.006


def components(k,data):
    w=data['omega1']
    gamma=data['up'][0,k.horizon,1]*data['up'][0,0,0]
    h=data['lengths'][0,0]
    cov=[]
    energy=[]
    pivots=[]
    roots=[]
    for node in k.corners:
        s=data['z'][0,node]-h
        roots.append((1+1/s+gamma/(s*(s+h))).sqrt())
        row=data['mats'][0,node,-1]
        cov.append(row[2,2]+w*row[2,0])
        energy.append(row[2,2]+2*w*row[2,0]+w*w*row[0,0])
        pivots.append(2*data['residues'][0,2*node+1])
    return w,cov,energy,pivots,roots


def dual_values(k,data,project=True):
    w,cov,energy,pivots,roots=components(k,data)
    factors=[r/p for r,p in zip(roots,pivots)] if project else [1]*len(roots)
    mixed=sum(f*v for f,v in zip(factors,cov))-1
    norm=sum(f*v for f,v in zip(factors,energy))/(1-w*w)-1
    vals=[mixed,norm]
    if k.m==3:
        ell=data['lengths'][0]
        b,e=ell[-2:]
        f,z=data['up'][0,-2,0],data['up'][0,-2,1]/e
        delta=1+w*data['lo'][0,-1,0]
        # Native D complement R=D-L; use the paper's L complement on D=(1,1).
        zD=-1-data['up'][0,-3,1]/b
        r,u=roots[-2:] if project else pivots[-2:]
        vals.extend([z*(zD+r*(delta*z+w*f)),u*delta-(e-(1-z)*b*zD)/(b+e)])
    return vals


def dual_readout(k,data):
    vals=dual_values(k,data)
    # asinh softens large dimensionless projected errors and preserves their zeros.
    return [*observables(k,data),*(arb('.45')*(v+(1+v*v).sqrt()).log() for v in vals)]


def generate(i,sign,strong=False):
    layout,fname,key,slot=SOURCES[i]
    row=json.loads((DATA/(fname+'.json')).read_text())['models'][key]['best'][slot]
    model=next(d for d in MODELS if d.name==layout)
    job=GaugeContinuation(model)
    m=job.kernel.m
    x=[arb(str(v)) for v in row['parameters']]
    ell,h,rho=x[:m],arb(str(row['target'])),x[m+1]/x[m]
    le,hh,amp=geometry(i)
    if strong:
        amp=(.075,.045,.22,.105,.055)[i]
    target=[arb(str(x)) for x in le]
    hend,rend=arb(str(hh)),sign*arb(str(amp))
    def coords(t):
        u=arb(str(t))
        return ([v*(b/v)**u for v,b in zip(ell,target)],h*(hend/h)**u,
                (rho*(1-u)+rend*u))
    y,d,raw,gaps,ok=job.correct([x[m],x[m+3],*x[m+4:]],coords(0))
    t,dt=0.,.025
    accepted=0
    while t<1 and accepted<120:
        nt=min(1.,t+dt)
        try:
            new=coords(nt)
            guess=job.predict(y,coords(t),new)
            yn,dn,rn,gn,signed=job.correct(guess,new)
            if not signed or any(abs(v)>arb('1e-25') for v in dn['skew'][0].flat):
                raise ValueError('Left signed chart')
            positive_on_rods(job.kernel,dn)
        except (ValueError,ArithmeticError,ZeroDivisionError):
            job.stats['backtracks']+=1
            dt/=2
            if dt<1e-6:
                break
            continue
        y,d,raw,gaps,ok=yn,dn,rn,gn,signed
        t=nt
        dt=min(.11,dt*1.3)
        accepted+=1
    assert ok and all(abs(v)<arb('1e-20') for v in dual_values(job.kernel,d,False))
    return dict(left=model.left,right=model.right,source=key,target_sign=sign,
                reached=t==1,position=t,stats=dict(job.stats,accepted=accepted),
                native_dual_max=float(max(abs(v) for v in dual_values(job.kernel,d,False))),
                projected=list(map(float,dual_values(job.kernel,d))),
                best={'closest':summary(y,coords(t),raw,gaps)})


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--round',choices=('seeds','fits'),required=True)
    ap.add_argument('--iterations',type=int,default=42)
    ap.add_argument('--strong',action='store_true',help='Hold relative spin magnitude above 0.025.')
    args=ap.parse_args()
    ctx.prec,ctx.cap=512,2
    seeds=DATA/'ring-dual-strong-seeds.json' if args.strong else SEEDS
    output=DATA/'ring-dual-strong-search.json' if args.strong else OUTPUT
    path=seeds if args.round=='seeds' else output
    res=json.loads(path.read_text()) if path.exists() else dict(models={})
    starts={} if args.round=='seeds' else json.loads(seeds.read_text())['models']
    for i in range(len(SOURCES)):
        for sign in (-1,1):
            key=f'{i}-{sign:+d}'
            if key in res['models']:
                continue
            if args.round=='seeds':
                d=generate(i,sign,args.strong)
            else:
                if not starts[key]['reached']:
                    continue
                floor=.025 if args.strong else 1e-8
                physical=(floor,.32) if sign>0 else (-.32,-floor)
                # The two larger-h regimes are bounded away from zero.
                hspan=(.001,.0084) if i in (0,2,3) else (1e-8,.0084)
                d=fit((key,seeds,'closest'),'free horizon',args.iterations,True,
                      extra_readout=dual_readout,spin_range=physical,horizon_range=hspan)
                d['spin_range']=physical
                d['horizon_range']=hspan
                d['iterations_cap']=args.iterations
            res['models'][key]=d
            path.write_text(json.dumps(res,indent=2,allow_nan=False)+'\n')
            row=d['best']['closest']
            print(key,d.get('reached'),d['stats'],float(row['target']),max(map(abs,row['gaps'])),flush=True)


if __name__=='__main__':
    run()
