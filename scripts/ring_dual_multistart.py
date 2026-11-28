"""Search for additional signed solutions in fixed two-spin charts with independent starts."""
import argparse
from collections import Counter
import json

from flint import arb,ctx
import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey, STOP_DIR
from general_rod_search import ROOT,Discovery
from ring_dual_spin_search import SEEDS,SOURCES,geometry,dual_values
from ring_gauge_continuation import GaugeContinuation
from ring_implicit_balance_search import summary
from ring_multiscale_search import MODELS,LocalKernel
from split_ring_interval_control import positive_on_rods


OUTPUT=ROOT/'data/ring-dual-multistart.json'


def run(index,sign,seed,starts):
    layout=SOURCES[index][0]
    model=next(d for d in MODELS if d.name==layout)
    k=LocalKernel(model)
    m=k.m
    ell,h,amp=geometry(index)
    rho=amp*sign
    ell=np.array(ell)
    weights=np.repeat(ell,2)
    checkpoint=json.loads(SEEDS.read_text())['models'].get(f'{index}-{sign:+d}',{})
    base=checkpoint.get('best',{}).get('closest') if checkpoint.get('reached') else None
    if base:
        xx=np.array(base['parameters'],float)
        center=np.r_[np.log(xx[m]),xx[m+3],xx[m+4:]/weights]
    else:
        center=np.r_[0.,0.,np.zeros(2*m)]
    def pack(y):
        z=np.atleast_2d(y)
        j=np.exp(z[:,0])
        w=z[:,1]
        return np.column_stack((np.tile(ell,(len(z),1)),j,rho*j,(1-h)/j-rho*w,w,z[:,2:]*weights))
    rng=np.random.default_rng(np.random.SeedSequence([seed,index,2+sign]))
    high=GaugeContinuation(model)
    high_params=([arb(str(v)) for v in ell],arb(str(h)),arb(str(rho)))
    survey=BubbleSurvey(model,STOP_DIR,95)
    survey.kernel=k
    stats=Counter()
    data_center=k.evaluate(pack(center))
    # Fixed column weights at the seed, with the corner pivot and unit floors.
    diagonal=np.maximum(1,abs(data_center['residues'][0,1:-2:2])*2)
    row_scale=np.repeat(diagonal,2)
    def fun(y):
        x=pack(y)
        d=k.evaluate(x)
        if not np.iscomplexobj(y):
            if survey.stop.exists():
                raise Discovery('Shared halt recorded')
            survey.record(x[0],d,'fixed-chart multistart')
            stats['real trials']+=1
        return d['gauges']/row_scale

    roots=[]
    lo=np.r_[-2.5,-12.,np.full(2*m,-85.)]
    hi=-lo
    seeds=[]
    for i in range(starts):
        if i==0:
            initial=center
        elif i%3==1:
            initial=center+rng.normal(size=2*m+2)*np.r_[.16,.22,np.full(2*m,.24)]
        elif i%3==2:
            initial=rng.uniform(-1,1,2*m+2)*np.r_[.75,1.8,np.full(2*m,2.4)]
        else:
            initial=rng.uniform(-1,1,2*m+2)*np.r_[1.35,5.,np.tile([9.,5.],m)]
        initial=np.clip(initial,lo+.0001,hi-.0001)
        perturb=1j*1e-24*np.eye(len(initial))
        result=least_squares(lambda v:fun(v)[0],initial,jac=lambda v:fun(v+perturb).imag.T/1e-24,
                             max_nfev=95,bounds=(lo,hi),x_scale='jac',
                             xtol=3e-13,ftol=3e-13,gtol=3e-13)
        stats['fits']+=1
        stats['capped']+=result.status==0
        residual=np.max(abs(result.fun))
        if residual>2e-4:
            continue
        point=pack(result.x)[0]
        xx=[arb(str(x)) for x in point]
        try:
            y,d,raw,gaps,signed=high.correct([xx[m],xx[m+3],*xx[m+4:]],high_params)
        except (ArithmeticError,ValueError,ZeroDivisionError):
            stats['failed refinements']+=1
            continue
        stats['corrected']+=1
        if not signed or any(abs(v)>arb('1e-24') for v in d['skew'][0].flat):
            continue
        try:
            positive_on_rods(high.kernel,d)
        except ValueError:
            stats['rod rejections']+=1
            continue
        assert all(abs(v)<arb('1e-23') for v in dual_values(high.kernel,d,False))
        stats['signed open']+=1
        physical=summary(y,high_params,raw,gaps)
        normed=np.array([float(v) for v in y])/np.r_[1.,1.,weights]
        same=next((ix for ix,v in enumerate(seeds) if np.max(abs(v-normed))<1e-7),None)
        if same is None:
            same=len(roots)
            seeds.append(normed)
            roots.append(dict(seed_numbers=[],point=physical))
        roots[same]['seed_numbers'].append(i)
    stats['Arb trials']=high.stats['monitored']
    return dict(left=model.left,right=model.right,h=h,ratio=rho,lengths=ell.tolist(),stats=dict(stats),
                roots=roots,best=({'closest':min((a['point'] for a in roots),
                                    key=lambda r:max(map(abs,r['gaps'])))} if roots else {}))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--starts',type=int,default=12)
    ap.add_argument('--seed',type=int,default=281118)
    args=ap.parse_args()
    ctx.prec,ctx.cap=512,2
    res=json.loads(OUTPUT.read_text()) if OUTPUT.exists() else dict(seed=args.seed,starts=args.starts,models={})
    assert (res['seed'],res['starts'])==(args.seed,args.starts)
    for i in range(len(SOURCES)):
        for sign in (-1,1):
            key=f'{i}-{sign:+d}'
            if key in res['models']:
                continue
            d=run(i,sign,args.seed,args.starts)
            res['models'][key]=d
            OUTPUT.write_text(json.dumps(res,indent=2,allow_nan=False)+'\n')
            print(key,d['stats'],'distinct signed',len(d['roots']),flush=True)
