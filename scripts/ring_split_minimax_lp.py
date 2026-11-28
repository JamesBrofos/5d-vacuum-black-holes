"""Trust-region minimax of signed corner gaps on the native lower-gauge manifold."""

import argparse
import json

from flint import arb, arb_mat, ctx
import numpy as np
from scipy.optimize import linprog

from general_rod_search import Diagram, ROOT
from ring_implicit_balance_search import derivatives, observables, summary
from ring_split_gap_monitor import GapMonitor
from split_ring_interval_control import positive_on_rods


def minimize(model, initial, fixed_h, cap):
    job = GapMonitor(model)
    m = job.kernel.m
    p = [arb(str(v)) for v in initial['parameters']]
    params = (p[:m], arb(str(initial['h'])), p[m+1]/p[m])
    y, data, raw, gaps, signed = job.correct([p[m],p[m+3],*p[m+4:]],params)
    b = model.left[-1][0]
    def measured(kernel,data):
        native = observables(kernel,data)
        r = data['residues'][0]
        return [*native,(r[-1]+r[0])/(r[-1]-r[0])]
    trust = .25
    assert signed
    history = []
    for i in range(cap):
        loss = max(abs(float(g)) for g in gaps)
        ell, h, ratio = params
        coords = np.r_[np.log(list(map(float,ell))),np.log(float(h)),np.arcsinh(float(ratio)/.05)]
        lo = np.r_[np.full(m,np.log(1e-19)), np.log(1e-11),np.arcsinh((-b-.999999)/.05)]
        hi = np.r_[np.full(m,np.log(8.)), np.log(.0199999),np.arcsinh((-b+.999999)/.05)]
        lower,upper = np.maximum(-trust,lo-coords),np.minimum(trust,hi-coords)
        if fixed_h:
            lower[m]=upper[m]=0.
        T,J = derivatives(job,y,params,measured)
        values = np.array(list(map(float, measured(job.kernel,data))))
        # Independent affine majorants for either sign of each native discrepancy.
        A = np.r_[np.c_[J[:-1],-np.ones(m)],np.c_[-J[:-1],-np.ones(m)],
                  np.c_[-J[-1:],np.zeros(1)]]
        bounds = [*zip(lower,upper),(0,None)]
        step = linprog(np.r_[np.zeros(m+2),1.],A_ub=A,
                       b_ub=np.r_[-values[:-1],values[:-1],values[-1]-1e-9],
                       bounds=bounds,method='highs')
        if not step.success or loss-step.x[-1] <= 1e-10:
            break
        found = False
        for j in range(12):
            delta = [arb(str(v/2**j)) for v in step.x[:-1]]
            trial = ([v*d.exp() for v,d in zip(ell,delta)],h*delta[m].exp(),
                     arb('.05')*((ratio/arb('.05')).asinh()+delta[-1]).sinh())
            pred = T*arb_mat([[v] for v in delta])
            guess = [v+pred[k,0] for k,v in enumerate(y)]
            try:
                yn,dn,rn,gn,sn = job.correct(guess,trial)
                r = dn['residues'][0]
                if sn and -r[0]<r[-1] and max(map(abs,gn)) < loss-1e-12:
                    positive_on_rods(job.kernel,dn)
                    y,data,raw,gaps,signed = yn,dn,rn,gn,sn
                    params = trial
                    trust = min(.9,trust*1.3) if j<2 else max(1e-5,trust*.7)
                    found = True
                    if i%10==0:
                        history.append((i, loss, float(h)))
                    break
            except (ArithmeticError,ValueError,ZeroDivisionError):
                pass
            job.stats['backtracks'] += 1
        if not found:
            trust *= .25
            if trust < 2e-7:
                break
    return dict(left=model.left,right=model.right,monitored_best=job.best,stats=dict(job.stats),
                iterations=i+1,history=history,last=summary(y,params,raw,gaps))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model')
    parser.add_argument('--cap', type=int, default=150)
    args=parser.parse_args()
    ctx.prec,ctx.cap=576,2
    data_dir=ROOT/'data'
    edge=json.loads((data_dir/f'ring-split-edge-{args.model}.json').read_text())['models']
    out=data_dir/f'ring-split-lp-{args.model}.json'
    data=json.loads(out.read_text()) if out.exists() else dict(cap=args.cap,models={})
    assert data['cap']==args.cap
    for key in ('open fixed lengths','open collapse together','first-jump collapse together','first-jump fixed lengths'):
        seed=edge[key]
        if not seed['trajectory'][-1]['all_open'] or not seed['trajectory'][-1]['smaller_left']:
            continue
        model=Diagram(args.model,tuple(map(tuple,seed['left'])),tuple(map(tuple,seed['right'])))
        for fixed in (True,False):
            label=f'{key} {"fixed" if fixed else "free"} horizon'
            if label in data['models']:
                continue
            stage=minimize(model,seed['last'],fixed,args.cap)
            data['models'][label]=stage
            temp=out.with_suffix('.tmp')
            temp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
            temp.replace(out)
            print(label,stage['stats'],stage['iterations'],max(map(abs,stage['last']['gaps'])),flush=True)
