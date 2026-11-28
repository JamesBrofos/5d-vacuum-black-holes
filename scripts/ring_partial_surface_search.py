"""Descend the third raw or normalized gap while retaining two exact balance equations."""
import argparse
from itertools import combinations
import json
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx
import numpy as np

from general_rod_search import Diagram, ROOT
from ring_gauge_continuation import GaugeContinuation, unpack
from ring_implicit_balance_search import observables, summary
from ring_partial_balances import OUTPUT as INITIAL
from split_ring_interval_control import positive_on_rods


OUTPUT = ROOT / 'data/ring-partial-surface-search.json'


def parameters(u):
    v = [a.exp() for a in u[:-1]]
    return v[:-1], v[-1], arb('.025') * (u[-1].exp() - (-u[-1]).exp())


def equations(k, data, pair):
    gauges = list(data['gauges'][0])
    gaps = observables(k, data)
    return gauges + [gaps[i] for i in pair]


def jacobian(job, y, u, pair, raw_objective, cols):
    k = job.kernel
    z = [*y, *u]
    remain = next(i for i in range(k.m) if i not in pair)
    result = []
    for i in cols:
        jet = [arb_series([v, int(i == j)]) for j, v in enumerate(z)]
        p = parameters(jet[len(y):])
        d = k.evaluate(unpack(jet[:len(y)], *p))
        pivot = 2*k.corners[remain]
        last = (-sum(d['residues'][0, pivot:pivot+2]) if raw_objective
                else observables(k, d)[remain])
        result.append([v[1] for v in [*equations(k, d, pair), last]])
    return arb_mat(result).transpose()


def correct(job, y, u, pair, dep):
    n = len(y)
    cols = [*range(n), *(n+i for i in dep)]
    for _ in range(12):
        d, raw, gaps, signs = job.evaluate(y, parameters(u))
        vals = equations(job.kernel, d, pair)
        norm = max(abs(v) for v in vals)
        if norm < arb('1e-42'):
            if not signs or any(abs(v) > arb('1e-29') for v in d['skew'][0].flat):
                raise ValueError('Outside physical branch.')
            positive_on_rods(job.kernel, d)
            return y, u, raw, gaps
        J = jacobian(job, y, u, pair, False, cols)
        block = arb_mat([[J[i,j] for j in range(len(cols))] for i in range(len(cols))])
        dx = block.solve(arb_mat([[v] for v in vals]))
        for j in range(8):
            new_y = [(v - dx[i,0]/2**j).mid() for i,v in enumerate(y)]
            new_u = u.copy()
            for i, col in enumerate(dep):
                new_u[col] = (u[col] - dx[n+i,0]/2**j).mid()
            new_d = job.evaluate(new_y, parameters(new_u))[0]
            if max(abs(v) for v in equations(job.kernel, new_d, pair)) < norm:
                y, u = new_y, new_u
                break
        else:
            break
    raise ArithmeticError('Partial balance correction stalled.')


def fit(key, source, varying_h, raw_objective, iterations):
    d = json.loads(source.read_text())['models'][key]
    row = d['best']['closest']
    model = Diagram(key, tuple(map(tuple,d['left'])), tuple(map(tuple,d['right'])))
    job = GaugeContinuation(model)
    k = job.kernel
    pair = d['target_kind']
    remain = next(i for i in range(k.m) if i not in pair)
    x = [arb(str(a)) for a in row['parameters']]
    y = [x[k.m], x[k.m+3], *x[k.m+4:]]
    u = [*(v.log() for v in x[:k.m]), arb(row['h']).log(), (x[k.m+1]/(arb('.05')*x[k.m])).asinh()]
    n = len(y)
    constraints=len(pair)
    assert k.m==constraints+1
    num = n+constraints
    modes = [i for i in range(len(u)) if varying_h or i != k.m]
    def tangent(y,u):
        J = jacobian(job,y,u,pair,raw_objective,range(n+len(u)))
        fy = arb_mat([[J[i,j] for j in range(n)] for i in range(n)])
        fu = arb_mat([[J[i,n+j] for j in range(len(u))] for i in range(n)])
        T = -fy.solve(fu)
        gy = arb_mat([[J[i,j] for j in range(n)] for i in range(n,num+1)])
        gu = arb_mat([[J[i,n+j] for j in range(len(u))] for i in range(n,num+1)])
        D = gu + gy*T
        slope = np.array([[float(D[i,j]) for j in modes] for i in range(k.m)])
        cols = max(combinations(range(len(modes)),constraints),
                   key=lambda c:abs(np.linalg.det(slope[:constraints,c])))
        return T, slope, [modes[i] for i in cols]
    _,_,dep = tangent(y,u)
    y,u,raw,gaps = correct(job,y,u,pair,dep)
    history = []
    trust = .3
    reason = 'iteration cap'
    start = summary(y,parameters(u),raw,gaps)
    for it in range(iterations+1):
        T,slope,dep = tangent(y,u)
        # Orthogonal projection onto the tangent space of the partial balances.
        g = slope[-1]
        normal=slope[:constraints].T
        direction = g - normal @ np.linalg.lstsq(normal,g,rcond=1e-13)[0]
        grad = np.linalg.norm(direction)
        v = float(raw[remain] if raw_objective else gaps[remain])
        seed = summary(y,parameters(u),raw,gaps)
        if it%5 == 0 or it==iterations:
            history.append(dict(h=float(seed['h']),raw=float(raw[remain]),gap=float(gaps[remain]),
                                gradient_norm=grad))
        if it==iterations or grad<1e-15:
            if grad<1e-15:
                reason='small tangent gradient'
            break
        step = -v*direction/(grad*grad)
        step *= min(1,trust/max(abs(step)))
        du = np.zeros(len(u))
        du[modes] = step
        for j in range(13):
            delta=[arb(str(float(t)/2**j)) for t in du]
            new_u=[a+b for a,b in zip(u,delta)]
            ell,h,ratio=parameters(new_u)
            if (min(ell)<arb('1e-23') or max(ell)>arb(15) or h<arb('1e-11')
                or h>arb('.5') or abs(ratio)>arb(14)):
                job.stats['range_rejections']+=1
                continue
            dy=T*arb_mat([[t] for t in delta])
            try:
                yy,uu,rr,gg=correct(job,[a+dy[i,0] for i,a in enumerate(y)],new_u,pair,dep)
            except (ArithmeticError,ValueError,ZeroDivisionError):
                job.stats['correction_rejections']+=1
                continue
            vnew = float(rr[remain] if raw_objective else gg[remain])
            if vnew*v < 0:
                # Record both signs before returning to a parametrized local crossing.
                # The full discovery monitor remains active on every actual point.
                raise RuntimeError(f'Sign crossing on partial surface, {key}: {seed} to {summary(yy,parameters(uu),rr,gg)}')
            if abs(vnew) < abs(v)*(1-2e-13):
                y,u,raw,gaps=yy,uu,rr,gg
                trust=min(.8,trust*1.3) if j<2 else max(.015,trust*.8)
                job.stats['accepted']+=1
                break
            job.stats['descent_rejections']+=1
        else:
            trust*=.25
            if trust<1e-6:
                reason='line search stalled'
                break
    return dict(left=model.left,right=model.right,target_kind=pair,varying_h=varying_h,
                raw_objective=raw_objective,stats=dict(job.stats),reason=reason,
                start=start,best={'closest':seed},history=history)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--iterations',type=int,default=45)
    p.add_argument('--output',type=Path,default=OUTPUT)
    p.add_argument('--source',type=Path,default=INITIAL)
    p.add_argument('--keys',nargs='+',default=['0-0-one3-fixed horizon','1-0-one3-fixed horizon',
                                               '4-one3','5-one3'])
    args=p.parse_args()
    ctx.prec,ctx.cap=512,2
    result=dict(iteration_cap=args.iterations,models={})
    for raw in (True,False):
        for varying_h in (False,True):
            for key in args.keys:
                d=fit(key,args.source,varying_h,raw,args.iterations)
                name=f'{key}-{"free" if varying_h else "fixed"}-{"raw" if raw else "relative"}'
                result['models'][name]=d
                args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
                row=d['best']['closest']
                print(name,d['stats'],d['reason'],float(row['h']),row['raw'],row['gaps'],flush=True)


if __name__=='__main__':
    main()
