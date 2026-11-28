"""Search full native split charts inside the common-horizon-spin cancellation interval."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from bubble_search import BubbleSurvey, STOP_DIR, exact_controls
from general_rod_search import Diagram, Discovery, R
from ring_multiscale_search import LocalKernel
from ring_survivor_search import chart, ps_control


def layout(b, kind):
    v = (b, 1)
    if kind == 'six':
        return Diagram(f'six b={b}', (R, v), (v,))
    if kind == 'three-left':
        return Diagram(f'three left b={b}', (R, (b + 1, 1), v), (v,))
    return Diagram(f'two each b={b}', (R, v), (v, (b - 1, 1)))


def trial(model, b, rep, args):
    survey = BubbleSurvey(model, STOP_DIR, args.cap)
    survey.kernel = LocalKernel(model)
    m = survey.kernel.m
    seed = np.random.SeedSequence([args.seed, b, rep, len(model.left), m])
    rng = np.random.default_rng(seed)
    d = np.exp(rng.uniform(np.log(.08), np.log(.85)))
    e = d*np.exp(rng.uniform(np.log(.025), np.log(.55)))
    left = rng.dirichlet(np.ones(len(model.left)))*d
    right = rng.dirichlet(np.ones(len(model.right)))*e
    lengths = np.r_[left, right]
    # Work separately on the two sides of zero projected spin.
    shift = 1 if rep % 2 else -1
    lo_ratio, hi_ratio = sorted((-b-shift*.44, -b-shift*.018))
    rho = rng.uniform(lo_ratio, hi_ratio)
    target_h = (.00125, .00375, .0125)[rep % 3]
    q = np.r_[np.log(lengths), np.log(rng.uniform(.28,.9)), rho, np.log(.38),
              rng.normal(0,.05), rng.normal(0,.12,2*m)]
    lo = np.r_[np.log(lengths*.06), np.log(.01), lo_ratio, np.log(.0002), -8, np.full(2*m,-90.)]
    hi = np.r_[np.log(lengths*4), np.log(2.4), hi_ratio, np.log(.95), 8, np.full(2*m,90.)]
    family = np.r_[m, m+3, np.arange(m+4,len(q))]
    stats = Counter()
    best = {}
    def dofit(initial, free, weight, label):
        p, info = survey.fit(initial, free, lo, hi, chart, weight, bool(weight))
        stats['fits'] += 1
        stats['capped'] += info['termination'] == 0
        row = survey.describe(chart(p)[0], label)
        row['target'] = row['h']
        if row['signed_equations'] and row['open_rods']:
            stats['signed open'] += 1
            key = 'target region' if .00019 < row['h'] < .0200 else 'continuation'
            if key not in best or row['maxgap'] < best[key]['maxgap']:
                best[key] = row
        return p
    for h in (.38, .15, .053, .019, target_h):
        q[m+2] = np.log(h)
        q = dofit(q, family, 0., 'fixed-geometry continuation')
    free = np.r_[np.arange(m+2), np.arange(m+3,len(q))]
    for weight in (.07,.45):
        p = dofit(q, free, weight, 'fixed-horizon conical fit')
        q = dofit(p, family, 0., 'projection to the physical equations')
    stats['monitored'] = survey.stopchecks
    return dict(params=dict(lengths=lengths.tolist(),ratio=rho,h=target_h,
                            spin_range=[lo_ratio,hi_ratio]),stats=dict(stats),best=best)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kind', choices=('six','three-left','two-each'), required=True)
    parser.add_argument('--count', type=int, default=6)
    parser.add_argument('--seed', type=int, default=28111851)
    parser.add_argument('--cap', type=int, default=110)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    exact_controls()
    ps_control()
    settings = {k:v for k,v in vars(args).items() if k != 'output'}
    out = json.loads(args.output.read_text()) if args.output.exists() else dict(settings=settings,models={})
    assert out['settings'] == settings
    for rep in range(args.count):
        for b in (1,2,3):
            if (STOP_DIR/'STOP.json').exists():
                raise Discovery('Shared candidate awaits verification')
            key = f'{b}-{rep}'
            if key in out['models']:
                continue
            out['models'][key] = trial(layout(b,args.kind),b,rep,args)
            args.output.write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
            print(key, out['models'][key]['stats'],flush=True)
