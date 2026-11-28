"""Search three- and four-finite-axis rings after pruning their exterior corners."""
import argparse
import json
from collections import Counter
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey, STOP_DIR, check_rational_point, exact_controls
from general_rod_search import Diagram, Discovery, Kernel, L, R, ROOT


OUTPUT = ROOT / 'data/ring-survivor-search.json'
SEED = 28111711


def ps_control():
    """LT (262), (266)–(270) at t=17/9, omega_1=2/3."""
    from fractions import Fraction
    kernel = Kernel(Diagram('Pomeransky–Sen’kov', (), (L,)))
    x = np.array([Fraction(v) for v in ('15/28','13/14','1/7','2/3','17/12','5/12','-15/56')])
    data = kernel.evaluate(x, extra=True)
    assert np.all(data['skew'] == 0) and np.all(data['gauges'] == 0)
    assert tuple(data['residues'][0]) == tuple(Fraction(v) for v in
        ('-2/5','-5/24','5/18','8/15','-9/10','9/10'))
    assert np.all(kernel.gaps(data['residues']) == 0)
    assert all(kernel.signatures(data,exact=True))


def ray(v):
    return tuple(v) if next(x for x in v if x) > 0 else tuple(-x for x in v)


def reflect(path):
    return tuple(ray((v[1], v[0])) for v in reversed(path))


def marked(path, k):
    """Split the k-th vertex into the two equal horizon neighbors."""
    return Diagram('ring', tuple(path[1:k+1]), tuple(path[k:-1]))


def prune(path, k):
    m = len(path)-1
    if k == 0:
        return 'nonzero terminal slope' if path[-2][0] else 'retained'
    if k == m:
        return 'nonzero terminal slope' if path[1][1] else 'retained'
    return 'two nonzero exterior slopes' if path[1][1] and path[-2][0] else 'retained'


def inventory(m, bound):
    """Enumerate the exact path parametrization in a finite component box."""
    paths = set()
    for a, b in product(range(-bound, bound+1), repeat=2):
        if m == 3:
            if a*b in (0, 2):
                paths.add((L, (1, a), ray((b, 1)), R))
        else:
            for eps in (-1, 1):
                if a*b == 1:
                    ps = range(-bound, bound+1) if b + eps == 0 else ()
                elif (b+eps) % (1-a*b) == 0:
                    ps = ((b+eps)//(1-a*b),)
                else:
                    ps = ()
                for p in ps:
                    q = 1+a*p
                    if max(abs(p), abs(q)) <= bound:
                        paths.add((L, (1, a), ray((p, q)), ray((b, 1)), R))
    reps = {min((k, path), (m-k, reflect(path))) for path in paths for k in range(m+1)}
    assert all(marked(path, k).index == 0 for k, path in reps)
    return Counter(prune(path,k) for k,path in reps), reps


MODELS = (
    Diagram('one3-a0', (), (L,R,L)), Diagram('one3-a1', (), (L,(1,1),L)),
    Diagram('split3-a0', (R,), (R,L)), Diagram('split3-a1', ((1,1),), ((1,1),L)),
    Diagram('split3-two-left', ((1,1),L), (L,)),
    Diagram('one4', (), (L,R,(1,1),L)),
    Diagram('split4', (R,(1,1)), ((1,1),L)),
    Diagram('split4-three-right', (R,), (R,(1,1),L)),
)


def chart(q):
    q = np.atleast_2d(q)
    m = (q.shape[1]-4)//3
    lengths = np.exp(q[:, :m])
    j = np.exp(q[:, m])
    ratio, h, w2 = q[:, m+1], np.exp(q[:, m+2]), q[:, m+3]
    jumps = q[:, m+4:]*lengths.repeat(2, axis=1)
    return np.column_stack((lengths, j, ratio*j, (1-h)/j-ratio*w2, w2, jumps))


def initial_lengths(diagram, rng, scalar):
    n, m = len(diagram.left), len(diagram.left)+len(diagram.right)
    if not n:
        return np.r_[rng.dirichlet(np.full(m-1, 2))*rng.uniform(.028,.105),
                     rng.uniform(.36,1.55)]
    tiny, large = ((1/3000, .5) if scalar else
                   (np.exp(rng.uniform(np.log(.004), np.log(.07))), rng.uniform(.34,1.3)))
    return np.r_[rng.dirichlet(np.full(n, 2))*tiny, rng.dirichlet(np.full(m-n, 2))*large]


def fit(survey, q, free, lo, hi, weight=0., scalar=False):
    """Every real evaluation goes through BubbleSurvey before extra objectives."""
    free = np.array(free)
    def f(y):
        y = np.atleast_2d(y)
        batch = np.broadcast_to(q, (len(y),len(q))).astype(y.dtype,copy=True)
        batch[:, free] = y
        physical = chart(batch)
        eq = survey.residual(physical, gap_weight=weight, sign_penalty=bool(weight))
        if scalar:
            data = survey.kernel.evaluate(physical)
            exterior = data['residues'][:, [0,1,-2,-1]]
            times = np.column_stack((data['up'][:,0,0], data['lo'][:,-1,0]))
            extra = np.column_stack((exterior / [-50,50,-1,1]-1,
                                     times**2/[1.99,1+1/99-.5]-1))
            eq = np.column_stack((eq,.08*extra))
        return eq
    delta = np.eye(len(free))*1j*1e-23
    result = least_squares(lambda y:f(y)[0], np.clip(q[free],lo[free],hi[free]),
                           jac=lambda y:f(y+delta).imag.T/1e-23,
                           bounds=(lo[free],hi[free]), max_nfev=survey.nfev,
                           ftol=1e-12,xtol=1e-12,gtol=1e-12,x_scale='jac')
    q = q.copy()
    q[free] = result.x
    return q, int(result.status == 0)


def trial(diagram, seed, rep, cap):
    survey = BubbleSurvey(diagram, STOP_DIR, cap)
    k = survey.kernel
    m, n = k.m, len(diagram.left)
    rng = np.random.default_rng(np.random.SeedSequence([seed,rep,MODELS.index(diagram)]))
    scalar = diagram.name == 'split3-a1' and rep % 3 == 0
    lengths = initial_lengths(diagram, rng, scalar)
    ratio = (-1 if rep % 2 else 1)*rng.uniform(.014, .075 if not n else .65)
    q = np.r_[np.log(lengths), np.log(rng.uniform(.75,1.3)), ratio, np.log(.22),
              rng.uniform(-.12,.12), rng.normal(0,.04,2*m)]
    lo = np.r_[np.log(lengths/2), np.log(.09), -2.7, np.log(1e-7), -8, np.full(2*m,-35)]
    hi = np.r_[np.log(lengths*2), np.log(3.5), 2.7, np.log(.9), 8, np.full(2*m,35)]
    # At fixed lengths, h and spin ratio solve for j1,w2 and all jumps.
    family = np.r_[m,m+3,np.arange(m+4,len(q))]
    series = []
    capped = 0
    for h in (.22,.12,.075,.044,.028,.012,.004,.001,.00025,
              *((.00006,.00001) if scalar else ())):
        q[m+2] = np.log(h)
        q, limited = fit(survey,q,family,lo,hi)
        capped += limited
        series.append((h,'continued',q.copy()))
        if h not in (.075,.044,.012,.001,.00001):
            continue
        if h >= 1/16 and not n:
            continue
        free = np.r_[np.arange(m+2), np.arange(m+3,len(q))]
        if scalar and h == .00001:
            # Freeze the target total lengths and h; allow the two jumps and spins to move.
            free = np.r_[m,m+1,m+3,np.arange(m+4,len(q))]
        joint, limited = fit(survey,q,free,lo,hi,weight=(.05,.18,.5)[rep%3],
                             scalar=scalar and h == .00001)
        capped += limited
        series.append((h,'joint',joint.copy()))
        projected, limited = fit(survey,joint,family,lo,hi)
        capped += limited
        series.append((h,'projected',projected))
    stages = []
    for h, label, point in series:
        x = chart(point)[0]
        row = survey.describe(x, label)
        if scalar and h == .00001:
            data = survey.kernel.evaluate(x)
            row['scalar_observables'] = dict(
                doubled_residues=(2*data['residues'][0, [0,1,-2,-1]]).tolist(),
                time_squares=[float(data['up'][0,0,0]**2),float(data['lo'][0,-1,0]**2)])
        if n:
            d,e = sum(x[:n]),sum(x[n:m])
            geometric = h < 1-np.sqrt(3)/2 and (e>d+h if diagram.left[0][1] else
                                                  abs(e-d)>h)
        else:
            s = sum(x[:m-1])
            geometric = (h < 1/16 and s < (np.sqrt(2)-1)/2 and
                         abs(x[m+1]) < (0.5-np.sqrt(h))*np.sqrt(max(0,.25-np.sqrt(h))))
        row.update(target=h,eligible=bool(geometric),rep=rep)
        stages.append(row)
    return stages, survey.stopchecks, capped, len(series)


def run(args):
    exact_controls()
    ps_control()
    STOP_DIR.mkdir(exist_ok=True, parents=True)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('Shared discovery requires verification.')
    result = dict(seed=args.seed, repetitions=args.repetitions, nfev=args.nfev,
                  inventory={m:dict(inventory(m,4)[0]) for m in (3,4)}, models={})
    for diagram in MODELS:
        counts = Counter()
        best, specific = {}, []
        for rep in range(args.repetitions):
            stages, evals, capped, fits = trial(diagram,args.seed,rep,args.nfev)
            counts.update(evaluations=evals, fits=fits, capped=capped)
            for row in stages:
                if 'scalar_observables' in row:
                    specific.append(row)
                if row['eligible']:
                    counts['eligible'] += 1
                if row['signed_equations']:
                    counts['signed'] += 1
                if not (row['eligible'] and row['open_rods']):
                    continue
                counts['eligible_open'] += 1
                if min(abs(v) for v in row['parameters'][len(diagram.left)+len(diagram.right):][:2]) < 1e-8:
                    continue
                counts['eligible_two_spin_open'] += 1
                for tag in ('all', 'interior' if row['target']>=.012 else 'edge'):
                    if tag not in best or row['maxgap'] < best[tag]['maxgap']:
                        best[tag] = row
        if best:
            replay = check_rational_point(diagram,best['all']['parameters'])
            assert np.allclose(replay, best['all']['gaps'], atol=2e-8,rtol=2e-8)
        result['models'][diagram.name] = dict(left=diagram.left,right=diagram.right,
                                               counts=dict(counts),best=best,scalar=specific)
        print(diagram.name,dict(counts),[v['maxgap'] for v in best.values()],flush=True)
    args.output.write_text(json.dumps(result, indent=2,allow_nan=False)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repetitions',type=int,default=4)
    parser.add_argument('--seed',type=int,default=SEED)
    parser.add_argument('--nfev',type=int,default=65)
    parser.add_argument('--output',type=Path,default=OUTPUT)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.check:
        exact_controls()
        ps_control()
        data=json.loads(args.output.read_text())
        for model in MODELS:
            for tag,row in data['models'][model.name]['best'].items():
                gaps=check_rational_point(model,row['parameters'])
                assert np.allclose(gaps,row['gaps'],atol=2e-8,rtol=2e-8)
        print('Independent exact signs and rational residual controls passed for all saved best stages.')
    else:
        run(args)
