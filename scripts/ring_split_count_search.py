"""Compare monitored native 3+1, 3+2 and 4+1 searches in identical horizon bands."""

import argparse
from collections import Counter
import json

import numpy as np

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, R, ROOT, Survey
from ring_multiscale_search import LocalKernel
from ring_survivor_search import chart

D = (2, 1)
C = (1, 1)
MODELS = (
    Diagram('seven', (R, C, D), (D,)),
    Diagram('eight-32-minus', (R, C, D), (D, C)),
    Diagram('eight-32-plus', (R, C, D), (D, (3, 1))),
    Diagram('eight-41-return', (R, C, D, C), (C,)),
    Diagram('eight-41-forward', (R, C, D, (3, 1)), ((3, 1),)),
)


class SplitSurvey(Survey):
    """Monitor every real trial and keep the best signed root in the target sector."""

    def __init__(self, model, cap):
        super().__init__(model, STOP_DIR, cap)
        self.kernel = LocalKernel(model)
        self.closest = None
        self.signed_stages = 0

    def record(self, x, data, label):
        row = super().record(x, data, label)
        if row is None or not row['signed'] or row['skew'] >= 1e-8 or row['gauge'] >= 1e-8:
            return row
        if not 0.0001 < row['h'] < 0.02:
            return row
        r = data['residues'][0]
        if -r[0] >= r[-1] or (self.closest and row['maxgap'] >= self.closest['maxgap']):
            return row
        k = self.kernel
        # Re-read at two regular points and check each entire rod before retaining a tuple.
        full = k.evaluate(x, extra=True)
        if np.max(np.abs(full['skew'])) >= 1e-8 or not all(k.signatures(full)):
            return row
        pairs = r.reshape(k.k, 2)[k.corners]
        self.closest = dict(row, raw=(-pairs.sum(axis=1)).tolist(),
                            outer=[float(-2*r[0]), float(2*r[-1])])
        self.signed_stages += 1
        return row


def start(model, rep, rng):
    m = len(model.left) + len(model.right)
    b = model.left[-1][0]
    side = (-1, 1)[rep % 2]
    target_h = (.003, .009, .018)[(rep//2) % 3]
    ratio = -b + side*rng.uniform(.015, .65)
    left_sum = np.exp(rng.uniform(np.log(.06), np.log(.8)))
    right_sum = left_sum*np.exp(rng.uniform(np.log(.025), np.log(.48)))
    lengths = np.r_[left_sum*rng.dirichlet(np.full(len(model.left), 1.4)),
                    right_sum*rng.dirichlet(np.full(len(model.right), 1.4))]
    q = np.r_[np.log(lengths), np.log(rng.uniform(.25, .8)/b), ratio, np.log(.45),
              rng.normal(0, .15), rng.normal(0, .22, 2*m)]
    # Alternating starts transfer the original seven-rod solution to distorted charts.
    if rep % 4 >= 2:
        sheet = 'negative' if side == -1 else 'positive'
        prior = json.loads((ROOT/'data'/f'ring-three-one-turn-{sheet}.json').read_text())
        row = prior['models']['.56 .72 fixed horizon .04']['last']
        x = np.array(row['parameters'], dtype=float)
        if m == 4:
            lengths = x[:4]
            jumps = x[8:].reshape(4, 2)
        elif len(model.right) == 2:
            lengths = np.r_[x[:4], x[3]*rng.uniform(.09, .75)]
            jumps = np.vstack((x[8:].reshape(4,2), [0.,0.]))
        else:
            lengths = np.r_[x[:3], x[2]*rng.uniform(.09, .75), x[3]]
            jumps = np.insert(x[8:].reshape(4,2), 3, [0.,0.], axis=0)
        q = np.r_[np.log(lengths), np.log(x[4]), ratio, np.log(target_h),
                  x[7], (jumps/lengths[:,None]).ravel()]
    return q, lengths, target_h, side


def trial(model, rep, seed, cap):
    n = MODELS.index(model)
    rng = np.random.default_rng(np.random.SeedSequence([seed, n, rep]))
    survey = SplitSurvey(model, cap)
    m = survey.kernel.m
    q, lengths, h, side = start(model, rep, rng)
    b = model.left[-1][0]
    ratio_range = sorted((-b+side*.00001, -b+side*.97))
    lo = np.r_[np.log(lengths*.03), np.log(.002/b), ratio_range[0], np.log(.0002),
               -48, np.full(2*m, -400.)]
    hi = np.r_[np.log(lengths*9), np.log(5/b), ratio_range[1], np.log(.95),
               48, np.full(2*m, 400.)]
    family = np.r_[m, m+3, np.arange(m+4, len(q))]
    free = np.r_[np.arange(m), m+1, family]
    stats = Counter()

    def solve(q, indices, weight):
        p, result = survey.fit(q, indices, lo, hi, chart, weight, bool(weight))
        stats['fits'] += 1
        stats['capped'] += int(result['termination'] == 0)
        survey.monitor(chart(p)[0], survey.kernel.evaluate(chart(p)))
        return p

    for hh in ((.45,.17,.054,.024,h) if rep%4 < 2 else (h,)):
        q[m+2] = np.log(hh)
        q = solve(q, family, 0.)
    for weight in (.035, .18, .65):
        q = solve(q, free, weight)
        q = solve(q, family, 0.)
    return dict(left=model.left, right=model.right, h=h, closest=survey.closest,
                stats=dict(stats, monitored=survey.stopchecks, improvements=survey.signed_stages))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model', choices=[m.name for m in MODELS])
    parser.add_argument('--count', type=int, default=12)
    parser.add_argument('--cap', type=int, default=100)
    parser.add_argument('--seed', type=int, default=28112036)
    args = parser.parse_args()
    model = next(m for m in MODELS if m.name == args.model)
    output = ROOT/'data'/f'ring-split-count-{model.name}.json'
    settings = dict(cap=args.cap, seed=args.seed)
    data = json.loads(output.read_text()) if output.exists() else dict(settings=settings, runs={})
    assert data['settings'] == settings
    STOP_DIR.mkdir(exist_ok=True)
    for rep in range(args.count):
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Discovery requires verification.')
        if str(rep) in data['runs']:
            continue
        row = trial(model, rep, args.seed, args.cap)
        data['runs'][str(rep)] = row
        temp = output.with_suffix('.tmp')
        temp.write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
        temp.replace(output)
        print(model.name, rep, row['stats'], row['closest'] and row['closest']['maxgap'], flush=True)


if __name__ == '__main__':
    main()
