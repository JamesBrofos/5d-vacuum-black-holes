"""Continue split-ring two-spin data to a positive-horizon window below 9-4 sqrt(5)."""

import argparse
import json
from pathlib import Path

import numpy as np

from bubble_search import BubbleSurvey, MODELS, ROOT, STOP_DIR, check_rational_point
from general_rod_search import Discovery


DIAGRAM = next(d for d in MODELS if d.name == 'split-11')
HORIZONS = (.86, .62, .42, .26, .15, .09, .05, .032, .015)
LOW = HORIZONS[-3:]


def unpack(coords):
    lengths = np.exp(coords[:, :2])
    radius = np.exp(coords[:, 2:3])
    theta = coords[:, 3]
    direction = np.stack([np.cos(theta), np.sin(theta)], axis=1)
    normal = np.stack([-direction[:, 1], direction[:, 0]], axis=1)
    h = np.exp(coords[:, 4:5])
    velocity = (1-h)*direction/radius + coords[:, 5:6]*normal
    return np.column_stack([lengths, radius*direction, velocity, coords[:, 6:]])


def run(args):
    STOP_DIR.mkdir(parents=True, exist_ok=True)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('A saved candidate requires verification before a new search.')
    assert DIAGRAM.index == 0
    log = np.log
    counts = dict(attempts=0, fits=0, solver_limited=0, monitored_evaluations=0,
                  signed_two_spin=0, open_two_spin=0, trials_with_open_two_spin=0)
    counts['window'] = {str(h): dict(trials=0, signed_two_spin=0, open_two_spin=0)
                        for h in LOW}
    counts['open_length_orderings'] = dict(left_shorter=0, right_shorter=0, equal=0)
    best = None
    best_eligible = None
    eligible_by_order = {'left_shorter': 0, 'right_shorter': 0, 'equal': 0}
    smallest_h = None
    caps = np.array([log(.35), log(.35), log(3), 2*np.pi, log(1.6), 4., 5., 5., 5., 5.])
    floors = np.array([log(.012), log(.012), log(.05), -2*np.pi, log(.015), -4., -5., -5., -5., -5.])
    for rep in range(args.repetitions):
        rng = np.random.default_rng(np.random.SeedSequence([args.seed, rep]))
        survey = BubbleSurvey(DIAGRAM, STOP_DIR, args.nfev)
        fits = []

        def fit(q, free, bounds, transform, weight=0., signs=False):
            result, info = survey.fit(q, free, *bounds, transform, weight=weight, signs=signs)
            fits.append(info)
            return result

        any_open = False

        def record(x, label, target=None):
            nonlocal best, best_eligible, any_open, smallest_h
            row = survey.describe(x, label)
            if min(abs(j) for j in x[2:4]) <= 1e-8 or not row['signed_equations']:
                return
            if row['h'] > .05 + 1e-10 or row['h'] < .015 - 1e-10:
                return
            counts['signed_two_spin'] += 1
            if target is not None:
                counts['window'][str(target)]['signed_two_spin'] += 1
            if row['open_rods']:
                counts['open_two_spin'] += 1
                any_open = True
                if target is not None:
                    counts['window'][str(target)]['open_two_spin'] += 1
                order = 'left_shorter' if x[0] < x[1] else 'right_shorter' if x[1] < x[0] else 'equal'
                counts['open_length_orderings'][order] += 1
                d, e = x[:2]
                h = row['h']
                z = h + d + e
                # Necessary conditions in bubble-split-ring.md and the earlier
                # five-rod length-energy bound. Only stratify; always monitor all points.
                if (2*(h+d)*(h+e) < (1-h)*z*np.sqrt(d*e) and
                        h+3*(2*h+d+e) <= 1 and h < 9-4*np.sqrt(5)):
                    eligible_by_order[order] += 1
                    if best_eligible is None or row['maxgap'] < best_eligible['maxgap']:
                        best_eligible = dict(rep=rep, **row)
                if best is None or row['maxgap'] < best['maxgap']:
                    best = dict(rep=rep, **row)
                if smallest_h is None or row['h'] < smallest_h['h']:
                    smallest_h = dict(rep=rep, **row)

        # The two length coordinates are drawn independently of the angle and
        # then exchanged on alternate starts to represent either ordering.
        lengths = np.sort(np.exp(rng.uniform(log(.015), log(.24), size=2)))
        if rep % 4 >= 2:
            lengths = np.array([np.exp(rng.uniform(log(.0125), log(.022))),
                                np.exp(rng.uniform(log(.21), log(.275)))])
        if rep % 2:
            lengths = lengths[::-1]
        physical = np.zeros(10)
        physical[:2] = lengths
        if rep % 3:
            physical[[7, 9]] = rng.uniform(-1., 1., 2) * lengths
        identical = lambda z: z
        physical = fit(physical, [7, 9], (np.full(10, -5.), np.full(10, 5.)), identical)
        angle = rng.uniform(-np.pi, np.pi)
        q = np.r_[log(lengths), log(.4), angle, log(.86), rng.uniform(-.3,.3), physical[6:]]
        for h in HORIZONS:
            q[4] = log(h)
            q = fit(q, [2, 5, 6, 7, 8, 9], (floors, caps), unpack)
            if h in LOW:
                counts['window'][str(h)]['trials'] += 1
                record(unpack(q[None, :])[0], 'fixed h', h)

        # The final two fits vary the lengths, spin angle and the horizon
        # inside the small window, then solve the unbalanced equations again.
        low_caps = caps.copy()
        low_caps[4] = log(.05)
        if rep % 3 == 2:
            q[3] += rng.uniform(-.5, .5)
        q = fit(q, np.arange(10), (floors,low_caps), unpack, weight=(.15,.5,1.)[rep%3], signs=True)
        record(unpack(q[None, :])[0], 'joint')
        q = fit(q, [2,5,6,7,8,9], (floors, low_caps), unpack)
        record(unpack(q[None, :])[0], 'projected')
        counts['trials_with_open_two_spin'] += any_open
        counts['monitored_evaluations'] += survey.stopchecks
        counts['fits'] += len(fits)
        counts['solver_limited'] += sum(f['termination'] == 0 for f in fits)
        counts['attempts'] += 1
    for data in (best, best_eligible, smallest_h):
        if data is not None:
            gaps = check_rational_point(DIAGRAM, data['parameters'])
            assert np.allclose(gaps, data['gaps'], atol=1e-10, rtol=1e-10)
    result = dict(seed=args.seed, repetitions=args.repetitions, nfev=args.nfev,
                  summary=counts, best=best, smallest_h=smallest_h,
                  length_eligible_open_stages=eligible_by_order, best_length_eligible=best_eligible)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False)+'\n')
    print(counts, 'best', None if best is None else best['maxgap'], flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seed', type=int, default=1147312)
    cli.add_argument('--repetitions', type=int, default=96)
    cli.add_argument('--nfev', type=int, default=95)
    cli.add_argument('--output', type=Path, default=ROOT/'data/bubble-search-split-ring.json')
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    if args.check:
        saved = json.loads(args.output.read_text())
        for key in ('best', 'best_length_eligible', 'smallest_h'):
            row = saved[key]
            if row is not None:
                assert np.allclose(check_rational_point(DIAGRAM, row['parameters']), row['gaps'],
                                   atol=1e-10, rtol=1e-10)
        print('Saved low-horizon controls passed independent exact rational rod-sign checks.')
    else:
        run(args)
