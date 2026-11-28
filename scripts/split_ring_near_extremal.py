"""Continue both spins on unequal-length split five-rod rings towards h=0."""

import argparse
import json
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

from bubble_search import BubbleSurvey, ROOT, STOP_DIR, check_rational_point
from bubble_split_ring_search import DIAGRAM
from general_rod_search import Discovery

OUTPUT = ROOT / 'data/split-ring-near-extremal.json'
PREVIOUS = ROOT / 'data/bubble-search-split-ring.json'
TARGETS = (.015, .008, .004, .002, .001, .0005, .00025, .000125, .0000625,
           .00003125, .000015625, .0000078125, .00000390625)
# Both members have strictly positive length at every target.
FAMILIES = {
    'fixed moderately unequal': (.065, .145, 0., 0.),
    'fixed widely unequal': (.0149, .235, 0., 0.),
    'one shrinking': (.038, .17, .5, 0.),
    'both shrinking': (.036, .145, .5, .25),
    'short rod proportional to h': (.066, .19, 1., 0.),
    'nearly equal': (.084, .084, 0., 0.),
}
RATIOS = (-1.02, -.91, -.72, -1.22, .48, 1.15)


def chart(y, d, e, h, ratio):
    """Given j2/j1 and h, w1 is fixed by the mass relation."""
    j1, w2, f0, f1, g0, g1 = np.asarray(y).T
    return np.stack(np.broadcast_arrays(d, e, j1, ratio*j1, (1-h)/j1-ratio*w2,
                                        w2, d*f0, d*f1, e*g0, e*g1), axis=-1)


def initial(saved):
    x = np.array(saved['parameters'])
    if x[2] < 0:
        x[[2, 3, 4, 5, 6, 8]] *= -1
    return x[3]/x[2], x[[2, 5, 6, 7, 8, 9]] / [1, 1, x[0], x[0], x[1], x[1]]


def eligible(d, e, h):
    return (h + 3*(2*h+d+e) <= 1 and h < 9-4*np.sqrt(5) and
            2*(h+d)*(h+e) < (1-h)*(h+d+e)*np.sqrt(d*e))


def fit(survey, previous, d, e, h, ratio, tie=0):
    def residual(y):
        if not tie:
            return survey.residual(chart(y, d, e, h, ratio))
        vals = np.atleast_2d(y)
        x = chart(vals[:, :6], d, e, h, vals[:, 6])
        equations = survey.residual(x, gap_weight=1)
        return np.column_stack([equations[:, :-2], equations[:, -2] + tie*equations[:, -1]])
    step = 1e-24
    delta = 1j*step*np.eye(len(previous))
    lo = [.012, -8, -12, -12, -12, -12]
    hi = [3, 8, 12, 12, 12, 12]
    if tie:
        lo.append(-2.5)
        hi.append(-.45)
    opt = least_squares(lambda y: residual(y)[0], np.clip(previous, lo, hi),
                        jac=lambda y: residual(y+delta).imag.T/step, x_scale='jac',
                        bounds=(lo, hi), max_nfev=survey.nfev, ftol=2e-13,
                        gtol=2e-13, xtol=2e-13)
    return opt.x


def lengths(family, h, reverse):
    a, b, pa, pb = FAMILIES[family]
    d, e = a*(h/TARGETS[0])**pa, b*(h/TARGETS[0])**pb
    if family == 'nearly equal':
        # The necessary pressure inequality permits an asymmetry of order sqrt(h).
        e += 1.9*np.sqrt(h)
    return (e, d) if reverse else (d, e)


def trace(survey, saved, family, reverse, ratio):
    tie = 1 if ratio == 'opposite gaps' else -1 if ratio == 'equal gaps' else 0
    ratio = -1. if tie else ratio
    start_ratio, y = initial(saved)
    original = np.array(saved['parameters'][:2])
    wanted = np.array(lengths(family, TARGETS[0], reverse))
    # Move lengths and spin direction on-shell before continuing the horizon.
    for t in np.linspace(0, 1, 8)[1:]:
        d, e = original**(1-t) * wanted**t
        r = (1-t)*start_ratio + t*ratio
        y = fit(survey, y, d, e, TARGETS[0], r)
    if tie:
        y = np.r_[y, ratio]
    for h in TARGETS:
        d, e = lengths(family, h, reverse)
        y = fit(survey, y, d, e, h, ratio, tie=tie)
        actual_ratio = y[-1] if tie else ratio
        label = 'equal-magnitude corner gaps' if tie else 'fixed spin ratio'
        row = survey.describe(chart(y[:6], d, e, h, actual_ratio), label)
        yield h, row


def run(args):
    STOP_DIR.mkdir(parents=True, exist_ok=True)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('A shared candidate requires interval verification.')
    previous = json.loads(PREVIOUS.read_text())
    survey = BubbleSurvey(DIAGRAM, STOP_DIR, args.nfev)
    summary = {}
    by_h = {str(h): Counter() for h in TARGETS}
    closest = {}
    for family in FAMILIES:
        for reverse in (False, True):
            order = 'right' if reverse else 'left'
            for ratio in (*RATIOS, 'opposite gaps', 'equal gaps'):
                key = ('smallest_h' if isinstance(ratio, float) and ratio > 0 else
                       'best' if ratio in (-.72, -1.22) else 'best_length_eligible')
                saved = previous[key]
                counted = Counter()
                for target, row in trace(survey, saved, family, reverse, ratio):
                    d, e = row['parameters'][:2]
                    qualifies = eligible(d, e, row['h'])
                    for counter in (by_h[str(target)], counted):
                        counter['attempts'] += 1
                        counter['eligible_lengths'] += int(qualifies)
                        counter['signed_equations'] += int(row['signed_equations'])
                        counter['open'] += int(bool(row['open_rods']))
                        counter['eligible_open'] += int(qualifies and bool(row['open_rods']))
                    if qualifies and row['open_rods']:
                        info = dict(family=family, shorter=order, track=ratio,
                                    target_h=target, **row)
                        for key in ('all', f'h={target}', f'{family}, {order} shorter'):
                            if key not in closest or info['maxgap'] < closest[key]['maxgap']:
                                closest[key] = info
                summary[f'{family}, {order} shorter, j2/j1={ratio}'] = counted
            print(family, order, 'finished', survey.stopchecks, flush=True)
    assert closest
    checked = {}
    for key in ('all', next(f'h={h}' for h in reversed(TARGETS) if f'h={h}' in closest)):
        row = closest[key]
        gaps = check_rational_point(DIAGRAM, row['parameters'])
        assert np.allclose(gaps, row['gaps'], atol=2e-8, rtol=2e-8)
        checked[key] = gaps
    result = dict(nfev=args.nfev, monitored=survey.stopchecks, horizons=by_h,
                  tracks=summary, closest=closest, rational_check=checked)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False)+'\n')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--nfev', type=int, default=80)
    cli.add_argument('--output', type=Path, default=OUTPUT)
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    if args.check:
        result = json.loads(args.output.read_text())
        for key, gaps in result['rational_check'].items():
            row = result['closest'][key]
            assert np.allclose(check_rational_point(DIAGRAM, row['parameters']),
                               gaps, atol=2e-10, rtol=2e-10)
        print('Independent exact rational open-rod and endpoint controls passed.')
    else:
        run(args)
