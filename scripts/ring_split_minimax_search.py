"""Gauge-corrected descent of higher powers of all corner mismatches in the split sector."""

import argparse
import json

from flint import arb, ctx

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, Kernel, ROOT
from ring_split_gap_monitor import GapMonitor
from ring_implicit_balance_search import fit, observables


def score(row):
    return max(map(abs, row['gaps']))


def initial(model, subset):
    survey = ROOT/'data'/f'ring-split-count-{model}.json'
    rows = json.loads(survey.read_text())['runs']
    trials = [(int(i), r) for i,r in rows.items() if r['closest'] and int(i) < subset]
    index, trial = min(trials, key=lambda p: p[1]['closest']['maxgap'])
    point = dict(trial['closest'])
    point['target'] = point['h']
    return dict(left=trial['left'], right=trial['right'], best={'closest':point}, rep=index)


def run(model, iterations, subset, region):
    ctx.prec, ctx.cap = 512, 2
    name = f'ring-split-minimax-{model}-{region}'
    output = ROOT/'data'/f'{name}.json'
    results = json.loads(output.read_text()) if output.exists() else dict(
        iterations=iterations, subset=subset, models={'seed':initial(model, subset)})
    assert results['iterations'] == iterations and results['subset'] == subset
    seed = results['models']['seed']
    d = Diagram(model, tuple(map(tuple,seed['left'])), tuple(map(tuple,seed['right'])))
    k = Kernel(d)
    b = d.left[-1][0]
    if not output.exists():
        output.write_text(json.dumps(results, indent=2, allow_nan=False)+'\n')
    prior = 'seed'
    for power in (1, 3, 5, 9):
        label = f'power {power}'
        if (STOP_DIR/'STOP.json').exists():
            raise Discovery('Candidate awaits verification')
        if 'monitored_best' in results['models'].get(label, {}):
            prior = label
            continue
        # Freeze one common scale per stage so small high powers still drive the line search.
        scale = arb(str(score(results['models'][prior]['best']['closest'])))
        def residual(kernel, data):
            values = [(g/scale)**power for g in observables(kernel, data)]
            if region == 'first-jump':
                s = data['lengths'][0,0]
                z = data['up'][0,1,1]/s
                tau = data['up'][0,1,0]-z*data['up'][0,0,0]
                values.extend([4*(z-arb('.70')), 4*(tau-arb('.84'))])
            return values
        trackers = []
        def monitored(model):
            tracker = GapMonitor(model)
            trackers.append(tracker)
            return tracker
        stage = fit((prior,output,'closest'), 'fixed horizon', iterations,
                    edge=True, target_kind=label, extra_readout=residual,
                    spin_range=(-b-.999,-b+.999),job_factory=monitored)
        stage['monitored_best'] = trackers[0].best
        # Use only points with the required pivot orientation for cross-count comparison.
        for row in (stage['start'], stage['last']):
            x = [arb(str(t)) for t in row['parameters']]
            native = k.evaluate(x, extra=True)
            rr = native['residues'][0]
            z = native['up'][0,1,1]/native['lengths'][0,0]
            tau = native['up'][0,1,0]-native['up'][0,0,0]*z
            row.update(outer=[float(-2*rr[0]),float(2*rr[-1])], z=float(z), tau=float(tau))
        del stage['history']
        stage['best']['closest'] = stage['last']
        results['models'][label] = stage
        temp = output.with_suffix('.tmp')
        temp.write_text(json.dumps(results, indent=2, allow_nan=False)+'\n')
        temp.replace(output)
        row = stage['last']
        print(model, region, power, row['outer'], score(row), row['z'], row['tau'],
              stage['stats'], flush=True)
        prior = label


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('model')
    p.add_argument('--region', choices=('open', 'first-jump'), default='open')
    p.add_argument('--iterations', type=int, default=70)
    p.add_argument('--subset', type=int, default=12)
    args = p.parse_args()
    run(args.model, args.iterations, args.subset, args.region)
