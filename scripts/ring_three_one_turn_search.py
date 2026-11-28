"""Target the first two native jump readings in the surviving winding-two seven-rod chart."""
import argparse
import json

from flint import arb, ctx

from bubble_search import STOP_DIR
from general_rod_search import Diagram, Discovery, Kernel, ROOT
from ring_gauge_continuation import GaugeContinuation
from ring_implicit_balance_search import fit, observables, summary
from split_ring_interval_control import positive_on_rods


def readings(data):
    upper = data['up'][0]
    jump = upper[1, 1] / data['lengths'][0, 0]
    time = upper[1, 0] - upper[0, 0] * jump
    return jump, time


def run(sheet, cap):
    prior = ROOT / 'data' / 'ring-split-winding-three.json'
    models = json.loads(prior.read_text())['runs']
    index = '2,-1,-1' if sheet == 'negative' else '2,-1,0'
    entry = models[index]
    row = dict(entry['best']['interior'])
    row['target'] = row['h']
    model = Diagram('targeted three plus one', tuple(map(tuple, entry['left'])),
                    tuple(map(tuple, entry['right'])))
    kernel = Kernel(model)
    seed_evaluations = 0
    if sheet == 'positive':
        driver = GaugeContinuation(model)
        physical = [arb(str(v)) for v in row['parameters']]
        size = kernel.m
        params = (physical[:size], arb(str(row['h'])), arb('-1.999'))
        guess = [physical[size], physical[size+3], *physical[size+4:]]
        y, native, raw, gaps, signed = driver.correct(guess, params)
        assert signed and all(abs(v)<arb('1e-26') for v in native['skew'][0].flat)
        positive_on_rods(kernel, native)
        row = summary(y, params, raw, gaps)
        seed_evaluations = driver.stats['monitored']
    seeds = ROOT / '.git' / f'rings-three-one-turn-{sheet}-seeds.json'
    seeds.write_text(json.dumps({'models': {index: dict(left=entry['left'], right=entry['right'],
                                                        best={'closest': row})}}))
    output = ROOT / 'data' / f'ring-three-one-turn-{sheet}.json'
    data = json.loads(output.read_text()) if output.exists() else dict(cap=cap, models={})
    assert data['cap'] == cap
    data['seed_evaluations'] = seed_evaluations
    ratios = (-2.999, -2.000001) if sheet == 'negative' else (-1.999999, -1.001)
    for target_z, target_tau in (('.56', '.72'), ('.73', '.86'), ('.88', '.94')):
        for mode in ('fixed horizon', 'free horizon'):
            start = (index, seeds, 'closest')
            for weight in ('.04', '.4', '2.5'):
                key = ' '.join([target_z, target_tau, mode, weight])
                if (STOP_DIR / 'STOP.json').exists():
                    raise Discovery('Shared candidate awaits verification')
                if key not in data['models']:
                    def residual(kernel, native):
                        z, tau = readings(native)
                        return [z-arb(target_z), tau-arb(target_tau),
                                *[arb(weight)*g for g in observables(kernel, native)]]
                    fit_data = fit(start, mode, cap, True, target_kind='winding-two minus turn',
                                   extra_readout=residual, fixed_ratio=-2 if sheet == 'zero' else None,
                                   spin_range=ratios, horizon_range=(.001, .0199))
                    for point in [fit_data['start'], fit_data['last'], fit_data['best']['closest']]:
                        values = list(map(float, point['parameters']))
                        # Original angular/time jumps of A and the left exterior.
                        native = kernel.evaluate([arb(n) for n in point['parameters']])
                        z, tau = readings(native)
                        point.update(first_jump=float(z), first_time=float(tau),
                                     relative_spin=values[5]/values[4])
                    data['models'][key] = fit_data
                    output.write_text(json.dumps(data, indent=2, allow_nan=False)+'\n')
                    last = fit_data['last']
                    print(key, last['first_jump'], last['first_time'], last['relative_spin'],
                          float(last['h']), max(map(abs,last['gaps'])), fit_data['stats'], flush=True)
                start = (key, output, 'closest')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sheet', choices=('zero', 'positive', 'negative'), required=True)
    parser.add_argument('--cap', type=int, default=65)
    args = parser.parse_args()
    ctx.prec, ctx.cap = 512, 2
    run(args.sheet, args.cap)
