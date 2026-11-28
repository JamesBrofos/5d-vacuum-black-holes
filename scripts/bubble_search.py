"""Two-spin, positive-length search for joint balance of five- and seven-rod spheres and rings."""

import argparse
import json
from pathlib import Path

import numpy as np
import sympy as sp

from general_rod_search import Diagram, Discovery, Kernel, ROOT, Survey, complement
from general_rod_system import Axis, GeneralRodSystem
from five_rod_system import five


MODELS = (
    Diagram('same-n0', (), ((0, 1), (-1, 1))),
    Diagram('same-n1', (), ((1, 1), (0, 1))),
    Diagram('same-q0', (), ((1, 0), (0, 1))),
    Diagram('same-q2', (), ((1, 2), (0, 1))),
    Diagram('split-00', ((1, 0),), ((0, 1),)),
    Diagram('split-01', ((1, 0),), ((1, 1),)),
    Diagram('split-11', ((1, 1),), ((1, 1),)),
    Diagram('split-12', ((1, 1),), ((2, 1),)),
)
SEVEN_MODELS = (
    Diagram('seven-2+2', ((1, 0), (1, 1)), ((1, 1), (0, 1))),
    Diagram('seven-1+3', ((1, 0),), ((1, 0), (1, 1), (0, 1))),
)
TOL = 1e-8
SUMMARY = ROOT / 'data/bubble-search.json'
STOP_DIR = ROOT / '.git/bubble-search'


class BubbleSurvey(Survey):
    def record(self, x, data, label):
        # The historical five-rod rule halts on small raw OR small relative gaps.
        # Check before signature or gauge filters and during every real solver call.
        k = self.kernel
        residues = data['residues'][0]
        raw = -residues.reshape(k.k, 2)[k.corners].sum(axis=1)
        if (np.all(data['lengths'][0] > 0) and np.all(k.expected * residues > 0)
                and np.max(np.abs(data['skew'][0, :k.k])) <= TOL
                and min(np.max(np.abs(raw)), np.max(np.abs(k.gaps(residues)))) <= TOL):
            record = dict(diagram=k.diagram.name, label=label, parameters=x.tolist(),
                          raw=raw.tolist(), relative=k.gaps(residues)[0].tolist(),
                          residues=residues.tolist())
            with self.stop.open('x') as stream:
                json.dump(record, stream, indent=2)
            raise Discovery(f'Candidate recorded in {self.stop}; halt and verify.')
        return super().record(x, data, label)


def exact_controls():
    q = sp.Rational
    ring = Kernel(Diagram('four-rod ring', (), ((0, 1),)))
    control = np.array([q(s) for s in ('9/7', '8/7', 0, '1/2', 0, 0, 0)], dtype=object)
    data = ring.evaluate(control, extra=True)
    assert np.all(data['skew'] == 0) and np.all(data['gauges'] == 0)
    assert np.all(ring.expected * data['residues'][0] > 0)
    assert np.all(ring.gaps(data['residues']) == 0) and all(ring.signatures(data, exact=True))

    for n, values in enumerate([
        ('1/6', '1/2', 0, 0, 0, 0, 0, '-1/12', 0, '1/6'),
        ('1258623/2896577', '1252125/2896577', '2285360/2896577', 0, '125/224',
         '891/8480', '8037/59360', '-7600509/23172616', '-45/1484', '298125/2896577'),
    ]):
        kernel = Kernel(MODELS[n])
        x = list(map(q, values))
        reference = five(n, *x)
        data = kernel.evaluate(np.array(x, dtype=object), extra=True)
        assert tuple(data['residues'][0]) == tuple(reference.endpoint_residues())
        assert np.all(data['skew'] == 0) and np.all(data['gauges'] == 0)
        assert np.all(kernel.expected * data['residues'][0] > 0)
        assert all(kernel.signatures(data, exact=True))
        assert max(abs(k) for k in kernel.gaps(data['residues'])[0]) > q(1, 20)
    print('Exact ring and both signed five-rod controls passed.', flush=True)


def check_rational_point(diagram, parameters):
    """Independently check signs at the exact rational point represented by printed decimals."""
    kernel = Kernel(diagram)
    x = [sp.Rational(str(v)) for v in parameters]
    m = kernel.m
    axes = [Axis(v, complement(v), x[i], *x[m+4+2*i:m+6+2*i])
            for i, v in enumerate(kernel.axes)]
    cut = len(diagram.left)
    model = GeneralRodSystem(axes[:cut], axes[cut:], x[m:m+2], x[m+2:m+4])
    assert min(model.lengths) > 0
    skew = max(map(abs, model.symmetry()))
    gauge = max(map(abs, model.lower_gauges()))
    assert max(skew, gauge) <= sp.Rational(1, 10**8)
    assert all(s * t > 0 for s, t in zip(kernel.expected, model.endpoint_residues()))
    y = sp.symbols('y')
    for i, row in enumerate(model.diagonal_spectral_residues()):
        scalar = sp.cancel(sum(r / (y - z) for r, z in zip(row, model.z)))
        numerator = sp.Poly(sp.fraction(scalar)[0], y)
        lo = model.z[i-1] if i else -sp.oo
        hi = model.z[i] if i < len(model.z) else sp.oo
        sample = hi-1 if i == 0 else lo+1 if i == len(model.z) else (lo+hi)/2
        assert numerator.count_roots(lo, hi) == 0
        assert sp.sign(scalar.subs(y, sample)) == (-1 if i == model.horizon else 1)
    pairs = np.array(model.endpoint_residues(), dtype=object).reshape(kernel.k, 2)[kernel.corners]
    return [-float((u+v) / (abs(u)+abs(v))) for u, v in pairs]


def run(args, diagrams):
    exact_controls()
    STOP_DIR.mkdir(parents=True, exist_ok=True)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('A saved candidate requires verification before a new search.')
    result = dict(seed=args.seed, repetitions=args.repetitions, nfev=args.nfev, models={})
    for index, diagram in enumerate(diagrams):
        assert diagram.index in (0, 1)
        axis_count = len(diagram.left) + len(diagram.right)
        best = None
        stats = dict(p=diagram.index, left=diagram.left, right=diagram.right,
                     trials=0, two_spin_trials=0, signed_two_spin_stages=0,
                     signed_two_spin_open=0, static_signed=0, solver_limited=0,
                     monitored_evaluations=0)
        if diagram in SEVEN_MODELS:
            stats['open_two_spins_above_005'] = 0
        for rep in range(args.repetitions):
            survey = BubbleSurvey(diagram, STOP_DIR, args.nfev)
            rng = np.random.default_rng(np.random.SeedSequence([args.seed, rep, index]))
            trial = survey.trial(rng, rep)
            stats['trials'] += 1
            stats['solver_limited'] += sum(fit['termination'] == 0 for fit in trial['fits'])
            stats['monitored_evaluations'] += survey.stopchecks
            stats['static_signed'] += trial['stages']['static']['signed_equations']
            two_spin = False
            for label in ('rotating', 'joint', 'projected'):
                stage = trial['stages'][label]
                parameters = stage['parameters']
                if not stage['signed_equations'] or min(abs(v) for v in parameters[axis_count:axis_count+2]) <= 1e-8:
                    continue
                assert stage['h'] >= .08 - 1e-12 and min(parameters[:axis_count]) >= .045 - 1e-12
                two_spin = True
                stats['signed_two_spin_stages'] += 1
                if stage['open_rods']:
                    stats['signed_two_spin_open'] += 1
                    if diagram in SEVEN_MODELS and min(abs(v) for v in parameters[axis_count:axis_count+2]) >= .05:
                        stats['open_two_spins_above_005'] += 1
                    if best is None or stage['maxgap'] < best['maxgap']:
                        best = dict(rep=rep, **stage)
            stats['two_spin_trials'] += two_spin
        if best is not None:
            gaps = check_rational_point(diagram, best['parameters'])
            assert np.allclose(gaps, best['gaps'], atol=1e-11, rtol=1e-11)
        stats['best'] = best
        result['models'][diagram.name] = stats
        print(diagram.name, stats['trials'], stats['signed_two_spin_stages'],
              None if best is None else (best['maxgap'], best['gaps']), flush=True)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seed', type=int, default=891703)
    cli.add_argument('--repetitions', type=int)
    cli.add_argument('--nfev', type=int, default=90)
    cli.add_argument('--output', type=Path)
    cli.add_argument('--seven', action='store_true', help='two seven-rod index-zero diagrams')
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    diagrams = SEVEN_MODELS if args.seven else MODELS
    if args.output is None:
        args.output = ROOT / 'data/bubble-search-seven.json' if args.seven else SUMMARY
    if args.repetitions is None:
        args.repetitions = 48 if args.seven else 128
    if args.check:
        exact_controls()
        results = json.loads(args.output.read_text())
        for d in diagrams:
            best = results['models'][d.name]['best']
            if best is not None:
                assert np.allclose(check_rational_point(d, best['parameters']), best['gaps'],
                                   atol=1e-11, rtol=1e-11)
        print('Saved minimizers passed independent exact rational rod-sign checks.')
    else:
        run(args, diagrams)
