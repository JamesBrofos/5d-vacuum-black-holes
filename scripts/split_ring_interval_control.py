"""Certify a local unbalanced six-gauge root and enclose all LT residuals with Arb."""

import argparse
import json
from math import comb
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, arb_series, ctx

from bubble_search import STOP_DIR
from general_rod_search import Discovery, Kernel
from split_ring_near_extremal import DIAGRAM, OUTPUT


def pack(y, d, e, h, ratio):
    j1, w2, f0, f1, g0, g1 = y
    x = np.empty((1, 10), dtype=object)
    for i, value in enumerate((d, e, j1, ratio*j1, (1-h)/j1-ratio*w2,
                               w2, f0, f1, g0, g1)):
        x[0, i] = value
    return x


def positive_on_rods(kernel, data):
    """Homogenize each numerator on the bounded or semi-infinite rod."""
    poles = data['z'][0]
    diagonals = data['mats'][0, :kernel.k, :, 2, 2].T
    for rod, values in enumerate(diagonals):
        low = poles[max(0, rod-1)]-poles
        high = (poles[rod]-poles if 0 < rod < kernel.k
                else np.full(kernel.k, -1 if rod == 0 else 1))
        coefficients = [arb(0) for _ in range(kernel.k)]
        for i, residue in enumerate(values):
            poly = [residue]
            for j in range(kernel.k):
                if i != j:
                    poly = np.convolve(poly, [low[j], high[j]]).tolist()
            coefficients = [a+b for a, b in zip(coefficients, poly)]
        sign = (-1)**(kernel.k-rod) * (-1 if rod == kernel.horizon else 1)
        bern = [sign*c/comb(kernel.k-1,i) for i,c in enumerate(coefficients)]
        if not all(c > 0 for c in bern):
            raise ValueError(f'Strict Bernstein coefficient test inconclusive on rod {rod}.')


def certify(row):
    kernel = Kernel(DIAGRAM)
    if (STOP_DIR/'STOP.json').exists():
        raise Discovery('A shared candidate requires interval verification first.')
    ctx.prec, ctx.cap = 384, 2
    original = [arb(str(v)) for v in row['parameters']]
    d, e = original[:2]
    h = arb(str(row['target_h']))
    # For a variable-ratio search track, take the exact quotient of the two
    # printed spin parameters. The fixed-ratio certification uses its input ratio.
    track = row.get('track', row.get('ratio'))
    ratio = arb(str(track)) if isinstance(track, float) else original[3]/original[2]
    params = d, e, h, ratio
    center = [original[i].mid() for i in [2, 5, 6, 7, 8, 9]]

    def evaluate(y):
        data = kernel.evaluate(pack(y, *params), extra=True)
        # Retain the historical stop test at every real point considered in refinement.
        residues = data['residues'][0]
        raw = [-residues[2*i]-residues[2*i+1] for i in kernel.corners]
        relative = [g/(abs(residues[2*i])+abs(residues[2*i+1]))
                    for i,g in zip(kernel.corners,raw)]
        if (all(s*r > 0 for s,r in zip(kernel.expected, residues)) and
                all(ell > 0 for ell in data['lengths'][0]) and
                all(abs(s) <= arb('1e-8') for s in data['skew'][0,:kernel.k].flat) and
                any(all(abs(g) <= arb('1e-8') for g in pair) for pair in (raw, relative))):
            with (STOP_DIR/'STOP.json').open('x') as stream:
                json.dump(dict(label='Arb refinement', parameters=[str(v) for v in
                               pack(y, *params)[0]], raw=list(map(str,raw)),
                               relative=list(map(str,relative))), stream, indent=2)
            raise Discovery('Signed joint-balance candidate in Arb refinement.')
        return data, relative

    def jacobian(y):
        columns = []
        for index in range(6):
            jet = [arb_series([a, int(j == index)]) for j, a in enumerate(y)]
            values = kernel.evaluate(pack(jet, *params))['gauges'][0]
            columns.append([v[1] for v in values])
        return arb_mat(columns).transpose()

    for _ in range(5):
        data, _gaps = evaluate(center)
        value = arb_mat([[v] for v in data['gauges'][0]])
        step = jacobian(center).solve(value)
        center = [(v-step[i, 0]).mid() for i,v in enumerate(center)]

    radius = arb('1e-60')
    box = [arb(v, radius) for v in center]
    values = arb_mat([[v] for v in evaluate(center)[0]['gauges'][0]])
    inverse = jacobian(center).inv().mid()
    error = arb_mat([[int(i==j) for j in range(6)] for i in range(6)]) - inverse*jacobian(box)
    correction = inverse*values
    # The interval mean-value theorem makes y -> y - inverse*G(y) a
    # contraction on the closed cube about center and maps it strictly inside.
    for i in range(6):
        row_norm = sum(abs(error[i,j]) for j in range(6))
        assert row_norm < arb(1)/2 and abs(correction[i,0]) + radius*row_norm < radius
    assert not inverse.det().contains(0)
    data, relative = evaluate(box)
    assert all(s*r > 0 for s,r in zip(kernel.expected, data['residues'][0]))
    assert all(l > 0 for l in data['lengths'][0])
    assert all(abs(v) < arb('1e-40') for v in data['skew'][0].flat)
    assert all(abs(v) < arb('1e-40') for v in data['gauges'][0])
    positive_on_rods(kernel, data)
    assert any(abs(g) > arb('1e-8') for g in relative)
    print('fixed h', h.str(15), 'relative gaps', [v.str(15) for v in relative],
          'six-gauge root certified; full skew < 1e-40 on the box; all five signs certified')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--input', type=Path, default=OUTPUT)
    cli.add_argument('--key', default='all')
    args = cli.parse_args()
    certify(json.loads(args.input.read_text())['closest'][args.key])
