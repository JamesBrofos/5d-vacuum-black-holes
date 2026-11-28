"""Compare saved signed native roots at seven and eight rods and certify the winners."""

import argparse
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
import json

from flint import arb, ctx

from general_rod_search import Diagram, ROOT, complement
from general_rod_system import Axis, GeneralRodSystem
from ring_gauge_interval import certify
from ring_three_corner_enclosure_review import check_open_rods


def saved():
    groups = defaultdict(list)
    totals = defaultdict(int)
    for family in ('count', 'three-pressure', 'minimax', 'leave-one', 'edge', 'lp'):
        for path in sorted((ROOT/'data').glob(f'ring-split-{family}-*.json')):
            data = json.loads(path.read_text())
            stages = data.get('runs', data.get('models', {}))
            for label, stage in stages.items():
                if label == 'seed':
                    continue
                left = stage.get('left', data.get('left'))
                right = stage.get('right', data.get('right'))
                model = Diagram(path.stem, tuple(map(tuple, left)), tuple(map(tuple, right)))
                count = len(left) + len(right) + 3
                if family == 'count':
                    totals[count, 'starts'] += 1
                    totals[count, 'monitored'] += stage['stats']['monitored']
                    totals[count, 'signed'] += int(bool(stage['closest']))
                if family == 'three-pressure':
                    totals[count, 'triple starts'] += 1
                for sector, row in [('smaller left', stage.get('closest')),
                                    ('three pressures', stage.get('triple')),
                                    *stage.get('monitored_best', {}).items()]:
                    if row:
                        assert 0 < float(row['h']) < .02 and row['outer'][0] < row['outer'][1]
                        score = (row['selected'] if sector == 'three pressures'
                                 else max(map(abs, row['gaps'])))
                        groups[count, sector].append((score, path.name, label, model, row))
                        if sector == 'three pressures':
                            groups[count, 'smaller left'].append(
                                (max(map(abs, row['gaps'])), path.name, label, model, row))
    return groups, totals


def verify_point(model, row, score, sector):
    with redirect_stdout(StringIO()):
        _, box = certify(model, row)
    m = len(model.left) + len(model.right)
    x = [arb(str(v)) for v in row['parameters']]
    h = arb(str(row.get('target', row['h'])))
    ratio = x[m+1]/x[m]
    j, w2, *jumps = box
    axes = [Axis(v, complement(v), x[i], *jumps[2*i:2*i+2])
            for i, v in enumerate(model.left + model.right)]
    n = len(model.left)
    native = GeneralRodSystem(axes[:n], axes[n:], (j, ratio*j), ((1-h)/j-ratio*w2, w2))
    assert all(v > 0 for v in native.lengths)
    assert all(v.contains(0) for v in native.lower_gauges())
    assert all(v.contains(0) and abs(v)<arb('1e-35') for v in native.symmetry())
    r = native.endpoint_residues()
    for i in range(len(native.z)):
        assert (1 if i == native.horizon else -1)*r[2*i] > 0
        assert (-1 if i+1 == native.horizon else 1)*r[2*i+1] > 0
    assert 0 < -r[0] < r[-1]
    raw = native.balance()
    gaps = [v/(r[2*i+1]-r[2*i]) for v,i in zip(raw,native.axis_corners())]
    z = native.rods[1].upper[1]/native.lengths[0]
    tau = native.rods[1].upper[0]-z*native.rods[0].upper[0]
    if sector.endswith('window'):
        assert arb(1)/2 < abs(z) < abs(tau) < 1
    selected = [gaps[0], gaps[1], gaps[-1]] if sector == 'three pressures' else gaps
    assert abs(max(map(abs,selected))-arb(str(score))) < arb('1e-6')
    margin, horizon_minor = check_open_rods(native)
    print('  raw', [v.str(14) for v in raw], 'relative', [v.str(14) for v in gaps])
    print('  h, z, tau, exterior pivots, open-rod and horizon margins',
          [v.str(12) for v in (h, z, tau, -2*r[0], 2*r[-1], margin, horizon_minor)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certify', action='store_true')
    args = parser.parse_args()
    ctx.prec, ctx.cap = 512, 2
    groups, totals = saved()
    for count in (7, 8):
        print(count, 'matched survey', {k:v for (n,k),v in totals.items() if n == count})
        for sector in ('smaller left', 'smaller left in jump window', 'three pressures'):
            score, name, label, model, row = min(groups[count,sector], key=lambda e:e[0])
            print(count, sector, score, name, label, flush=True)
            if args.certify:
                verify_point(model, row, score, sector)
