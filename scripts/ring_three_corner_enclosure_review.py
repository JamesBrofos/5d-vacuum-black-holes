"""Independent direct-transfer certification of both seven-rod three-corner roots."""

import json
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from math import comb, prod
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx

from general_rod_system import Axis, GeneralRodSystem


DATA = Path(__file__).resolve().parents[1] / 'data'
KEY = '.56 .72 fixed horizon .04 corners 123'
DIRECTIONS = ((1, 0), (1, 1), (2, 1), (2, 1))
COMPLEMENTS = ((0, 1), (1, 0), (1, 0), (1, 0))


class ScalarSeries:
    """Keep a first-order Arb series a scalar inside the original NumPy matrices."""

    def __init__(self, series):
        self.series = series

    @staticmethod
    def unwrap(other):
        return other.series if isinstance(other, ScalarSeries) else other

    def __add__(self, other):
        return ScalarSeries(self.series + self.unwrap(other))

    __radd__ = __add__

    def __neg__(self):
        return ScalarSeries(-self.series)

    def __sub__(self, other):
        return ScalarSeries(self.series - self.unwrap(other))

    def __rsub__(self, other):
        return ScalarSeries(self.unwrap(other) - self.series)

    def __mul__(self, other):
        return ScalarSeries(self.series * self.unwrap(other))

    __rmul__ = __mul__

    def __truediv__(self, other):
        return ScalarSeries(self.series / self.unwrap(other))

    def __rtruediv__(self, other):
        return ScalarSeries(self.unwrap(other) / self.series)


def independent_coordinates(physical):
    return [*physical[2:6], physical[7], *physical[8:]]


def local_root(archived, h):
    physical = [arb(value) for value in archived['parameters']]

    def make_model(coords):
        d3, d4, j1, j2, w2, *jumps = coords
        w1 = (1 - h - j2*w2)/j1
        lengths = [*physical[:2], d3, d4]
        axes = [Axis(v, u, d, *jumps[2*i:2*i+2])
                for i, (v, u, d) in enumerate(zip(DIRECTIONS, COMPLEMENTS, lengths))]
        return GeneralRodSystem(axes[:3], axes[3:], (j1, j2), (w1, w2))

    def equations(coords):
        model = make_model(coords)
        if not isinstance(coords[0], ScalarSeries):
            node = len(model.z)-1
            before, after = (model.adapted(rod, model.z[node], node)[2, 2]
                             for rod in (node, node+1))
            # Monitor the omitted balance also at each real Newton iterate.
            assert -(before+after) > 2 and -(before+after)/(after-before) > arb(1)/2
        lower = [model.adapted(i+1, z, i)[2] for i, z in enumerate(model.z[:-1])]
        balances = [model.adapted(i, model.z[i], i)[2, 2] + lower[i][2]
                    for i in (0, 1, 2)]
        return [v for row in lower for v in row[:2]] + balances

    def jacobian(coords):
        columns = []
        for i in range(len(coords)):
            jets = [ScalarSeries(arb_series([x, int(j == i)])) for j, x in enumerate(coords)]
            columns.append([f.series[1] for f in equations(jets)])
        return arb_mat(columns).transpose()

    center = [v.mid() for v in independent_coordinates(physical)]
    for _ in range(3):
        residual = arb_mat([[v] for v in equations(center)])
        correction = jacobian(center).solve(residual)
        center = [(x - correction[i, 0]).mid() for i, x in enumerate(center)]
    radius = arb(2)**-180
    box = [arb(x, radius) for x in center]
    dim = len(center)
    ident = arb_mat([[int(i == j) for j in range(dim)] for i in range(dim)])
    inverse = jacobian(center).inv().mid()
    assert not inverse.det().contains(0)
    remainder = ident - inverse*jacobian(box)
    offset = inverse*arb_mat([[v] for v in equations(center)])
    for i in range(dim):
        row_norm = sum(abs(remainder[i, j]) for j in range(dim))
        assert row_norm < arb(1)/2 and abs(offset[i, 0]) < radius/2
    return make_model(box), center, radius


def check_open_rods(model):
    """Interpolate the cleared original matrix products, including any polynomial part."""
    poles = model.z
    count = len(poles)
    margins = []
    for i in range(count+1):
        exterior = i in (0, count)
        degree = count-1 if exterior else 2*count
        points = [arb(j+1)/(degree+2) for j in range(degree+1)]
        basis = arb_mat([[comb(degree, j)*t**j*(1-t)**(degree-j) for j in range(degree+1)]
                         for t in points])
        sign = (-1)**(count-i) * (-1 if i == model.horizon else 1)
        values = []
        for t in points:
            if exterior:
                y = poles[0]-t/(1-t) if i == 0 else poles[-1]+t/(1-t)
            else:
                y = poles[i-1] + (poles[i]-poles[i-1])*t
            diagonal = model.adapted(i, y)[2, 2]
            value = sign*prod(y-z for z in poles)*diagonal
            values.append([value*(1-t)**degree if exterior else value])
        coefficients = basis.solve(arb_mat(values))
        lower = min(coefficients[j, 0].lower() for j in range(degree+1))
        assert lower > 0
        margins.append(lower)
    midpoint = (poles[model.horizon-1]+poles[model.horizon])/2
    matrix = model.adapted(model.horizon, midpoint)
    gamma11 = -matrix[0, 0] + matrix[0, 2]*matrix[2, 0]/matrix[2, 2]
    assert gamma11 > 0
    return min(margins), gamma11


def review(label, fixed_h, j_bounds, raw_bounds, gap_bounds):
    entry = json.loads((DATA / f'ring-three-one-partial-{label}.json').read_text())['models'][KEY]
    assert tuple(map(tuple, entry['left']+entry['right'])) == DIRECTIONS
    assert len(entry['left']) == 3 and entry['target_kind'] == [0, 1, 2]
    row = entry['best']['closest']
    assert Fraction(row['target']) == Fraction(fixed_h)
    h = arb(fixed_h)
    model, center, radius = local_root(row, h)

    # Both contractions fix the very same two lengths and h. Containment in
    # the independent uniqueness cube identifies their exact zeros.
    from ring_partial_interval import certify
    with ctx.workprec(640), redirect_stdout(StringIO()):
        other = independent_coordinates(certify(entry))
    assert all(abs(x - c) < radius for x, c in zip(other, center))

    assert (model.h-h).contains(0) and all(d > 0 for d in model.lengths)
    assert all(v.contains(0) for v in model.lower_gauges())
    assert all(v.contains(0) and abs(v) < arb('1e-36') for v in model.symmetry())
    residues = model.endpoint_residues()
    for i in range(len(model.z)):
        assert (1 if i == model.horizon else -1)*residues[2*i] > 0
        assert (-1 if i+1 == model.horizon else 1)*residues[2*i+1] > 0
    raw = model.balance()
    assert all(v.contains(0) for v in raw[:3])
    relative = raw[-1]/(residues[-1]-residues[-2])
    j1, j2 = model.spins
    projected = 2*j1 + j2
    z = model.rods[1].upper[1]/model.lengths[0]
    tau = model.rods[1].upper[0]-model.rods[0].upper[0]*z
    left, right = -2*residues[0], 2*residues[-1]
    assert j1 > 0 > j2 and arb(1)/2 < z < tau < 1 and 0 < right < left
    for value, (lo, hi) in [(projected, j_bounds), (raw[-1], raw_bounds), (relative, gap_bounds)]:
        assert arb(lo) < value < arb(hi)
    margin, gamma11 = check_open_rods(model)
    print(label, 'h', fixed_h, 'J, raw, relative, z, tau, left/right exterior pivots,',
          'least Bernstein coefficient, horizon midpoint gamma11')
    print(*(v.str(18) for v in (projected, raw[-1], relative, z, tau, left, right, margin, gamma11)))


if __name__ == '__main__':
    ctx.prec, ctx.cap = 528, 2
    review('negative', '0.0029999999999998916', ('-.001852661393194', '-.001852661393192'),
           ('10.28956600853432', '10.28956600853434'),
           ('.73274668045975618', '.73274668045975619'))
    review('positive', '0.009000000000000119', ('.000578609483238', '.000578609483239'),
           ('2.53057659522540', '2.53057659522542'),
           ('.77128959920798757', '.77128959920798759'))
