"""Independent rational cover and native spectral checks of the seven-rod projection gap."""
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path


EPS = Q(1, 32)
LOW, HIGH = 1-EPS, 1+EPS


def excludes(cell):
    (x0, x1), (z0, z1), (r0, r1), (k0, k1), (alpha0, alpha1) = cell
    # Round sqrt(1-x1) DOWN. The remaining mass bound below uses no square root.
    scale = 4096
    b = Q(isqrt(int((1-x1)*scale**2)), scale)
    g = (1-z1*z1)/(z1*(2-z1))
    length = max((1-z1*z1)**2, (2-x1)*g-1)
    eta = r1*k1/(z0*(1-4*EPS)**2)
    a = length*(1-eta)/(1-length*eta) if eta < 1 else Q(0)
    turn = (1-a)*(2-z0+4*EPS) + a*(1-z0)*r1
    spin_cost = max(0, r0-1, 1-r1)**2
    pressure_mass = LOW*alpha0+r0*z0+k0

    def impossible(m):
        if m <= 0 or spin_cost > m*(k1+EPS**2):
            return True
        # Lower bound the pressure in product form; every positive factor is monotone.
        pressure = (b+pressure_mass/m)*(
            b*x0+LOW*alpha0**2*b**2/(m*alpha0+LOW*b/(1+x0)))
        return pressure >= 1-x0*x0

    if impossible(turn):
        return "turn and pressure"
    c = 3+5*EPS+2*EPS**2+(HIGH*alpha1)**2+HIGH**2/7
    early = r0*z0+k0

    def mass_too_large(m):
        u = b*m+early
        return u*u-HIGH*u/7 >= c

    if mass_too_large(0):
        return "third moment"
    if mass_too_large(turn):
        # For positive u, the quadratic in (4) has exactly one positive root.
        lower, upper = Q(0), turn
        for _ in range(8):
            mid = (lower+upper)/2
            if mass_too_large(mid):
                upper = mid
            else:
                lower = mid
        if impossible(upper):
            return "third moment and pressure"
    return None


def scalar_cover():
    assert LOW*(1+7*EPS)**3 > (1+4*EPS)**4
    assert (Q(19, 10)-EPS)**2 > (1+7*EPS)**2+(1+4*EPS)**2
    root = ((Q(0), Q(1, 2)), (Q(1, 2), Q(1)), (Q(0), Q(29, 10)),
            (Q(0), 1+7*EPS), (Q(1), (3+8*EPS)/LOW))
    weights = (6, 9, 3, 5, 4)
    frontier = [(root, 0)]
    counts = Counter()
    coverage = Q(0)
    deepest = 0
    while frontier:
        cell, depth = frontier.pop()
        reason = excludes(cell)
        if reason is None:
            assert depth < 50, cell
            j = max(range(5), key=lambda i: weights[i]*(cell[i][1]-cell[i][0]))
            lo, hi = cell[j]
            mid = (lo+hi)/2
            frontier.extend((cell[:j]+(sub,)+cell[j+1:], depth+1)
                            for sub in ((lo, mid), (mid, hi)))
        else:
            counts[reason] += 1
            deepest = max(deepest, depth)
            coverage += Q(1, 2**depth)
    assert coverage == 1
    print(f"{sum(counts.values())} terminal boxes, maximum depth {deepest}, relative volume {coverage}")


def load_control(sheet):
    from flint import arb
    from general_rod_search import Diagram, complement
    from general_rod_system import Axis, GeneralRodSystem
    from ring_gauge_interval import certify

    path = Path(__file__).resolve().parents[1]/'data'/f'ring-three-one-turn-{sheet}.json'
    entry = json.loads(path.read_text())['models']['.56 .72 fixed horizon .04']
    row = dict(entry['last'])
    raw = list(map(str, row['parameters']))
    if sheet == 'zero':
        with localcontext() as dec:
            dec.prec = len(raw[4])+10
            raw[5] = str(-2*Decimal(raw[4]))
        assert Q(raw[5]) == -2*Q(raw[4])
    row['parameters'] = raw
    left, right = tuple(map(tuple, entry['left'])), tuple(map(tuple, entry['right']))
    native, root = certify(Diagram('projection gap review '+sheet, left, right), row)
    lengths = native['lengths'][0]
    sigma, omega2, *jump = root
    ratio = arb(-2) if sheet == 'zero' else arb(raw[5])/arb(raw[4])
    axes = [Axis(direction, complement(direction), length, *jump[2*i:2*i+2])
            for i, (direction, length) in enumerate(zip(left+right, [*lengths[:3], lengths[4]]))]
    return GeneralRodSystem(axes[:3], axes[3:], (sigma, ratio*sigma),
                            ((1-lengths[3])/sigma-ratio*omega2, omega2))


def interpolate(model, pairs):
    """Use LT (106) at regular points. Interpolate product(y-z_i) times each pairing."""
    import numpy as np
    from flint import arb

    ident = np.eye(3, dtype=int)
    metric = np.diag([-1, 1, -1])
    nodes = model.z
    samples = [-arb(i) for i in range(1, len(nodes)+2)]

    def frame(rod, potential, delta, inverse=False):
        u, v = potential
        core = [[-1, 0, u/delta], [0, -1, v/delta], [0, 0, 1/delta]] if inverse else [
            [-1, 0, u], [0, -1, v], [0, 0, delta]]
        return rod.basis @ np.array(core, dtype=object) @ rod.inverse

    values = {pair: [] for pair in pairs}
    for y in samples:
        lower = [ident]
        upper = [ident]
        for i, node in enumerate(nodes):
            before, after = model.rods[i:i+2]
            u = frame(after, after.lower, y-node, True) @ frame(before, before.upper, y-node)
            lower.append(u @ lower[-1])
        for i in reversed(range(len(nodes))):
            before, after = model.rods[i:i+2]
            u = frame(before, before.upper, y-nodes[i], True) @ frame(after, after.lower, y-nodes[i])
            upper.insert(0, u @ upper[0])
        denom = prod(y-node for node in nodes)
        for pair in pairs:
            (i, row), (j, col) = sorted(pair)
            v = model.rods[i].inverse[row] @ lower[i]
            w = model.rods[j].inverse[col] @ upper[j]
            values[pair].append(-denom*(v @ metric @ w.T))

    result = {pair: [] for pair in pairs}
    for i, node in enumerate(nodes):
        derivative = prod(node-z for j, z in enumerate(nodes) if i != j)
        weights = [prod((node-t)/(s-t) for m, t in enumerate(samples) if m != j)/derivative
                   for j, s in enumerate(samples)]
        for pair in pairs:
            result[pair].append(sum(w*x for w, x in zip(weights, values[pair])))
    return result


def verify_spectral(sheet):
    from flint import arb

    g = load_control(sheet)
    tl, ll, aa, cc, dd, hh, ee, rr, tr = (
        (0, 0), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (6, 0))
    pairs = [(j, j) for j in (tl, ll, aa, cc, dd, hh, ee, rr, tr)]
    pairs.extend([(tl, aa), (tl, cc), (tl, ll), (aa, cc), (tr, rr)])
    residues = interpolate(g, pairs)

    def zero(x):
        assert x.contains(0) and abs(x) < arb('1e-35'), x

    def at(pair):
        return residues[pair]

    _, s, t, d, Y, Z = g.z
    h, W, sigma = Y-d, Z-d, g.spins[0]
    z, b, alpha = g.left_axes[0].f1/s, -g.rods[0].upper[0], -g.rods[-1].lower[0]
    tau = g.left_axes[0].f0+b*z
    assert arb(1)/2 < z < tau < 1
    E = [-(Y-node)*v for node, v in zip(g.z[:4], at((tl, tl)))]
    B, U = [(node-d)*v for node, v in zip(g.z[4:], at((tr, tr))[4:])]
    X = E[3]
    P, r, rp, q = -at((ll, ll))[0], -at((aa, aa))[1], -at((cc, cc))[2], at((rr, rr))[5]
    m, rho, k, remote = Y*P*b/sigma, (Y-s)*r*tau/sigma, E[2]/sigma, W*q*alpha/sigma
    delta = 2+g.spins[1]/sigma
    if sheet == 'zero':
        zero(delta)
        zero(X)
        zero(B)
    else:
        assert (delta > 0 if sheet == 'positive' else delta < 0) and X > 0 and B > 0
    J = delta*sigma
    for mass, native_det, baseline in (
        (X, -at((dd, dd))[3]*at((hh, hh))[4], 1-sum(at((tl, tl))[:3])),
        (B, -at((ee, ee))[4]*at((hh, hh))[3], 1+at((tr, tr))[5])):
        zero(mass*(mass+h*baseline)*native_det-J*J)
    for actual, expected in zip((E[0], E[1], U, sum(E)+B+U),
                                (sigma*m*b, sigma*rho*tau, sigma*remote*alpha, 1-h)):
        zero(actual-expected)
    K = (Y-t)*at((tl, cc))[2]/sigma
    y = at((aa, cc))[2]/at((cc, cc))[2]
    eA, eC, eL = [-h*at((tl, j))[3]/sigma for j in (aa, cc, ll)]
    a, ad, w = 1-s/t, 1-s/d, 1-z
    zero(K-(1-delta+eC))
    zero(K*y-(rho+eA-1))
    zero(K*K*sigma-k*(Y-t)*rp)
    zero(eL-ad*eC+(z+w*ad)*eA)
    correction = (ad-a)*(eC-w*eA)
    zero(m-(1-a)*(2-z-delta)-a*w*rho-correction)
    if sheet == 'negative':
        assert arb('-0.000849') < correction < arb('-0.000848')
    elif sheet == 'positive':
        assert arb('0.0000001478') < correction < arb('0.0000001479')
    G = at((aa, aa))[0]*w*w + at((cc, cc))[1]
    active = (2, 3, 5)
    cost = -sum(at((cc, cc))[i] for i in active)
    mixed = -sum(at((tl, cc))[i] for i in active)
    zero(G-cost+mixed**2/(1-sum(at((tl, tl))[:4])))
    zero(g.spins[1]**2-sigma**2-sum((1+d-u)*v for u, v in zip(g.z, E))+B+(1+Z-Y)*U)
    print(sheet, 'delta', delta.str(7), 'horizon contribution', correction.str(7))


def balanced_controls():
    import sympy as sp
    from general_rod_system import verify_signed
    from ring_family import balanced_ring, two_spin_control
    from ring_target_lattice import rational_frame_witness

    ring = balanced_ring(sp.Rational(1, 2), sp.Rational(25, 12))
    assert ring.lengths == (sp.Rational(3, 7), sp.Rational(9, 7))
    assert (ring.h, *ring.spins, *ring.velocities) == (
        sp.Rational(3, 7), sp.Rational(8, 7), 0, sp.Rational(1, 2), 0)
    for control in (ring, two_spin_control(), rational_frame_witness()):
        verify_signed(control)
        assert not any(control.balance())
        if len(control.rods) == 4:
            assert len(control.axis_corners()) == 1
        else:
            c = sp.Rational(22, 91)
            assert control.spins == (0, 0) and tuple(control.rods[2].inverse[2, 1:]) == (0, c)
            assert sp.Matrix([control.rods[2].inverse[2, 1:],
                              control.rods[3].inverse[2, 1:]]).det()**2 == c**4
            assert not any(v for side in ('left', 'right') for _, v in control.time_measure(side))


if __name__ == '__main__':
    scalar_cover()
    for sheet in ('negative', 'zero', 'positive'):
        verify_spectral(sheet)
    balanced_controls()
