"""Real characteristic frames and physical rod data of the balanced PS ring."""

from dataclasses import dataclass, replace
from itertools import product

import numpy as np

from check_bz_ring_limits import adjugate, diagonal, entries
from check_ring_dressing_gram import (
    B,
    C,
    CHT,
    D,
    E,
    H_NUM,
    ONE,
    R,
    T,
    U,
    V,
    W,
    ZERO,
    Pole,
    pole,
    check_cht_chart,
    compare_to_ps,
    pull_fraction,
    pull_polynomial,
    source_gram,
)


def matrix(rows):
    return np.array([[pole(x) for x in row] for row in rows], dtype=object)


def mapped(array, func):
    return np.array([func(x) for x in array.flat], dtype=object).reshape(array.shape)


def same(left, right):
    difference = np.subtract(left, right, dtype=object)
    for entry in np.asarray(difference, dtype=object).flat:
        value = pole(entry)
        assert not value.constant and not value.linear


def spectral_coefficients(spin):
    """Schur-eliminate G, and the linear and quadratic terms of (d-l)(e+l)F."""
    a = Pole(0, 1)
    b, c, d, e, r, w = map(pole, (B, C, D, E, R, spin))
    h = Pole(H_NUM, 0, 1 + R)
    poles = (a, b, c)
    seed = (a * c / (d * e), -a * b / (h * e), -b * c / (h * d))
    m = matrix(
        [
            [-(d - a) * (b - a), h * (c - a), 0],
            [0, w * (e + b) * (c - b), (d - b) * (a - b)],
            [-(e + c) * (b - c), 0, r * r * w * h * (a - c)],
        ]
    )
    g = diagonal(seed)
    inner = m @ g @ m.T
    gamma = entries(
        [
            [inner[i, j] / (pole(T) + poles[i] * poles[j]) for j in range(3)]
            for i in range(3)
        ]
    )
    coupling = entries(
        [[m[i, j] * seed[j] / poles[i] for j in range(3)] for i in range(3)]
    )
    linear = diagonal(
        [-(a + c), (a * b + a * d + b * d) / h, ((b + c) * e - b * c) / h]
    )
    quadratic = diagonal([1, -(a + b + d) / h, (b + c - e) / h])
    systems = (
        (g, -coupling.copy()),
        (
            linear,
            matrix(
                [
                    [m[0, 0], -m[0, 1] * (b + d) / h, 0],
                    [0, -m[1, 1] * (a + d) / h, m[1, 2] * (c - e) / h],
                    [m[2, 0], 0, m[2, 2] * (b - e) / h],
                ]
            ),
        ),
        (
            quadratic,
            matrix(
                [
                    [0, m[0, 1] / h, 0],
                    [0, m[1, 1] / h, -m[1, 2] / h],
                    [0, 0, -m[2, 2] / h],
                ]
            ),
        ),
    )
    for k in range(3):
        pivot = gamma[k, k]
        response = [coupling[k, i] / pivot for i in range(3)]
        for target, rows in systems:
            for i in range(3):
                for j in range(3):
                    target[i, j] += response[i] * rows[k, j]
                    assert not pole(target[i, j]).linear
        for i in range(k + 1, 3):
            multiplier = gamma[i, k] / pivot
            for _, rows in systems:
                for j in range(3):
                    rows[i, j] -= multiplier * rows[k, j]
            for j in range(3):
                coupling[i, j] -= multiplier * coupling[k, j]
            for j in range(k + 1, 3):
                gamma[i, j] -= multiplier * gamma[k, j]
    return g, mapped(linear, lambda x: -x / h), -g - quadratic


def evaluate(value, i, at):
    """Exact finite limit of a reduced rational function at a coordinate edge."""
    value = pole(value)
    assert not value.linear
    n, d = value.constant, value.den
    if not n:
        return pole(0)
    if at is not None:
        return Pole(n.subs({i: at}), 0, d.subs({i: at}))
    nd, dd = n.degrees()[i], d.degrees()[i]
    assert nd <= dd, (i, nd, dd)
    if nd < dd:
        return pole(0)

    return Pole(leading(n, i), 0, leading(d, i))


def leading(p, i):
    degree = p.degrees()[i]
    return CHT.from_dict(
        {exp[:i] + (0,) + exp[i + 1 :]: c for exp, c in p.terms() if exp[i] == degree}
    )


def derivative(value, i):
    n, d = value.constant, value.den
    return Pole(n.derivative(i) * d - n * d.derivative(i), 0, d * d)


@dataclass(frozen=True)
class Edge:
    name: str
    normal: int
    boundary: int | None
    start: int | None
    end: int | None
    gauge: int | None

    def trace(self, value):
        value = evaluate(value, self.normal, self.boundary)
        return Pole(self.rename(value.constant), 0, self.rename(value.den))

    def rename(self, poly):
        # Store the remaining edge coordinate in v, reserving u for the spectrum.
        return poly.compose(R, V, ZERO, W) if self.normal == 2 else poly

    def regular_denominator(self, p):
        # Take the edge value before any edge-specific cancellation.
        return self.rename(coefficient_at(p, self.normal, self.boundary))


EDGES = (
    Edge("left axis", 1, None, None, -1, None),
    Edge("horizon", 2, -1, None, 0, None),
    Edge("finite axis", 1, 0, -1, None, -1),
    Edge("right axis", 2, None, 0, None, None),
)


def determinant2(m):
    return m[0, 0] * m[1, 1] - m[0, 1] * m[1, 0]


def replace_coordinate(value, i, location):
    substitutions = [(a, ONE) for a in CHT.gens()]
    substitutions[i] = (location.constant, location.den)
    n, d = pull_fraction(value.constant, value.den, substitutions)
    return Pole(n, 0, d)


def replace_spectrum(value, location):
    return replace_coordinate(value, 1, location)


def physical_sign(poly, edge):
    """Certify a strict sign for r in (0,1), w in [0,1) and the open chart variables.

    The full rectangle uses u>0 and v<-1. On an edge only v is free, and it
    denotes either the original v<-1 or the original u>0.
    """
    assert poly
    content, factors = poly.factor()
    sign = 1 if content > 0 else -1
    for term, power in factors:
        ordinate = (-1 - V if edge.normal == 1 else V, ONE)
        n, _ = pull_polynomial(term, [(R, 1 + R), (U, ONE), ordinate, (W, 1 + W)])
        assert n.subs({3: 0}), (edge.name, term)
        coefficients = n.coeffs()
        if max(coefficients) < 0:
            sign *= (-1) ** power
        else:
            assert min(coefficients) > 0, (edge.name, term)
    return sign


def coefficient_at(p, i, at):
    return leading(p, i) if at is None else p.subs({i: at})


def sheet(d, b):
    return matrix([[-1, 0, b[0]], [0, -1, b[1]], [0, 0, d]])


@dataclass
class Rod:
    edge: Edge
    z: Pole
    adapt: np.ndarray
    inverse: np.ndarray
    gram: np.ndarray
    column: np.ndarray
    weights: np.ndarray

    def endpoint(self, value, at):
        return mapped(np.asarray(value, dtype=object), lambda a: evaluate(a, 2, at))

    def fixed_weights(self):
        return self.inverse @ self.weights


def bulk(spin):
    g, x, y = spectral_coefficients(spin)
    r, w = map(pole, (R, spin))
    rotation = matrix(
        [
            [-1, r * (1 - r * r) * w * w, (1 - r * r) * w],
            [0, 1 - r * w * w, -(1 - r) * w],
            [0, -(1 - r) * w, 1 - r * w * w],
        ]
    )
    return (
        rotation.T @ g @ rotation,
        rotation.T @ g,
        rotation.T @ x,
        rotation.T @ y,
        rotation,
    )


def run(spin):
    g, left_g, x, y, rotation = bulk(spin)
    print("raw metric and spectral coefficients have no phantom radical", flush=True)
    # Filled from the original Weyl map, mass, and the CHT change of Killing basis.
    z4 = Pole(R * (1 + R) ** 2, 0, 4)
    z = z4 - Pole((D - E) * (1 + R), 0, 2 * H_NUM)
    alpha = Pole((1 + R) ** 2 * (1 - R) * (1 + R * spin**2), 0, 1 - spin**2)
    L2 = pole((1 - spin**2) * (1 - R**2 * spin**2))
    unit = matrix(np.eye(3, dtype=int).tolist())
    swap = unit[[0, 2, 1], :]
    gh = mapped(g, EDGES[1].trace)
    anchor = mapped(gh, lambda a: evaluate(a, 2, 1))
    angular = anchor[1:, 1:]
    first = (
        angular[0, 1] * anchor[2, 0] - angular[1, 1] * anchor[1, 0]
    ) / determinant2(angular)
    second = (
        angular[1, 0] * anchor[1, 0] - angular[0, 0] * anchor[2, 0]
    ) / determinant2(angular)
    horizon = matrix([[0, 1, 0], [0, 0, 1], [1, first, second]])
    inverse_horizon = matrix([[-first, -second, 1], [1, 0, 0], [0, 1, 0]])
    rods = []
    t = Pole(T * (1 + R) ** 2, 0, H_NUM**2)
    chi = alpha * L2
    bulk_denominators = {str(a.den): a.den for m in (g, left_g, x, y) for a in m.flat}
    for denominator in bulk_denominators.values():
        # For the full open chart use u>0, v=-1-Z, Z>0, simultaneously.
        physical_sign(denominator, EDGES[0])
        # At the three true corners use the two ring coordinates simultaneously,
        # taking the infinite coordinate's leading coefficient first.
        for edge, loc in ((EDGES[0], -1), (EDGES[2], -1), (EDGES[3], 0)):
            physical_sign(
                coefficient_at(edge.regular_denominator(denominator), 2, loc), edge
            )
    for edge, adapt, inverse in zip(
        EDGES,
        (unit, horizon, unit, swap),
        (unit, inverse_horizon, unit, swap),
        strict=True,
    ):
        same(adapt @ inverse, unit)
        rodz = edge.trace(z)
        normal = (Pole(1, 0, U), pole(-1 - V), pole(U), Pole(-1, 0, V))[len(rods)]
        slope = derivative(rodz, 2)
        assert (
            physical_sign(slope.constant, edge) * physical_sign(slope.den, edge)
            == (1, -1, -1, 1)[len(rods)]
        )
        radial = edge.trace(t / normal)
        assert (
            physical_sign(radial.constant, edge) * physical_sign(radial.den, edge) == 1
        )
        d = 2 * (pole(U) - rodz)
        gx = adapt @ mapped(left_g, edge.trace)
        xx = adapt @ mapped(x, edge.trace)
        yy = adapt @ mapped(y, edge.trace)
        jj = adapt @ rotation.T @ matrix([[0, 0, 0], [0, -1, 0], [0, 0, 1]])
        for row in (gx[-1, :], xx[-1, :]):
            same(row, 0)
        nonzero = (
            xx + mapped(gx + yy, lambda a: a * d) + mapped(jj, lambda a: a * d * d)
        )
        weights = nonzero.copy()
        for value in nonzero[:2, :].flat:
            assert value.den.degrees()[1] == 0
            physical_sign(coefficient_at(value.den, 2, edge.gauge), edge)
        weights[:2, :] = mapped(nonzero[:2, :], lambda a: -evaluate(a, 2, edge.gauge))
        weights[2, :] = mapped(nonzero[2, :], lambda a: a * alpha / d)
        assert all(not derivative(a, 2).constant for a in weights.flat)
        assert all(
            a.den.degrees()[1] == 0 and a.constant.degrees()[1] <= 2
            for a in weights.flat
        )
        j = next(i for i in range(3) if weights[2, i].constant)
        column = [(nonzero[i, j] + weights[i, j]) / weights[2, j] for i in (0, 1)]
        for i in (0, 1):
            assert not derivative(column[i], 1).constant
            same(
                nonzero[i, :] + weights[i, :],
                mapped(weights[2, :], lambda a: a * column[i]),
            )
            same(evaluate(column[i], 2, edge.gauge), 0)
        column = np.array(column, dtype=object)
        adapted = adapt @ g @ adapt.T
        trace_metric = mapped(adapted, edge.trace)
        same(trace_metric[2, :], 0)
        det = determinant2(trace_metric)
        sign = physical_sign(det.constant, edge) * physical_sign(det.den, edge)
        assert sign == (1 if edge.name == "horizon" else -1)
        if edge.name == "horizon":
            entry = trace_metric[0, 0]
            assert (
                physical_sign(entry.constant, edge) * physical_sign(entry.den, edge)
                == 1
            )
        same(alpha * alpha * edge.trace(adapted[2, 2] / t) * det, -chi * chi)
        for i in (0, 1):
            edge.trace(adapted[i, 2] / t)
            # Measure the potential derivative directly from the physical Gram.
            measured = edge.trace(adapted[i, 2] / adapted[2, 2])
            same(alpha * derivative(column[i], 2), -2 * derivative(rodz, 2) * measured)

        # Analytic dependence of the chart on (rho^2,z) now gives both divided
        # diagonal limits, including their opposite last-row signs.
        w0 = mapped(weights, lambda a: replace_spectrum(a, rodz))
        zero_root = xx.copy()
        zero_root[2, :] = mapped(yy[2, :], lambda a: alpha * a)
        same(zero_root, sheet(pole(1), column) @ w0)
        zero_root[2, :] = -zero_root[2, :]
        same(zero_root, sheet(pole(-1), column) @ w0)
        denominators = {
            str(a.den): a.den
            for mat in (gx, xx, yy, trace_metric, column, weights)
            for a in mat.flat
        }
        for denominator in denominators.values():
            physical_sign(denominator, edge)
        for denominator in bulk_denominators.values():
            physical_sign(edge.regular_denominator(denominator), edge)
        rods.append(Rod(edge, rodz, adapt, inverse, trace_metric, column, weights))

    corners(rods, alpha, chi)
    print(
        "four physical rod columns, signed diagonal limits, six incident end records and ordinary slopes",
        flush=True,
    )
    return rods, (g, left_g, x, y, rotation, z, t), (alpha, chi, z4)


def chart_data(rods, constants, spin):
    alpha, _, z4 = constants
    r, w = pole(R), pole(spin)
    a, b, c = 1 - r * r, 1 - r * r * w * w, 1 + r * w * w
    z2, z3 = -r * a / 4, r * a / 4
    chart = (
        z4 + r * (1 + r) * pole(V) / 2,
        z4 - r * (1 + r) * (r + pole(V)) / (2 * (1 + pole(V))),
        z4 + r * r * (1 + r) / (2 * pole(V)),
        z4 + r * (1 + r) * pole(V) / 2,
    )
    for rod, wanted in zip(rods, chart, strict=True):
        same(rod.z, wanted)
    same(evaluate(rods[1].z, 2, rods[1].edge.start), z2)
    same(evaluate(rods[1].z, 2, rods[1].edge.end), z3)
    diag = rods[1].adapt[2, 1:]
    same(
        diag,
        [pole(1) / ((1 + r) * b), w * (1 + r * r - 2 * r * r * w * w) / (a * b * c)],
    )
    same(
        rods[1].endpoint(rods[1].column, rods[1].edge.end),
        [1 - r * r * r * w * w, r * (1 - r) * w],
    )
    f = w * (1 - w * w) * r * r / (a * c)
    same(rods[2].endpoint(rods[2].column, rods[2].edge.end), [f / b, -r * f])
    same(2 * (z3 - z2) / alpha, r * (1 - w * w) / ((1 + r) * c))
    same(2 * (z4 - z3) / alpha, r * r * (1 - w * w) / (a * c))
    same(
        evaluate(rods[3].gram[0, 0], 2, rods[3].edge.start),
        -r * r * (1 - w * w) * (1 - w * w) / (b * b),
    )


def corners(rods, alpha, chi):
    transitions = []
    for left, right in zip(rods[:-1], rods[1:], strict=True):
        zl, zr = left.edge.end, right.edge.start
        zc = evaluate(left.z, 2, zl)
        same(zc, evaluate(right.z, 2, zr))
        d = 2 * (pole(U) - zc) / alpha
        before, after = left.endpoint(left.column, zl), right.endpoint(right.column, zr)
        old = left.inverse @ sheet(d, before) @ left.adapt
        new = right.inverse @ sheet(d, after) @ right.adapt
        old_inv = (
            left.inverse
            @ sheet(pole(1) / d, mapped(before, lambda a: a / d))
            @ left.adapt
        )
        transition = old_inv @ new
        transitions.append(transition)
        same(old @ left.fixed_weights(), new @ right.fixed_weights())
        same(transition @ right.fixed_weights(), left.fixed_weights())
        for rod, loc in ((left, zl), (right, zr)):
            same(evaluate(determinant2(rod.gram), 2, loc), 0)
            for m in (rod.gram, rod.column):
                for x in m.flat:
                    physical_sign(coefficient_at(x.den, 2, loc), rod.edge)
        gl = left.inverse @ left.endpoint(left.gram, zl) @ left.inverse.T
        gr = right.inverse @ right.endpoint(right.gram, zr) @ right.inverse.T
        same(gl, gr)
        if left.edge.name != "horizon" and right.edge.name != "horizon":
            for rod, loc in ((left, zl), (right, zr)):
                slope = (
                    alpha
                    / chi
                    * evaluate(determinant2(rod.gram) / (rod.z - zc), 2, loc)
                )
                same(slope * slope, -4 * gl[0, 0])

    total = matrix([[0] * 3 for _ in range(3)])
    for rod in rods[1:3]:
        lower = evaluate(rod.z, 2, rod.edge.start)
        length = 2 * (evaluate(rod.z, 2, rod.edge.end) - lower) / alpha
        assert (
            physical_sign(length.constant, rod.edge)
            * physical_sign(length.den, rod.edge)
            == 1
        )
        jump = rod.endpoint(rod.column, rod.edge.end)
        if rod.edge.name == "horizon":
            same(length, 1 - rod.adapt[2, 1:] @ jump)
        vector = rod.inverse @ np.array([-jump[0], -jump[1], length], dtype=object)
        total += np.outer(vector, rod.adapt[2, :])
    left, right = rods[0], rods[-1]
    same(left.endpoint(left.column, left.edge.end), total[:2, 2])
    same(right.endpoint(right.column, right.edge.start), -total[[0, 2], 1])
    return transitions


def markings(rods, constants):
    """Both Weyl orders, independent spin signs, and the finite primitive sign."""
    alpha, chi, z4 = constants
    unity = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    swap = unity[[0, 2, 1], :]
    far = diagonal([pole(-1), pole(1) / chi, pole(-1) / chi])
    center = evaluate(rods[0].z, 2, rods[0].edge.end) + z4
    for orientation, sign1, sign2, finite_sign in product((1, -1), repeat=4):
        reflection = orientation == -1
        fixed = diagonal([1, sign1, sign2]) @ (swap if reflection else unity)
        transformed, calibrations = [], []
        for source in reversed(rods) if reflection else rods:
            old = source.edge
            name = old.name
            if reflection:
                name = {"left axis": "right axis", "right axis": "left axis"}.get(
                    name, name
                )
            if name == "horizon":
                generator = source.adapt[2, :] @ fixed.T
                o1, o2 = generator[1:]
                adapt = matrix([[0, 1, 0], [0, 0, 1], [1, o1, o2]])
                inverse = matrix([[-o1, -o2, 1], [1, 0, 0], [0, 1, 0]])
            else:
                base = (
                    swap
                    if (name == "right axis" or (name == "finite axis" and reflection))
                    else unity
                )
                handed = diagonal([1, 1, finite_sign if name == "finite axis" else 1])
                adapt, inverse = handed @ base, base @ handed
            change = adapt @ fixed @ source.inverse
            same(change[:2, 2], 0)
            same(change[2, :2], 0)
            bottom = change[2, 2]
            same(bottom * bottom, 1)
            anchor = (
                source.endpoint(source.column, old.end)
                if reflection and name in ("horizon", "finite axis")
                else np.array([pole(0), pole(0)], dtype=object)
            )
            column = mapped(
                change[:2, :2] @ (source.column - anchor),
                lambda q: orientation * q / bottom,
            )
            shift = change.copy()
            shift[:2, 2] = -change[:2, :2] @ anchor
            shift[2, 2] = bottom * orientation
            for direction in (-1, 1):
                same(
                    change @ sheet(direction * orientation, source.column),
                    sheet(direction, column) @ shift,
                )
            if name in ("left axis", "right axis"):
                # Relative right multiplier of the newly normalized frame. At
                # an exterior infinity anchor the shear vanishes, so shift is orthogonal.
                calibrations.append(source.inverse @ shift.T @ adapt)
            k_old = center - pole(U) if reflection else pole(U)
            weights = shift @ mapped(
                source.weights, lambda q: replace_spectrum(q, k_old)
            )
            edge = replace(
                old,
                name=name,
                start=(old.end if reflection else old.start),
                end=(old.start if reflection else old.end),
            )
            z = center - source.z if reflection else source.z
            transformed.append(
                Rod(
                    edge,
                    z,
                    adapt,
                    inverse,
                    change @ source.gram @ change.T,
                    column,
                    weights,
                )
            )
        same(calibrations[-1].T @ far @ calibrations[0], far)
        corners(transformed, alpha, chi)
    print(
        "both Weyl orders, all signed spin markings and finite primitive signs",
        flush=True,
    )


def determinant(m):
    return m[0, :] @ adjugate(m)[:, 0]


def calibrated_pairing(rods, fields, constants):
    """Independent left and right exterior calibrations, one physical point, all k."""
    g, left_g, x, y, rotation, z, t = fields
    _, chi, _ = constants

    def point(q):
        return Pole(q.constant.subs({1: 1, 2: -2}), 0, q.den.subs({1: 1, 2: -2}))

    g, left_g, x, y = [mapped(mat, point) for mat in (g, left_g, x, y)]
    t, z = point(t), point(z)
    d = 2 * (pole(U) - z)
    j = rotation.T @ matrix([[0, 0, 0], [0, -1, 0], [0, 0, 1]])
    a = x + mapped(left_g, lambda q: q * d) + mapped(j, lambda q: q * t)
    b = y + mapped(j, lambda q: q * d)
    det = determinant(g)
    gi = mapped(adjugate(g), lambda q: q / det)
    cross = b.T @ gi @ a
    same(cross, cross.T)
    calculated = (
        a.T @ gi @ a
        - mapped(b.T @ gi @ b, lambda q: q * t)
        + mapped(cross, lambda q: q * d)
    )
    flat = diagonal([pole(-1), pole(1) / chi, pole(-1) / chi])
    far = rods[-1].fixed_weights().T @ flat @ rods[0].fixed_weights()
    same(calculated, far)
    print(
        "independently calibrated exterior frames give the infinity pairing for all k",
        flush=True,
    )


def phantom(rods, fields, constants):
    """Remove the entire exceptional rank loss at z1 on both spectral lifts."""
    _, left_g, x, y, rotation, z, t = fields
    alpha, chi, z4 = constants
    z1 = z4 - pole(1 + R) / 2
    z2 = evaluate(rods[0].z, 2, rods[0].edge.end)
    z3 = evaluate(rods[1].z, 2, rods[1].edge.end)
    j = rotation.T @ matrix([[0, 0, 0], [0, -1, 0], [0, 0, 1]])
    d = 2 * (z1 - z)
    a = x + mapped(left_g, lambda q: q * d) + mapped(j, lambda q: q * t)
    b = y + mapped(j, lambda q: q * d)
    # This ordinate is on the ordinary interior of the left axis, at v=-1/r.
    left = rods[0]
    p = Pole(-1, 0, R)

    def at_rod(q):
        return replace_coordinate(left.edge.trace(q), 2, p)

    def at_origin(q):
        return replace_spectrum(q, z1)

    same(replace_coordinate(left.z, 2, p), z1)
    x0, y0, g0 = [mapped(q, at_rod) for q in (x, y, left_g)]
    b0 = mapped(left.column, lambda q: replace_coordinate(q, 2, p))
    native = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    endings = corners(rods, alpha, chi)
    for direction, rod in ((1, rods[0]), (-1, rods[-1])):
        w = rod.fixed_weights()
        spec = pole(U)
        # det(Q)=-L² and det canonical frame=lambda/alpha in the fixed basis.
        expected = -16 * chi * (spec - z1) * (spec - z2) * (spec - z3) * (spec - z4)
        same(determinant(w), expected)
        adj = adjugate(w)
        cofactor = mapped(adj, at_origin)
        same(a @ cofactor, 0)
        same(b @ cofactor, 0)
        # Differentiate the simple zero in k after the full-bulk divisibility
        # test. This evaluates the actual two normalized divided rows at z1.
        adj_prime = mapped(adj, lambda q: at_origin(derivative(q, 1)))
        slope = at_origin(derivative(expected, 1))
        physical_sign(slope.constant, EDGES[0])
        physical_sign(slope.den, EDGES[0])
        divided = 2 * g0 @ cofactor + x0 @ adj_prime
        divided[2, :] = mapped(
            (2 * j @ cofactor + y0 @ adj_prime)[2, :], lambda q: direction * alpha * q
        )
        if direction == -1:
            for transition in endings:
                native = native @ mapped(transition, at_origin)
        same(divided, mapped(sheet(direction, b0) @ native, lambda q: q * slope))
    print(
        "both calibrated numerators cancel the simple phantom divisor throughout the bulk",
        flush=True,
    )


def measured_spins(rods, spin):
    """Compare physical twist increments to the original PS angular momenta (12)."""
    m = pole(R)
    s = pole(W if spin else ZERO)
    n = m * s * s
    ps_nu, lam = m * n, m + n
    r = (1 - m) * (1 + n) / ((1 + m) * (1 - n))
    w = s * (1 + m) / (1 + n)
    L = (1 - s * s) * (1 - ps_nu) / (1 - n * n)
    scale_root = (1 - m) * (1 + n) * (1 - ps_nu) / ((1 + m) * (1 - n))
    factor = 1 + lam - 6 * ps_nu + lam * ps_nu + ps_nu * ps_nu
    first = L * scale_root * factor / ((1 - ps_nu) * (1 - ps_nu) * (1 - lam + ps_nu))
    second = 2 * L * scale_root * m * s / ((1 - ps_nu) * (1 - ps_nu))
    jump = rods[1].endpoint(rods[1].column, rods[1].edge.end)
    for value, expected in zip(jump, (first, second), strict=True):
        a, b = pull_fraction(
            value.constant,
            value.den,
            [(r.constant, r.den), (U, ONE), (V, ONE), (w.constant, w.den)],
        )
        same(Pole(a, 0, b), expected)


def field_equations(fields, constants):
    """Check the two lifted BZ equations at fixed k over the whole exterior."""
    g, left_g, x, y, rotation, z, t = fields
    alpha, chi, _ = constants
    zu, zv = derivative(z, 1), derivative(z, 2)
    tu, tv = derivative(t, 1), derivative(t, 2)
    jac = tu * zv - tv * zu
    physical_sign(jac.constant, EDGES[0])
    physical_sign(jac.den, EDGES[0])
    same(determinant(g), -(chi / alpha) * (chi / alpha) * t)

    def gradient(m):
        du, dv = (
            mapped(m, lambda q: derivative(q, 1)),
            mapped(m, lambda q: derivative(q, 2)),
        )
        return (
            mapped(du, lambda q: q * zv / jac) - mapped(dv, lambda q: q * zu / jac),
            mapped(dv, lambda q: q * tu / jac) - mapped(du, lambda q: q * tv / jac),
        )

    # The Killing change is constant and the seed frame still has raw columns.
    # G_z G^-1 acts on the left, so G_z G^-1 (Q^T G_raw) = (Q^T G_raw)_z.
    gt, gz = gradient(g)
    glt, glz = gradient(left_g)
    xt, xz = gradient(x)
    yt, yz = gradient(y)
    j = rotation.T @ matrix([[0, 0, 0], [0, -1, 0], [0, 0, 1]])
    inverse = mapped(adjugate(g), lambda q: -q * (alpha / chi) * (alpha / chi) / t)
    jt, jz = gt @ inverse, gz @ inverse
    same(jt @ left_g, glt)
    same(jz @ left_g, glz)
    base = x + mapped(j, lambda q: q * t)
    two_t_yt = mapped(yt, lambda q: 2 * t * q)
    same(xz - 2 * left_g + two_t_yt, jz @ base)
    same(2 * xt + yz, jz @ y)
    same(2 * (glt + yt), jz @ j)
    same(2 * xt + 4 * j - yz, 2 * (jt @ base))
    same(two_t_yt - xz + 2 * left_g + 2 * y, mapped(jt @ y, lambda q: 2 * t * q))
    same(-glz - yz + 4 * j, mapped(jt @ j, lambda q: 2 * t * q))
    print(
        "both full differential systems hold over the complete physical-coordinate and parameter field",
        flush=True,
    )


if __name__ == "__main__":
    check_cht_chart()
    ps = source_gram()
    for spin in (W, ZERO):
        print(
            "Free balanced parameters" if spin else "Independent single-spin edge",
            flush=True,
        )
        rods, fields, constants = run(spin)
        compare_to_ps(fields[0], ps, single_spin=(spin == ZERO))
        chart_data(rods, constants, spin)
        measured_spins(rods, spin)
        field_equations(fields, constants)
        calibrated_pairing(rods, fields, constants)
        phantom(rods, fields, constants)
        markings(rods, constants)
    print(
        "PASS: balanced physical PS real transport in every nondegenerate parameter case"
    )
