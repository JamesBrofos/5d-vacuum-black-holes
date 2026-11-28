"""Numerical continuation and balance searches for the family in five-rod-structures.md.

Run with .venv/bin/python scripts/five_rod_search.py. All algebra comes from
five_rod_system.py. A potential balanced interior solution stops the entire run.
"""

import argparse
import json
import warnings

import numpy as np
import sympy as sp
from scipy.optimize import least_squares, root

from five_rod_system import five

SIGNS = np.array([-1, -1, 1, 1, -1, 1, -1, 1])
TOL = 1e-8


def generate():
    args = sp.symbols("n d e j1 j2 w1 w2 f0 f1 g0 g1")
    system = five(*args)
    sym = sp.lambdify(args, list(system.symmetry()), cse=True, docstring_limit=0)
    res = sp.lambdify(args, list(system.endpoint_residues()), cse=True, docstring_limit=0)
    gauge = sp.lambdify(args, list(system.lower_gauges()), cse=True, docstring_limit=0)
    return (
        (lambda *x: np.asarray(sym(*x))),
        (lambda *x: np.asarray(res(*x))),
        (lambda *x: np.asarray(gauge(*x))),
    )


def signature_evaluator():
    args = sp.symbols("n d e j1 j2 w1 w2 f0 f1 g0 g1")
    diag = five(*args).diagonal_spectral_residues()
    return sp.lambdify(args, diag.tolist(), cse=True, docstring_limit=0)


def positive_bernstein(coeff, depth=0):
    # A polynomial on [0,1] lies between its extreme Bernstein coefficients.
    tolerance = 1e-12 * np.max(abs(coeff))
    if min(coeff) > tolerance:
        return True
    if min(coeff[0], coeff[-1]) <= tolerance or depth == 12:
        return False
    rows = [coeff]
    for _ in range(3):
        rows.append((rows[-1][:-1] + rows[-1][1:]) / 2)
    left = np.array([a[0] for a in rows])
    right = np.array([a[-1] for a in reversed(rows)])
    return positive_bernstein(left, depth + 1) and positive_bernstein(right, depth + 1)


def full_signature(v, evaluate):
    h = 1 - v[3] * v[5] - v[4] * v[6]
    z = np.cumsum([0, h, v[1], v[2]])
    residues = evaluate(*v)
    for a, row in enumerate(residues):
        start = (z[a - 1] if a else z[0]) - z
        if a in (0, 4):
            end = np.full(4, -1.0 if a == 0 else 1.0)
        else:
            end = z[a] - z
        coeff = np.zeros(4)
        for i, r in enumerate(row):
            term = np.array([r])
            for j in range(4):
                if i != j:
                    term = np.convolve(term, [start[j], end[j]])
            coeff += term
        coeff /= [1, 3, 3, 1]
        # Sign of the common denominator and the horizon determinant convention.
        coeff *= (-1) ** (4 - a) * (-1 if a == 1 else 1)
        if not positive_bernstein(coeff):
            return False
    return True


def corner(r):
    pairs = r[4:].reshape(2, 2)
    raw = -pairs.sum(axis=1)
    return raw, raw / np.maximum(1e-30, np.abs(pairs).sum(axis=1))


def describe(v, r, err):
    raw, rel = corner(r)
    return dict(
        params=np.round(v, 12).tolist(),
        residues=np.round(r, 12).tolist(),
        balance=raw.tolist(),
        relative=rel.tolist(),
        symmetry=float(err),
    )


def inspect(v, sym, res):
    if not np.all(np.isfinite(v)) or min(v[1], v[2], 1 - v[3] * v[5] - v[4] * v[6]) <= 0:
        return None
    err = np.max(np.abs(sym(*v)))
    if not np.isfinite(err) or err > TOL:
        return None
    r = res(*v)
    if np.all(np.isfinite(r)) and np.min(SIGNS * r) > 0:
        raw, rel = corner(r)
        if min(np.max(np.abs(raw)), np.max(np.abs(rel))) <= TOL:
            print(
                "STOP: endpoint-admissible balanced candidate",
                json.dumps(describe(v, r, err)),
                flush=True,
            )
            raise SystemExit(2)
        return r, err
    return None


def bounded_symmetry(sym, v):
    result = sym(*v)
    return np.nan_to_num(result, nan=1e20, posinf=1e20, neginf=-1e20)


def run(windings, targeted):
    sym, res, gauge = generate()
    evaluate_signature = signature_evaluator()
    # Every search uses the same exact static seed as method control.
    control = np.array([2, 1, 1, 0, 0, 0, 0, 0, -0.5, 0, 0.0])
    assert np.max(abs(sym(*control))) < 1e-13
    assert np.allclose(res(*control), [-1 / 3, -1 / 2, 1 / 2, 4, -1, 0.5, -1.5, 0.25])
    for n in windings:
        rng = np.random.default_rng(20261128 + n)
        stats = dict(
            n=n,
            grid=0,
            accepted=0,
            full_signature=0,
            directed=0,
            directed_roots=0,
            directed_reject_sign=0,
        )
        min_norm, best = np.inf, None
        minimum = [np.inf, np.inf]
        maximum = [-np.inf, -np.inf]
        viable = []
        rejected = None
        length_pairs = [
            (0.12, 0.15),
            (0.2, 1.0),
            (1.0, 0.2),
            (1.0, 1.0),
            (0.55, 2.5),
            (2.5, 0.55),
            (3.0, 3.0),
            (0.12, 6.0),
            (6.0, 0.12),
        ]
        exact_seeds = {}
        if n >= 2:
            for t in [0.5, n - 1.0, n - 0.75]:
                e = t / (n * (n - 1) - t * t)
                d = t * e
                exact_seeds[d, e] = np.array([0.0, 0.0, 0.0, -d / n, 0.0, 0.0])
                if (d, e) not in length_pairs:
                    length_pairs.append((d, e))
        for d, e in length_pairs:
            fixed = [n, d, e, 0.0, 0.0]
            # Static seeds for the real physical sheet and alternate algebraic sheets.
            guess = np.array(
                [0.0, 0.0, 0.0, -n * d / (1 + n * n), 0.0, -(n - 1) * e / (1 + (n - 1) ** 2)]
            )
            seeds = [guess] + [
                guess + [0, 0, 0, d * a, 0, e * b] for a, b in rng.uniform(-1.8, 1.8, (4, 2))
            ]
            if (d, e) in exact_seeds:
                seeds.insert(0, exact_seeds[d, e])
            static = []
            for x in seeds:
                sol = least_squares(
                    lambda q: bounded_symmetry(sym, [*fixed, *q]),
                    x,
                    max_nfev=160,
                    xtol=1e-13,
                    gtol=1e-13,
                    ftol=1e-13,
                )
                v = [*fixed, *sol.x]
                if inspect(v, sym, res) and all(np.linalg.norm(sol.x - s) > 1e-5 for s in static):
                    static.append(sol.x)
            # Follow each endpoint-admissible seed along sixteen spin rays.
            # Each accepted point is distinct within the same length pair and ray.
            for seed in static:
                for phi in np.arange(16) * np.pi / 8:
                    previous = seed
                    for t in [0.12, 0.28, 0.48, 0.68, 0.85, 1.02, 1.22, 1.50, 1.85]:
                        j = t * np.array([np.cos(phi), np.sin(phi)])
                        p = [n, d, e, *j]
                        stats["grid"] += 1
                        sol = root(lambda q: gauge(*p, *q), previous, tol=1e-10)
                        v = [*p, *sol.x]
                        hit = inspect(v, sym, res)
                        if not hit:
                            # Full symmetry fallback near a branch turning point.
                            sol = least_squares(
                                lambda q: bounded_symmetry(sym, [*p, *q]),
                                previous,
                                max_nfev=75,
                                xtol=1e-12,
                                gtol=1e-12,
                                ftol=1e-12,
                            )
                            v = [*p, *sol.x]
                            hit = inspect(v, sym, res)
                        if not hit:
                            break
                        r, err = hit
                        previous = sol.x
                        stats["accepted"] += 1
                        stats["full_signature"] += int(full_signature(v, evaluate_signature))
                        raw, rel = corner(r)
                        minimum = np.minimum(minimum, rel)
                        maximum = np.maximum(maximum, rel)
                        score = np.max(abs(rel))
                        if score < min_norm:
                            min_norm, best = score, describe(v, r, err)
                        viable.append((score, v))

        # Simultaneously solve twelve spectral conditions and two signed balances
        # for both spins, both velocities and all four finite-rod potentials.
        # Keep the selected positive lengths fixed, so the search cannot collapse a rod.
        sources = []
        if viable:
            ordered = sorted(viable, key=lambda sv: sv[0])
            sources = [v for _, v in ordered[: targeted // 3]]
            sources += [viable[i][1] for i in rng.integers(len(viable), size=targeted - len(sources))]
        for index, v0 in enumerate(sources):
            p = v0[:3]
            x = np.array(v0[3:])
            if index % 4 in (1, 2):
                x += rng.normal(0, 0.28 if index % 4 == 1 else 0.7, len(x))
            elif index % 4 == 3:
                x = rng.uniform(-1.4, 1.4, len(x))

            def objective(q):
                allv = [*p, *q]
                return np.nan_to_num(
                    np.r_[sym(*allv), corner(res(*allv))[0]], nan=1e20, posinf=1e20, neginf=-1e20
                )

            sol = least_squares(objective, x, max_nfev=420, xtol=1e-12, ftol=1e-12, gtol=1e-12)
            stats["directed"] += 1
            candidate = [*p, *sol.x]
            inspect(candidate, sym, res)
            if max(abs(objective(sol.x))) < TOL:
                stats["directed_roots"] += 1
                if (
                    1 - candidate[3] * candidate[5] - candidate[4] * candidate[6] > 0
                    and min(SIGNS * res(*candidate)) <= 0
                ):
                    stats["directed_reject_sign"] += 1
                    if rejected is None:
                        rejected = describe(candidate, res(*candidate), max(abs(sym(*candidate))))

        stats.update(
            min_relative=np.asarray(minimum).tolist(),
            max_relative=np.asarray(maximum).tolist(),
            best=best,
            rejected=rejected,
        )
        print(json.dumps(stats), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, nargs="+", default=[0, 1, 2, 3, -1, -2])
    cli.add_argument("--targeted", type=int, default=72)
    args = cli.parse_args()
    with warnings.catch_warnings(), np.errstate(all="ignore"):
        warnings.simplefilter("ignore", RuntimeWarning)
        run(args.n, args.targeted)
