"""Continue the zero outer-corner equation near the n=1 four-rod balanced ring."""

import json

import numpy as np
from scipy.optimize import least_squares, root

from five_rod_search import corner, describe, full_signature, generate, inspect, signature_evaluator


def run():
    sym, res, gauge = generate()
    spectral = signature_evaluator()

    def point(d, e, j2, q):
        return [1, d, e, q[0], j2, *q[1:]]

    def solve(d, e, j2, seed):
        def equations(q):
            p = point(d, e, j2, q)
            return np.r_[gauge(*p), corner(res(*p))[0][1]]

        sol = root(equations, seed, tol=1e-11)
        p = point(d, e, j2, sol.x)
        hit = inspect(p, sym, res)
        if hit and max(abs(equations(sol.x))) < 1e-7 and full_signature(p, spectral):
            return sol.x, hit[0]
        return None

    anchor = solve(0.01, 9 / 7, 0.0, [8 / 7, 0.5, 0.0, 0.0, -0.01, 0.0, 0.0])
    if not anchor:
        raise RuntimeError("could not continue from the balanced four-rod ring")
    p = point(0.01, 9 / 7, 0.0, anchor[0])
    print("outer-corner control", json.dumps(describe(p, anchor[1], max(abs(sym(*p))))), flush=True)
    # Check a point on each side of the partially balanced sample.
    for j1 in (1.145, 1.160):
        fixed = [1, 0.01, 9 / 7, j1, 0.0]
        sol = least_squares(
            lambda x: sym(*fixed, *x), anchor[0][1:], gtol=1e-13, ftol=1e-13, xtol=1e-13
        )
        p = [*fixed, *sol.x]
        hit = inspect(p, sym, res)
        assert hit and full_signature(p, spectral)
        print("fixed-spin neighbour", j1, corner(hit[0])[0].tolist(), flush=True)
    base = anchor
    count = 0
    best = None
    for elist in (
        [9 / 7, 1, 0.7, 0.5, 0.3, 0.2, 0.12, 0.08, 0.05],
        [1.7, 2.3, 3.0, 4.0, 6.0, 9.0, 14.0, 22.0, 35.0, 55.0, 90.0],
    ):
        prev_e = base
        for e in elist:
            at_e = solve(0.01, e, 0.0, prev_e[0])
            if not at_e:
                break
            prev_e = at_e
            previous = at_e
            ds = [
                0.01,
                0.018,
                0.032,
                0.056,
                0.1,
                0.18,
                0.32,
                0.56,
                1.0,
                1.8,
                3.2,
                5.6,
                10.0,
                18.0,
                32.0,
                56.0,
            ]
            for d in ds:
                at_d = solve(d, e, 0.0, previous[0])
                if not at_d:
                    break
                previous = at_d
                for sign in (1.0, -1.0):
                    q = at_d[0]
                    prev_corner = None
                    for j2 in sign * np.array(
                        [0.0, 0.035, 0.07, 0.14, 0.21, 0.28, 0.35, 0.42, 0.5, 0.65, 0.85, 1.1]
                    ):
                        if j2 == 0 and sign < 0:
                            continue
                        hit = solve(d, e, j2, q)
                        if not hit:
                            break
                        q, r = hit
                        count += 1
                        raw, rel = corner(r)
                        p = point(d, e, j2, q)
                        if best is None or abs(rel[0]) < abs(best["relative"][0]):
                            best = describe(p, r, max(abs(sym(*p))))
                        if prev_corner is not None and prev_corner * raw[0] < 0:
                            # Crossing along a continued branch. Try both balance
                            # conditions with both spins now free and lengths fixed.
                            def all_equations(x):
                                state = [1, d, e, *x]
                                return np.r_[gauge(*state), corner(res(*state))[0]]

                            sol = root(all_equations, p[3:], tol=1e-12)
                            test = [1, d, e, *sol.x]
                            inspect(test, sym, res)
                        prev_corner = raw[0]
    print("outer-corner continuation", count, json.dumps(best), flush=True)


if __name__ == "__main__":
    run()
