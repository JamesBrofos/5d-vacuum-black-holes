"""Track positive-length, full-symmetry data towards both four-rod reductions.

Reported errors are numerical; five_rod_system.py tests the exact collapsed
matrices. Each path fixes the known four-rod spins and surviving rod length.
"""

import numpy as np
from scipy.optimize import least_squares

from five_rod_search import generate, inspect, SIGNS


def run():
    sym, res, gauge = generate()
    points = [
        ("ring", 0, 9 / 7, 8 / 7, 0.0, 0.5, 0.0, 0.0, 0.0),
        ("static", 1, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, -1 / 3),
    ]
    for name, m, length, j1, j2, w1, w2, f0, f1 in points:
        for inner in (True, False):
            n = m + 1 if inner else m
            target = np.array([w1, w2, 0.0, 0.0, f0, f1] if inner else [w1, w2, f0, f1, 0.0, 0.0])
            sl = slice(2, 4) if inner else slice(4, 6)
            previous = target.copy()
            successful = []
            for eps in (1e-2, 3e-3, 1e-3, 3e-4, 1e-4):
                pars = [n, eps if inner else length, length if inner else eps, j1, j2]

                def physical(q):
                    x = q.copy()
                    x[sl] *= eps
                    return x

                # Solve finite-rod gauge conditions or, at singular reduced
                # branches, directly use all spectral residues of C Q.
                opts = [previous.copy()]
                for slope in (-1.0, -0.5, 0.0, 0.5, 1.0):
                    v = target.copy()
                    v[sl] = [0.0, slope]
                    opts.append(v)
                admissible = []
                for seed in opts:
                    sol = least_squares(
                        lambda q: sym(*pars, *physical(q)),
                        seed,
                        max_nfev=280,
                        ftol=1e-13,
                        gtol=1e-13,
                        xtol=1e-13,
                    )
                    x = physical(sol.x)
                    v = [*pars, *x]
                    hit = inspect(v, sym, res)
                    if hit:
                        r, err = hit
                        if max(abs(gauge(*v))) <= 1e-7:
                            admissible.append((max(abs(x - target)), sol.x, err, min(SIGNS * r)))
                if admissible:
                    distance, previous, err, margin = min(admissible, key=lambda row: row[0])
                    successful.append((eps, distance, err, margin))
            print(name, "shrink", "D" if inner else "E", successful, flush=True)


if __name__ == "__main__":
    run()
