"""Target both corner equations at fixed positive horizon length and one free control."""

import argparse
import csv
import json
from pathlib import Path
import warnings

import numpy as np
from scipy.optimize import root
from scipy.stats import qmc

from five_rod_search import SIGNS, TOL, corner, full_signature
from five_rod_surface_map import DEFAULT_DATA, Matrices, PARAMS, bounded, from_horizon, horizon, horizon_coordinates


def run(n, power, directory):
    matrices = Matrices()
    inputs = []
    with (DEFAULT_DATA / f"n{n:+d}.csv").open() as source:
        for row in csv.DictReader(source):
            p = np.array([float(row[key]) for key in PARAMS])
            if abs(p[3]) > 1e-4 and abs(p[4]) > 1e-8 and 0.01 <= horizon(p) <= 0.999:
                inputs.append(p)
    coords = np.array([horizon_coordinates(p) for p in inputs])
    hs = np.array([horizon(p) for p in inputs])
    tracker = {"winding": n, "starting_points": len(inputs), "attempts": 0,
               "evaluations": 0, "signed_symmetric_evaluations": 0, "best": None}
    seen = set()
    marker = directory / "discovery.json"
    if marker.exists():
        raise SystemExit("A discovery candidate is pending.")

    def evaluate(p):
        tracker["evaluations"] += 1
        if not np.isfinite(p).all():
            return np.full(8, 1e12)
        h_actual = horizon(p)
        if not np.isfinite(h_actual) or min(h_actual, p[1], p[2]) <= 0:
            return np.full(8, 1e12)
        gauges, residues = matrices.gauges_residues(p)
        if not np.isfinite(gauges).all() or not np.isfinite(residues).all():
            return np.full(8, 1e12)
        raw, rel = corner(residues)
        if not np.isfinite(raw).all() or not np.isfinite(rel).all():
            return np.full(8, 1e12)
        if min(SIGNS * residues) > 0:
            skew_entries = matrices.symmetry(p)
            if np.isfinite(skew_entries).all() and np.max(np.abs(skew_entries)) <= TOL:
                skew = float(np.max(np.abs(skew_entries)))
                tracker["signed_symmetric_evaluations"] += 1
                worst = float(max(abs(rel)))
                record = {"parameters": p.tolist(), "h": h_actual, "raw": raw.tolist(),
                          "relative": rel.tolist(), "skew": skew}
                if worst <= TOL:
                    marker.write_text(json.dumps(record, indent=2) + "\n")
                    raise SystemExit(f"Discovery threshold reached. See {marker}")
                key = tuple(float(f"{value:.10g}") for value in p)
                if key not in seen:
                    seen.add(key)
                    best = tracker["best"]
                    if best is None or worst < max(map(abs, best["relative"])):
                        spectral = matrices.spectral(*p)
                        if np.isfinite(spectral).all() and full_signature(p, lambda *_: spectral):
                            tracker["best"] = record
        scale = 1 + np.repeat(abs(residues[[1, 3, 5]]), 2)
        return bounded(np.r_[gauges / scale, rel])

    controls = qmc.Sobol(4, scramble=True, seed=28112610 + n).random_base2(power)
    for i, (a, b, c, d) in enumerate(controls):
        h = 10**(-2 + 2*a) * 0.999
        distances = abs(np.log(hs / h))
        nearby = np.argsort(distances)[:max(12, len(inputs)//12)]
        idx = nearby[min(int(b*len(nearby)), len(nearby)-1)]
        x = coords[idx].copy()
        if i % 2:
            h = hs[idx]
        # Fix a length ratio, the spin angle, or the orthogonal velocity.
        pivot = (0, 1, 2, 4)[i % 4]
        if i % 3:
            x[pivot] += (2*c-1) * (0.45 if pivot in (2, 4) else 1.1)
        free = [k for k in range(9) if k != pivot]
        def equations(values):
            z = x.copy()
            z[free] = values
            return evaluate(from_horizon(n, h, z))
        tracker["attempts"] += 1
        sol = root(equations, x[free], tol=1e-11,
                   options={"maxfev": 190, "factor": 0.25 + d})
        equations(sol.x)
    tracker["distinct_endpoint_admissible_iterates"] = len(seen)
    result = directory / f"interior-n{n:+d}.json"
    result.write_text(json.dumps(tracker, indent=2) + "\n")
    print(result, tracker, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, nargs="+", default=[0, 1])
    ap.add_argument("--power", type=int, default=9)
    ap.add_argument("--directory", type=Path, required=True)
    args = ap.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    with warnings.catch_warnings(), np.errstate(all="ignore"):
        warnings.simplefilter("ignore", RuntimeWarning)
        for winding in args.n:
            run(winding, args.power, args.directory)
