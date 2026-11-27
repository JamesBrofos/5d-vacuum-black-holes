"""Reproduce the spin projection in Figure 2 of arXiv:2012.00381v2.

Run uv run python scripts/explore_n1.py --compare-paper. Index grid points by
multiples of the paper's 0.02 spin spacing. All root searches use floats.
"""

import argparse
import re
import subprocess
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import root

from lens_system import (
    balance,
    denominator,
    ernst_potential_equations,
    f0,
    f1,
    horizon_rod_length,
    j1,
    j2,
    lam_d,
    moduli_equations,
    n,
    w1,
    w2,
)
from residues import matrix_residues


ROD_LENGTHS = (0.002, 0.02, 0.1, 0.3, 0.7, 1.5, 4.0, 12.0, 40.0, 150.0, 1000.0)
RESIDUE_SIGNS = {"L+": -1, "H-": -1, "H+": 1, "D-": 1, "D+": -1, "R-": 1}
PAPER_FIGURE = (
    Path(__file__).resolve().parents[1]
    / "references/lucietti-tomlinson-2021/source/n12310ModSpace.pdf"
)


def check_candidate_chart():
    """Check the rational reconstruction of (26) and degree of the remaining equation."""
    a, b, s, z = sp.symbols("a b s z")
    w = (1 - s)*a + s*z
    f = s*(z - a)
    T = 1 - w*b - z*(a - b)*(s - (1 - s)*w*b)
    N = 1 - s*z*a - (1 - s)*b**2
    K = (1 - s)*(1 - w*z)*b
    J = z*N - K
    E = z*N*(1 + w*b) - (a + b)*T
    assert sp.expand(N - T - (a - b)*K) == 0
    assert sp.expand(J - w*T + w*b*K - (1 - s)*E) == 0
    assert sp.expand(K + f*T - (T - w*J)*b - s*E) == 0
    Q = (1 - 2*s)*E - s*a*((T - w*J)*(1 - z*(a - b)) - z*f*T - w*K)
    assert sp.Poly(Q, b).degree() == 2


def prepare_equations():
    """Certify the scaled equations and two identities before compiling the solver."""
    h = sp.Symbol("h", real=True)
    residues = matrix_residues(h, lam_d)
    ring = {
        n: 0, lam_d: sp.Rational(9, 7), j1: sp.Rational(8, 7), w1: sp.Rational(1, 2),
        j2: 0, w2: 0, f0: 0, f1: 0, h: sp.Rational(3, 7),
    }
    assert all(e.subs(ring) == 0 for e in [*moduli_equations(), balance()])
    assert horizon_rod_length().subs(ring) == ring[h]
    assert denominator().subs(ring) == sp.Rational(9, 49)
    assert all(sign * residues[k].subs(ring) > 0 for k, sign in RESIDUE_SIGNS.items())
    check_candidate_chart()

    H = horizon_rod_length()
    D = denominator().subs(n, 1)
    C = balance().subs(n, 1)
    bracket = H + 1 - w1 * j1 + lam_d - f1
    square = D * (1 + f1 / lam_d) ** 2 + lam_d * bracket
    error = (C - square) * lam_d**2
    e4 = ernst_potential_equations()[1].subs(n, 1)
    assert sp.expand(error + (f1 + 2 * lam_d) * e4) == 0

    x, y, p, q = coordinates = sp.symbols("x y p q")
    inv, frac = sp.symbols("inv frac")
    physical = {
        f0: frac * p, f1: lam_d * frac * q,
        w1: frac * p + inv * x, w2: frac * p + y,
    }
    R = 1 + j2 * (inv * x - y)
    S = j1 + j2
    Dscaled = inv * (
        (1 - physical[w1] * j1) * (1 - j1 * (inv*x - y))
        - S * physical[f0] - physical[w1] * j2 * R
    ) + 2 * frac * R
    eqs = sp.Matrix([
        j1 - physical[w1] * (1 - j2 * y) - frac * (1 + frac * q) * x,
        j2 + physical[f0] - (1 - physical[w1] * j1) * y + frac**2 * q * x,
        p * Dscaled - S + R * inv * x,
        q * Dscaled + R,
    ])
    scaled = {inv: 1 / (1 + lam_d), frac: lam_d / (1 + lam_d)}
    canonical = [e.subs(n, 1).subs(physical) for e in moduli_equations()]
    rescaling = (1, 1, lam_d, lam_d**2)
    for lhs, rhs, scale in zip(eqs, canonical, rescaling):
        assert sp.cancel((lhs * scale - rhs).subs(scaled)) == 0
    assert sp.expand(S * (1 + physical[w1]*y) - x - y - eqs[0] - eqs[1]).subs(
        frac, 1 - inv
    ).expand() == 0

    args = (coordinates, j1, j2, inv, frac)
    equations = sp.lambdify(args, list(eqs), "numpy", cse=True)
    jacobian = sp.lambdify(args, eqs.jacobian(coordinates), "numpy", cse=True)
    invariants = sp.lambdify(
        (f0, f1, w1, w2, j1, j2, lam_d, h),
        [D, C, bracket, *(sign * residues[key].subs(n, 1) for key, sign in RESIDUE_SIGNS.items())],
        "numpy", cse=True,
    )
    return equations, jacobian, invariants


def scan(equations, jacobian, invariants, stride, lengths):
    """Continue in the two spins from the static solution separately for each length."""
    seen = set()
    counts = [0, 0, 0]
    least_c = (np.inf, None)
    least_bracket = (np.inf, None)
    for length in lengths:
        inv = 1 / (1 + length)
        frac = length / (1 + length)
        static = np.array([0., 0., 0., -(1 + length) / (1 + 2 * length)])
        previous = {}
        for i in range(0, 76, stride):
            spin1 = i / 50
            this = {}
            for direction in (1, -1):
                neighbour = None
                start = 0 if direction == 1 else stride
                if direction == -1:
                    neighbour = this.get(0)
                for abs_k in range(start, 51, stride):
                    k = direction * abs_k
                    spin2 = k / 50
                    args = (spin1, spin2, inv, frac)
                    seeds = [a for a in (neighbour, previous.get(k)) if a is not None]
                    if not seeds and i == 0 and k == 0:
                        seeds = [static]
                    for seed in seeds:
                        result = root(equations, seed, args=args, jac=jacobian, tol=2e-11)
                        if not np.all(np.isfinite(result.x)) or max(abs(result.fun)) > 2e-10:
                            continue
                        x, y, p, q = result.x
                        f0_value = frac*p
                        f1_value = length*frac*q
                        w1_value = f0_value + inv*x
                        w2_value = f0_value + y
                        h = 1 - w1_value*spin1 - w2_value*spin2
                        if h <= 1e-8:
                            continue
                        counts[0] += 1
                        D, C, bracket, *signed = invariants(
                            f0_value, f1_value, w1_value, w2_value, spin1, spin2, length, h
                        )
                        if not np.all(np.isfinite([D, C, bracket, *signed])) or min(signed) <= 1e-8:
                            counts[1] += 1
                            continue
                        if abs(C) < 1e-9 * max(1, abs(D), length**2):
                            raise RuntimeError(
                                f"Check possible balanced solution at {(spin1, spin2, length)}, "
                                f"coordinates {result.x!r}, C={C}, lambda_H={h}"
                            )
                        counts[2] += 1
                        seen.add((i, k))
                        this[k] = result.x
                        if C < least_c[0]:
                            least_c = C, (spin1, spin2, length)
                        if bracket < least_bracket[0]:
                            least_bracket = bracket, (spin1, spin2, length)
                        break
                    neighbour = this.get(k)
            previous = this
        print(f"lambda_D {length:g}, cumulative projection {len(seen)}", flush=True)
    return seen, counts, least_c, least_bracket


def paper_dots():
    """Read the point centers of the upper left panel from the authors' vector graphic."""
    svg = subprocess.check_output(["pdftocairo", "-svg", str(PAPER_FIGURE), "-"], text=True)
    starts = re.findall(
        r'<path fill-rule="evenodd" fill="rgb\(0%, 0%, 0%\)" fill-opacity="1" '
        r'd="M ([\d.]+) ([\d.]+) C', svg
    )
    left, right, top, bottom = 24.0, 298.917969, 7.5, 282.417969
    dots = set()
    for right_edge, center_y in starts:
        cx = float(right_edge) - 0.5
        cy = float(center_y)
        if not (left - 0.01 <= cx <= right + 0.01 and top - 0.01 <= cy <= bottom + 0.01):
            continue
        i = (cx - left) * 75 / (right - left)
        k = (0.5 * (bottom + top) - cy) * 100 / (bottom - top)
        if max(abs(i - round(i)), abs(k - round(k))) > 0.01:
            raise ValueError(f"Marker off the paper's spin grid at {(cx, cy)}")
        dots.add((round(i), round(k)))
    if not dots:
        raise ValueError("Could not identify the black point markers in the source PDF")
    return dots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stride", type=int, choices=(1, 2, 5), default=1)
    parser.add_argument("--lengths", type=float, nargs="+", default=ROD_LENGTHS)
    parser.add_argument("--compare-paper", action="store_true", help="requires pdftocairo")
    parser.add_argument("--plot", type=Path, help="requires matplotlib, saves the requested plot")
    args = parser.parse_args()
    if any(d <= 0 or not np.isfinite(d) for d in args.lengths):
        parser.error("Each rod length must be finite and positive")
    equations = prepare_equations()
    seen, counts, least_c, least_bracket = scan(*equations, args.stride, args.lengths)
    print("Positive-length converged attempts, residue rejections, accepted roots:", counts)
    print("Smallest C and square remainder bracket:", least_c, least_bracket)
    printed = None
    if args.compare_paper:
        printed = {(i,k) for i,k in paper_dots() if i % args.stride == k % args.stride == 0}
        print(f"Published {len(printed)}, common {len(printed & seen)}, "
              f"scan only {len(seen - printed)}, paper only {len(printed - seen)}")
        for i in range(0, 71, 10):
            bounds = []
            for points in (seen, printed):
                ks = [k / 50 for j, k in points if j == i]
                bounds.append((min(ks), max(ks)) if ks else None)
            print(f"j1={i/50:g}, j2 ranges {bounds}")
    if args.plot:
        import matplotlib.pyplot as plt

        fig, ax = plt.subplots(figsize=(6, 5))
        if printed:
            ax.scatter(*np.asarray(sorted(printed)).T / 50, s=7, c="0.75", label="Figure 2")
        ax.scatter(*np.asarray(sorted(seen)).T / 50, s=1.5, c="black", label="Computed")
        ax.set(xlabel=r"$j_1$", ylabel=r"$j_2$", xlim=(-0.01, 1.51), ylim=(-1.01, 1.01))
        ax.legend()
        fig.tight_layout()
        fig.savefig(args.plot, dpi=180)


if __name__ == "__main__":
    main()
