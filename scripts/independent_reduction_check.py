"""Independent check of the residue formulas and moduli equations, from the 2020 paper.

Claude Code wrote this check without reading the study's own residue derivation
(`notes/residues.md`, `scripts/residues.py`). It builds the rod matrices of the general
solution in Lucietti and Tomlinson, arXiv:2008.12761, for the four-rod black lens of
arXiv:2012.00381, and checks:

1. The order of the transition matrices. The 2020 continuity argument gives
   P_a = X_a(z_a, k)^{-1} X_{a+1}(z_a, k) (2020, equation Padef). With the order printed
   in 2021 equation (12), the left axis entry has no pole at z1, which is impossible.
2. All six endpoint residues against `lean/VacuumBlackHoles/Residues.lean`, at random rational
   points (only the asymptotic relations (25) are used, so the formulas must agree
   everywhere), and at the static, balanced-ring and three-residue witness points.
3. The paper's identities D = 2 lam_H lam_D r_D^- and C = -2 lam_D (lam_H + lam_D)
   (r_D^+ + r_R^-), with D from (28) and C from (37), symbolically.
4. Equation (27) from the gauge condition b^D(z2) = 0, and equation (26) from the 1/z
   terms of b^L_0 and b^R_0 at infinity, symbolically.

Conventions: units 8M/(3 pi) = 1, so Omega = omega, chi(z2) = j, b = f and ell = lam / 2.
Axis rods use the alternate (transposed) form for a != R, as in the 2021 paper; diagonal
entries, and hence residues, do not depend on that choice.

Run with `uv run python scripts/independent_reduction_check.py` (a few minutes).
"""

import random

import sympy as sp

n, lam_d, lam_h, f0, f1, j1, j2, w1, w2, k, eps = sp.symbols(
    "n lam_d lam_h f0 f1 j1 j2 w1 w2 k eps", real=True
)
R = sp.Rational
STATIC = {n: 1, lam_d: 1, f0: 0, f1: R(-1, 3), j1: 0, j2: 0, w1: 0, w2: 0}
RING = {n: 0, lam_d: R(9, 7), f0: 0, f1: 0, j1: R(8, 7), j2: 0, w1: R(1, 2), w2: 0}
WITNESS = {n: 1, lam_d: R(7, 4), f0: R(-3, 2), f1: R(-7, 4), j1: R(5, 16), j2: R(-1, 16),
           w1: R(1, 2), w2: R(-15, 2)}


def main() -> None:
    check_transition_order()
    check_residues_at_points()
    check_identities()
    check_moduli_equations()
    print("All independent checks passed.")


def check_transition_order() -> None:
    """With the order printed in 2021 (12), the left axis entry has no pole at z1."""
    point = _with_horizon_length(STATIC)
    misprinted = rod_matrices(point, paper_2020_order=False)
    denominator = sp.fraction(sp.cancel(misprinted["left"][2, 2]))[1]
    assert denominator.subs(k, 0) != 0, "expected no pole at z1 with the misprinted order"
    correct = rod_matrices(point, paper_2020_order=True)
    assert sp.fraction(sp.cancel(correct["left"][2, 2]))[1].subs(k, 0) == 0
    print("transition order: 2020 (Padef) gives the required pole at z1; 2021 (12) does not")


def check_residues_at_points() -> None:
    """Compare all six residues with the Lean formulas at exact rational points."""
    rng = random.Random(20261127)
    points = [STATIC, RING, WITNESS]
    for _ in range(6):
        points.append({n: rng.choice([-3, -2, -1, 1, 2, 3, 5]),
                       **{s: R(rng.randint(-9, 9), rng.randint(1, 7))
                          for s in (f0, f1, j1, j2, w1, w2)},
                       lam_d: R(rng.randint(1, 9), rng.randint(1, 5))})
    checked = 0
    for point in points:
        full = _with_horizon_length(point)
        if full[lam_h] == 0 or full[lam_h] + full[lam_d] == 0:
            continue
        mine = residues(rod_matrices(full, paper_2020_order=True), full)
        lean = lean_residues(full)
        assert mine == lean, (point, mine, lean)
        checked += 1
    print(f"six residues match Residues.lean exactly at {checked} rational points")
    print(f"  static n=1,t=2: {residues_at(STATIC)}")
    print(f"  balanced ring : {residues_at(RING)}")
    print(f"  witness       : {residues_at(WITNESS)}")


def check_identities() -> None:
    """D = 2 lam_H lam_D r_D^- and C = -2 lam_D (lam_H + lam_D)(r_D^+ + r_R^-)."""
    matrices = rod_matrices(None, paper_2020_order=True)
    z2, z3 = lam_h / 2, lam_h / 2 + lam_d / 2
    finite = matrices["finite"][2, 2]
    r_d_minus = _residue(finite, z2)
    r_d_plus = _residue(finite, z3)
    r_r_minus = _residue(matrices["right"][2, 2], z3)
    lam_h_value = 1 - w1 * j1 - w2 * j2
    d_check = sp.simplify((paper_d() - 2 * lam_h * lam_d * r_d_minus).subs(lam_h, lam_h_value))
    c_check = sp.simplify((paper_c() + 2 * lam_d * (lam_h + lam_d) * (r_d_plus + r_r_minus))
                          .subs(lam_h, lam_h_value))
    assert d_check == 0 and c_check == 0
    print("identities for D (28) and C (37) hold symbolically")


def check_moduli_equations() -> None:
    """(27) from b^D(z2) = 0, and (26) from the 1/z terms at infinity."""
    matrices = rod_matrices(None, paper_2020_order=True)
    lam_h_value = 1 - w1 * j1 - w2 * j2
    rod = _rod_factor()
    eq27 = [f0 * paper_d() - lam_d * (j2 + n * j1 - rod * (w1 - n * f0)),
            f1 * paper_d() + lam_d**2 * rod]
    z2 = lam_h / 2
    finite = matrices["finite"]
    for mu in (0, 1):
        top = sp.cancel(sp.together(finite[2, mu]) * (k - z2)).subs(k, z2)
        bottom = sp.cancel(sp.together(finite[2, 2]) * (k - z2)).subs(k, z2)
        value = sp.together(sp.simplify((top / bottom).subs(lam_h, lam_h_value)))
        numerator = sp.fraction(value)[0]
        assert sp.expand(numerator - eq27[mu]) == 0 or sp.expand(numerator + eq27[mu]) == 0
    eq26 = [j1 - (w1 - w1 * j2 * (w2 - f0) + (lam_d + n * f1) * (w1 - n * f0)),
            j2 - (-f0 + (1 - w1 * j1) * (w2 - f0) - f1 * (w1 - n * f0))]
    left = sp.together(matrices["left"][2, 0] / matrices["left"][2, 2])
    right = sp.together(matrices["right"][0, 2] / matrices["right"][2, 2])
    for expression, target, equation in [(right, -j1 / 2, eq26[0]), (left, -j2 / 2, eq26[1])]:
        series = sp.series(expression.subs(k, 1 / eps).subs(lam_h, lam_h_value), eps, 0, 2)
        coefficient = series.removeO().coeff(eps, 1)
        assert sp.expand(coefficient - target - equation / 2) == 0
    print("equations (26) and (27) follow from the asymptotic and gauge conditions")


def rod_matrices(point: dict | None, paper_2020_order: bool) -> dict[str, sp.Matrix]:
    """Return the adapted matrices Ftilde for the left, horizon, finite and right rods."""
    values = point or {}

    def value(symbol: sp.Symbol) -> sp.Expr:
        return values.get(symbol, symbol)

    nn, ld, lh = value(n), value(lam_d), value(lam_h)
    a0, a1, b1, b2, o1, o2 = (value(s) for s in (f0, f1, j1, j2, w1, w2))
    z1, z2, z3 = sp.Integer(0), lh / 2, lh / 2 + ld / 2
    f_left = (o2 - a0, -o2 * b1 - a1)
    f_right = (-o1 + nn * a0, o1 * b2 - nn * (ld + nn * a1))
    l_left = sp.eye(3)
    l_horizon = sp.Matrix([[-o1, -o2, 1], [1, 0, 0], [0, 1, 0]])
    l_finite = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -nn, 1]])
    l_right = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])

    def x(basis: sp.Matrix, potential: tuple, z: sp.Expr) -> sp.Matrix:
        core = sp.Matrix([[-1, 0, potential[0]], [0, -1, potential[1]], [0, 0, 2 * (k - z)]])
        return basis * core * basis.inv()

    def transition(lower: sp.Matrix, upper: sp.Matrix) -> sp.Matrix:
        return lower.inv() * upper if paper_2020_order else lower * upper.inv()

    p1 = transition(x(l_left, f_left, z1), x(l_horizon, (0, 0), z1))
    p2 = transition(x(l_horizon, (b1, b2), z2), x(l_finite, (0, 0), z2))
    p3 = transition(x(l_finite, (a0, a1), z3), x(l_right, f_right, z3))
    c_inv = sp.diag(-1, 1, -1).inv()
    f_l = -c_inv * (p1 * p2 * p3).T
    f_h = -p1.inv() * c_inv * (p2 * p3).T
    f_d = -(p1 * p2).inv() * c_inv * p3.T
    f_r = -(p1 * p2 * p3).inv() * c_inv
    return {
        "left": f_l,
        "horizon": l_horizon.inv() * f_h * l_horizon.inv().T,
        "finite": l_finite.inv() * f_d * l_finite.inv().T,
        "right": l_right.inv() * f_r * l_right.inv().T,
    }


def residues(matrices: dict[str, sp.Matrix], point: dict) -> tuple:
    """Return (r_L^+, r_H^-, r_H^+, r_D^-, r_D^+, r_R^-) at a numeric point."""
    z2 = point[lam_h] / 2
    z3 = z2 + point[lam_d] / 2
    return (
        _residue(matrices["left"][2, 2], 0),
        _residue(matrices["horizon"][2, 2], 0),
        _residue(matrices["horizon"][2, 2], z2),
        _residue(matrices["finite"][2, 2], z2),
        _residue(matrices["finite"][2, 2], z3),
        _residue(matrices["right"][2, 2], z3),
    )


def residues_at(point: dict) -> tuple:
    full = _with_horizon_length(point)
    return residues(rod_matrices(full, paper_2020_order=True), full)


def lean_residues(point: dict) -> tuple:
    """The six residue formulas of lean/VacuumBlackHoles/Residues.lean."""
    nn, ld, lh = point[n], point[lam_d], point[lam_h]
    a0, a1, b1, b2, o1, o2 = (point[s] for s in (f0, f1, j1, j2, w1, w2))

    def finite(x: sp.Expr) -> sp.Expr:
        j = b2 + nn * b1
        return (x * (x + o2 * j) + (o2 - a0) * j
                + ((nn**2 - 1) * a1 - b1 * o2 - b2 * o1 + nn * (lh + 2 * ld - x)) * (o1 * j + nn * x))

    def horizon(q: sp.Expr) -> sp.Expr:
        delta, w, b = o1 - nn * o2, o1 - nn * a0, a0 + a1 * (o1 - nn * o2)
        kk = o2 * (1 - o1 * b1) - a0 - o1 * a1
        return ((q + ld) * (1 - o1 * (w + (q + ld) * delta))
                - (b + q * o2) * (kk + lh * o2 + o1 * (2 * nn * ld + nn**2 * a1 - o1 * b2)
                                  + q * (nn * o1 - o2)))

    right = (ld + nn * a1) * (1 - o2 * b2 + ld) + a1 * o1 * b2
    return tuple(sp.simplify(v) for v in (
        -(lh * (1 - o1 * b1) + b2 * a0 + a1 * (o1 * (b2 + nn * b1) - nn)) / (2 * lh * (lh + ld)),
        -horizon(lh) / (2 * lh * (lh + ld)),
        horizon(0) / (2 * lh * ld),
        finite(lh) / (2 * lh * ld),
        -finite(lh + ld) / (2 * ld * (lh + ld)),
        right / (2 * ld * (lh + ld)),
    ))


def paper_d() -> sp.Expr:
    """D from equation (28) of the 2021 paper."""
    return ((1 - w1 * j1) * (1 - j1 * (w1 - n * w2)) - (j2 + n * j1) * f0
            + (2 * n * lam_d - w1 * j2 + (n**2 - 1) * f1) * _rod_factor())


def paper_c() -> sp.Expr:
    """C from equation (37) of the 2021 paper."""
    return ((1 - w1 * j1) * (1 - j1 * (w1 - n * w2) + 2 * lam_d) - (j2 + n * j1) * f0
            + ((n**2 - 2) * f1 - w1 * j2) * _rod_factor()
            + (n * (n**2 - 2) * f1 + n**2 * (1 - w2 * j2 + lam_d) - 1) * lam_d)


def _rod_factor() -> sp.Expr:
    return n + j2 * (w1 - n * w2)


def _with_horizon_length(point: dict) -> dict:
    """Add lam_H from (25), keeping every value exact (Python ints would give float halves)."""
    exact = {symbol: sp.sympify(value) for symbol, value in point.items()}
    return exact | {lam_h: 1 - exact[w1] * exact[j1] - exact[w2] * exact[j2]}


def _residue(expression: sp.Expr, pole: sp.Expr) -> sp.Expr:
    """Residue at a simple pole: the value of (k - pole) * expression at k = pole."""
    numerator, denominator = sp.fraction(sp.cancel(sp.together(expression)))
    quotient, remainder = sp.div(sp.expand(denominator), k - pole, k)
    assert sp.simplify(remainder) == 0, "expected a simple pole"
    return sp.simplify(numerator.subs(k, pole) / quotient.subs(k, pole))


if __name__ == "__main__":
    main()
