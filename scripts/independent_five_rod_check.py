"""Independent check of the five-rod Lean definitions, from the 2020 paper.

Claude Code wrote this check without reading or importing the study's five-rod scripts
(`five_rod_system.py` and the scripts built on it). It extends the rod matrices of
`independent_reduction_check.py` from four rods to the same-side five-rod family
(0,1) | H | (n,1) | (n-1,1) | (1,0) of `notes/five-rod-structures.md`, and checks:

1. Collapsing either finite rod (zero length and zero potential jump) gives exactly the
   four-rod adapted matrices of `independent_reduction_check.py`, which were checked
   against the 2021 paper. Deleting D leaves winding n-1 and deleting E leaves winding n.
2. With the exterior potentials f^L and f^R left unknown, symmetry of C0 P1 P2 P3 P4
   identically in k fixes three of their four components at the Lean witness. The last
   (a common shift of both spatial components) is fixed by requiring the exterior
   potentials to vanish at their own infinities. The values agree with `leftPotential`
   and `rightPotential` in `lean/VacuumBlackHoles/FiveRodMatrices.lean`.
3. At the rotating witness of `FiveRodSliceWitness.lean` and the static control of
   `FiveRodReductionControls.lean`, the eight endpoint residues equal the values Lean
   proves. At the rotating witness the six lower gauges vanish, C0 Q is symmetric, and
   the time Ernst potentials have 1/z coefficients -j2/2 (left) and -j1/2 (right).

Conventions are those of the four-rod check: units 8M/(3 pi) = 1, lam = 2 ell, residues
in the spectral parameter k, and the adapted entry with index 2 belongs to the rod vector.

Run with `uv run python scripts/independent_five_rod_check.py`.
"""

import random

import sympy as sp

import independent_reduction_check as four

k, eps = four.k, four.eps
R = sp.Rational
C0 = sp.diag(-1, 1, -1)
RODS = ("L", "H", "D", "E", "R")

# Field names follow `Data` in FiveRodMatrices.lean: (lamD, f0, f1, j1, j2, w1, w2) for
# the four-rod parameters, then e = lam_E and g = f^E.
ROTATING = dict(n=1, lamD=R(1258623, 2896577), e=R(1252125, 2896577),
                j1=R(2285360, 2896577), j2=0, w1=R(125, 224), w2=R(891, 8480),
                f0=R(8037, 59360), f1=R(-7600509, 23172616), g0=R(-45, 1484),
                g1=R(298125, 2896577))
ROTATING_LEAN = (R(-1325, 4312), R(-3242529, 10067456), R(1, 2), R(804399944, 314525313),
                 R(-10, 9), R(103880, 139847), R(-539, 388), R(70225, 181188))
STATIC = dict(n=2, lamD=1, e=1, j1=0, j2=0, w1=0, w2=0, f0=0, f1=R(-1, 2), g0=0, g1=0)
STATIC_LEAN = (R(-1, 3), R(-1, 2), R(1, 2), 4, -1, R(1, 2), R(-3, 2), R(1, 4))


def main() -> None:
    check_collapses()
    check_exterior_potentials()
    check_witness(ROTATING, ROTATING_LEAN, full=True)
    check_witness(STATIC, STATIC_LEAN, full=False)
    print("All independent five-rod checks passed.")


def check_collapses() -> None:
    """Deleting a finite rod gives the four-rod matrices exactly."""
    rng = random.Random(20261128)
    for _ in range(3):
        point = {name: R(rng.randint(-9, 9), rng.randint(1, 7))
                 for name in ("f0", "f1", "j1", "j2", "w1", "w2", "g0", "g1")}
        point |= dict(n=rng.choice([-2, 0, 1, 3]), lamD=R(rng.randint(1, 9), 4),
                      e=R(rng.randint(1, 9), 5))
        deleted_e = point | dict(e=0, g0=0, g1=0)
        deleted_d = point | dict(lamD=0, f0=0, f1=0)
        mine_e = rod_matrices(deleted_e)
        mine_d = rod_matrices(deleted_d)
        ref_e = four_rod_reference(point["n"], point["lamD"], point["f0"], point["f1"], point)
        ref_d = four_rod_reference(point["n"] - 1, point["e"], point["g0"], point["g1"], point)
        for mine, ref, kept in [(mine_e, ref_e, "D"), (mine_d, ref_d, "E")]:
            pairs = {"L": "left", "H": "horizon", kept: "finite", "R": "right"}
            for rod, name in pairs.items():
                difference = (mine[rod] - ref[name]).applyfunc(sp.cancel)
                assert difference == sp.zeros(3, 3), (rod, point)
    print("deleting either finite rod gives the four-rod matrices exactly at 3 points")


def check_exterior_potentials() -> None:
    """Symmetry and vanishing at infinity fix f^L and f^R at the rotating witness."""
    unknown = sp.symbols("a0 a1 b0 b1")
    exterior = (unknown[:2], unknown[2:])
    q = transfer_product(ROTATING, exterior)
    skew = (C0 * q - (C0 * q).T).applyfunc(lambda entry: sp.fraction(sp.cancel(entry))[0])
    equations = set()
    for entry in skew:
        equations.update(sp.Poly(entry, k).coeffs())
    [symmetric] = sp.solve(list(equations), unknown, dict=True)
    free = [symbol for symbol in unknown if symbol not in symmetric]
    assert len(free) == 1, symmetric
    exterior = tuple(tuple(sp.sympify(c).subs(symmetric) for c in pair) for pair in exterior)
    limits = potentials_at_infinity(rod_matrices(ROTATING, exterior))
    solutions = sp.solve(limits, free, dict=True)
    assert len(solutions) == 1, solutions
    found = {symbol: sp.sympify(symmetric.get(symbol, symbol)).subs(solutions[0])
             for symbol in unknown}
    expected = dict(zip(unknown, sum(exterior_potentials(ROTATING), ())))
    assert found == expected, (found, expected)
    print("symmetry of C0 Q fixes three exterior potentials; vanishing at infinity fixes")
    print("  the fourth; all four match FiveRodMatrices.lean")


def check_witness(point: dict, lean: tuple, full: bool) -> None:
    """Compare the eight residues with Lean, and for the rotating point the other conditions."""
    z = endpoints(point)
    matrices = rod_matrices(point)
    residues = []
    for index, rod in enumerate(RODS):
        poles = ([z[index - 1]] if index > 0 else []) + ([z[index]] if index < 4 else [])
        residues += [four._residue(matrices[rod][2, 2], pole) for pole in poles]
    assert tuple(residues) == lean, (residues, lean)
    inner, outer = -(residues[4] + residues[5]), -(residues[6] + residues[7])
    print(f"n={point['n']}: eight residues match Lean; corner gaps {inner}, {outer}")
    if not full:
        return
    for rod, pole in [("H", z[0]), ("D", z[1]), ("E", z[2])]:
        for column in (0, 1):
            assert _residue_or_zero(matrices[rod][2, column], pole) == 0, (rod, column)
    q = transfer_product(point)
    assert (C0 * q - (C0 * q).T).applyfunc(sp.cancel) == sp.zeros(3, 3)
    left, right = charges(matrices)
    assert left == -sp.sympify(point["j2"]) / 2 and right == -point["j1"] / 2
    print("  six lower gauges vanish, C0 Q is symmetric in k, both charges match")


def charges(matrices: dict[str, sp.Matrix]) -> tuple[sp.Expr, sp.Expr]:
    """The 1/z coefficients of the left and right time Ernst potentials at infinity."""
    left = matrices["L"][2, 0] / matrices["L"][2, 2]
    right = matrices["R"][0, 2] / matrices["R"][2, 2]
    return _expansion(left, 1), _expansion(right, 1)


def potentials_at_infinity(matrices: dict[str, sp.Matrix]) -> list[sp.Expr]:
    """Limits of the two Ernst potentials on each exterior rod at its own infinity."""
    left = matrices["L"].row(2) / matrices["L"][2, 2]
    right = matrices["R"].col(2) / matrices["R"][2, 2]
    return [_expansion(ratio, 0) for ratio in (left[0], left[1], right[0], right[1])]


def _residue_or_zero(expression: sp.Expr, pole: sp.Expr) -> sp.Expr:
    """Residue at a pole of order at most one, which is zero when the pole cancels."""
    numerator, denominator = sp.fraction(sp.cancel(sp.together(expression)))
    if sp.simplify(denominator.subs(k, pole)) != 0:
        return sp.Integer(0)
    return four._residue(expression, pole)


def _expansion(expression: sp.Expr, order: int) -> sp.Expr:
    """The coefficient of k^(-order) in the expansion of expression at large k."""
    series = sp.series(sp.cancel(expression.subs(k, 1 / eps)), eps, 0, order + 1).removeO()
    return sp.simplify(series.coeff(eps, order))


def rod_matrices(point: dict, exterior: tuple | None = None) -> dict[str, sp.Matrix]:
    """Adapted matrices Ftilde on the five rods, by the 2020 products (119)."""
    p1, p2, p3, p4 = transitions(point, exterior)
    bases = rod_bases(point)
    full = {
        "L": -C0.inv() * (p1 * p2 * p3 * p4).T,
        "H": -p1.inv() * C0.inv() * (p2 * p3 * p4).T,
        "D": -(p1 * p2).inv() * C0.inv() * (p3 * p4).T,
        "E": -(p1 * p2 * p3).inv() * C0.inv() * p4.T,
        "R": -(p1 * p2 * p3 * p4).inv() * C0.inv(),
    }
    return {rod: bases[rod].inv() * full[rod] * bases[rod].inv().T for rod in RODS}


def transfer_product(point: dict, exterior: tuple | None = None) -> sp.Matrix:
    p1, p2, p3, p4 = transitions(point, exterior)
    return p1 * p2 * p3 * p4


def transitions(point: dict, exterior: tuple | None = None) -> list[sp.Matrix]:
    """P_i = X_a(z_i, k)^{-1} X_{a+1}(z_i, k), in the order of 2020 (Padef)."""
    v = {name: sp.sympify(value) for name, value in point.items()}
    f_left, f_right = exterior or exterior_potentials(point)
    bases = rod_bases(point)
    z = endpoints(point)
    # Each junction pairs the lower rod's upper-end potential with the upper rod's
    # lower-end potential: chi(z1) = 0, chi(z2) = j, and each finite axis rod runs from
    # zero at its lower end to its own f at its upper end.
    junctions = [
        ("L", f_left, "H", (0, 0)),
        ("H", (v["j1"], v["j2"]), "D", (0, 0)),
        ("D", (v["f0"], v["f1"]), "E", (0, 0)),
        ("E", (v["g0"], v["g1"]), "R", f_right),
    ]
    return [rod_x(bases[lower], low, z[i]).inv() * rod_x(bases[upper], high, z[i])
            for i, (lower, low, upper, high) in enumerate(junctions)]


def exterior_potentials(point: dict) -> tuple[tuple, tuple]:
    """f^L and f^R, summing each finite rod's contribution as in the four-rod (25)."""
    v = {name: sp.sympify(value) for name, value in point.items()}
    n = v["n"]
    f_left = (v["w2"] - v["f0"] - v["g0"], -v["w2"] * v["j1"] - v["f1"] - v["g1"])
    f_right = (-v["w1"] + n * v["f0"] + (n - 1) * v["g0"],
               v["w1"] * v["j2"] - n * (v["lamD"] + n * v["f1"])
               - (n - 1) * (v["e"] + (n - 1) * v["g1"]))
    return f_left, f_right


def rod_bases(point: dict) -> dict[str, sp.Matrix]:
    v = {name: sp.sympify(value) for name, value in point.items()}

    def finite(winding: sp.Expr) -> sp.Matrix:
        return sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -winding, 1]])

    return {
        "L": sp.eye(3),
        "H": sp.Matrix([[-v["w1"], -v["w2"], 1], [1, 0, 0], [0, 1, 0]]),
        "D": finite(v["n"]),
        "E": finite(v["n"] - 1),
        "R": sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
    }


def rod_x(basis: sp.Matrix, potential: tuple, z: sp.Expr) -> sp.Matrix:
    core = sp.Matrix([[-1, 0, potential[0]], [0, -1, potential[1]], [0, 0, 2 * (k - z)]])
    return basis * core * basis.inv()


def endpoints(point: dict) -> list[sp.Expr]:
    """z1..z4 in k, with lam_H = 1 - w1 j1 - w2 j2 from the mass normalization."""
    v = {name: sp.sympify(value) for name, value in point.items()}
    h = 1 - v["w1"] * v["j1"] - v["w2"] * v["j2"]
    return [sp.Integer(0), h / 2, (h + v["lamD"]) / 2, (h + v["lamD"] + v["e"]) / 2]


def four_rod_reference(n: int, lam: sp.Expr, a0: sp.Expr, a1: sp.Expr, point: dict) -> dict:
    """The four-rod matrices of the earlier check, with the surviving finite rod's data."""
    values = {four.n: n, four.lam_d: lam, four.f0: a0, four.f1: a1}
    values |= {getattr(four, name): point[name] for name in ("j1", "j2", "w1", "w2")}
    full = four._with_horizon_length(values)
    return four.rod_matrices(full, paper_2020_order=True)


if __name__ == "__main__":
    main()
