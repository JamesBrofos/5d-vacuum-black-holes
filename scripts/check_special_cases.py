"""Check the transcription in lens_system.py against the paper's solved special cases.

Section 3 of arXiv:2012.00381 solves the system in three special cases and prints the
balance quantity C for each. This script substitutes those solutions into the general
equations and compares C with the printed formulas. The static case is checked exactly;
the spinning cases at sample points with 60-digit arithmetic.

Run with ``uv run python scripts/check_special_cases.py``.
"""

import mpmath as mp
import sympy as sp

from lens_system import (
    balance,
    denominator,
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

mp.mp.dps = 60
TOLERANCE = mp.mpf(10) ** -40


def main() -> None:
    check_static()
    check_first_singly_spinning()
    check_second_singly_spinning_n_one()
    check_second_singly_spinning_general_n()
    check_myers_perry_limit()
    print("All special cases match the general equations.")


def check_static() -> None:
    """Section 3.1: j1 = j2 = 0, solved exactly in terms of a parameter t > |n|."""
    t = sp.symbols("t", real=True)
    solution = {
        j1: 0,
        j2: 0,
        w1: 0,
        w2: 0,
        f0: 0,
        f1: -n / (t**2 - n**2),
        lam_d: (t + n**2) / (t**2 - n**2),
    }
    for equation in moduli_equations():
        assert sp.simplify(equation.subs(solution)) == 0, equation
    printed = t * (1 + t) * (t**2 + n**2 * (1 + t)) / (t**2 - n**2) ** 2
    assert sp.simplify(balance().subs(solution) - printed) == 0
    assert sp.simplify(denominator().subs(solution) - solution[lam_d] * (t + n**2)) == 0
    print("static case: exact match")


def check_first_singly_spinning() -> None:
    """Section 3.2: j2 = 0, parameterized by (t, v) on Branch 1."""
    for n_value, t, v in [(1, 2, "0.3"), (2, 3, "-0.5"), (3, 5, "0.7"), (5, 9, "0.1")]:
        t, v = mp.mpf(t), mp.mpf(v)
        assert v**2 < 1 and t > mp.sqrt(1 - v**2) * abs(n_value)
        lam = (t + n_value**2) * (1 - v**2) ** 2 / (t**2 - n_value**2 * (1 - v**2) ** 2)
        u = -v / mp.sqrt(1 + lam)
        f1_value = -n_value * lam / (t + n_value**2)
        point = {
            n: n_value,
            lam_d: lam,
            f0: f1_value * u,
            f1: f1_value,
            w1: (n_value * f1_value - 1) * u,
            w2: f1_value * u,
            j2: 0,
        }
        point[j1] = point[w1] - u * (n_value * f1_value + lam)
        denominator_value = t**2 - n_value**2 * (1 - v**2) ** 2
        expected_c = (
            t
            * (1 - v**2) ** 2
            * (
                (n_value**2 - 1) * t**2
                + (t + 1 - v**2) * (t**2 + n_value**2 * (1 - v**2))
                + t * (1 - v**2) * (t + n_value**2)
            )
            / denominator_value**2
        )
        expected_lam_h = (
            (t**2 - n_value**2 * (1 - v**2)) * (1 - v**2) / denominator_value
        )
        _assert_solution(point)
        _assert_close(point[j1], v * mp.sqrt(1 + lam))
        _assert_close(_evaluate(horizon_rod_length(), point), expected_lam_h)
        _assert_close(_evaluate(balance(), point), expected_c)
    print("first singly spinning case (j2 = 0): match")


def check_second_singly_spinning_n_one() -> None:
    """Section 3.3.1: j2 = -n j1 with n = +1 or -1, parameterized by (lambda_D, w1)."""
    for n_value, lam, w in [(1, "0.5", "0.2"), (-1, "2", "-0.1"), (1, "0.1", "0.8")]:
        lam, w = mp.mpf(lam), mp.mpf(w)
        assert w**2 < 1 / ((1 + lam) * (1 + 2 * lam))
        sign = n_value
        j1_value = w * (1 + lam) / (1 + w**2 * (1 + 2 * lam))
        point = {
            n: n_value,
            lam_d: lam,
            w1: w,
            j1: j1_value,
            j2: -n_value * j1_value,
            w2: -sign * w * (2 * (1 + lam) ** 2 - 1) / (1 + lam),
            f0: -sign * w * lam / (1 + lam),
            f1: -sign * lam**2 / (1 + 2 * lam),
        }
        lam_h = (1 - w**2 * (1 + lam) * (1 + 2 * lam)) / (1 + w**2 * (1 + 2 * lam))
        expected_c = lam_h * (1 + 2 * lam) / (1 + lam) + lam * (
            1 + 3 * lam * (1 + lam) * (2 + lam)
        ) / ((1 + lam) * (1 + 2 * lam) * (1 + w**2 * (1 + 2 * lam)))
        _assert_solution(point)
        _assert_close(_evaluate(horizon_rod_length(), point), lam_h)
        _assert_close(_evaluate(balance(), point), expected_c)
    print("second singly spinning case, n = +1 or -1: match")


def check_second_singly_spinning_general_n() -> None:
    """Section 3.3.2: j2 = -n j1 with n^2 > 1, parameterized by (t, lambda_D)."""
    for n_value, t, lam_fraction, sign in [(2, "0.5", "0.5", 1), (3, "0.3", "0.2", -1),
                                           (-2, "-0.6", "0.7", 1), (7, "0.9", "0.9", -1)]:
        t = mp.mpf(t)
        lower = t * (1 + n_value * t) / (n_value * (1 - t**2))
        upper = (
            t**2 * (n_value + t)
            + t * mp.sqrt(t**2 * (n_value + t) ** 2 + 4 * n_value * (1 - t**2) * (t + n_value))
        ) / (2 * n_value * (1 - t**2))
        lam = lower + mp.mpf(lam_fraction) * (upper - lower)
        assert n_value * t > 0 and 1 - t**2 > 0 and lower < lam < upper
        k = t * (1 + n_value * t) - n_value * lam * (1 - t**2)
        w_squared = -lam * (1 - t**2) * k / (
            t * (1 + lam) * (1 + n_value * t) ** 2 * (t * (n_value + t) - lam * (1 - t**2))
        )
        w = sign * mp.sqrt(w_squared)
        j1_value = -k / (t * w * (n_value**2 - 1) * (1 + n_value * t))
        w2_value = (
            k
            - t * w**2 * ((1 + n_value * t) * (1 + n_value * (t - n_value) * (1 + lam))
                          - (n_value**2 - 1) * lam)
        ) / (n_value * w * k)
        point = {
            n: n_value,
            lam_d: lam,
            w1: w,
            w2: w2_value,
            j1: j1_value,
            j2: -n_value * j1_value,
            f0: -t * w,
            f1: -t * lam / (1 + n_value * t),
        }
        lam_h = (1 + n_value * t) * (
            t**2 * (n_value + t) * (1 + lam) - n_value * (1 - t**2) * lam**2
        ) / (t * lam * (n_value**2 - 1) * (1 - t**2))
        expected_c = (
            lam / (n_value**2 - 1)
            + lam_h * lam * (n_value + 2 * t) / (t * (1 + n_value * t))
            + t * (n_value + t) * ((n_value**2 - 2) + n_value * t) * (1 + lam)
            / ((1 - t**2) * (n_value**2 - 1))
        )
        _assert_solution(point)
        _assert_close(_evaluate(horizon_rod_length(), point), lam_h)
        _assert_close(_evaluate(balance(), point), expected_c)
    print("second singly spinning case, n^2 > 1: match")


def check_myers_perry_limit() -> None:
    """End of section 3.4: as lambda_D -> 0 a doubly spinning solution tends to Myers-Perry.

    Solve the four equations for (f0, f1, j1, j2) at small lambda_D and fixed angular
    velocities, then compare with the Myers-Perry values and the limit of C printed in
    the paper. Unlike the singly spinning cases, this exercises every term of the system.
    """
    lam = mp.mpf(10) ** -12
    unknowns = [f0, f1, j1, j2]
    for n_value, w1_value, w2_value in [(1, "0.3", "0.4"), (2, "-0.5", "0.2"), (3, "0.6", "-0.7")]:
        a, b = mp.mpf(w1_value), mp.mpf(w2_value)
        common = 1 - a**2 * b**2
        j1_limit, j2_limit = a * (1 - b**2) / common, b * (1 - a**2) / common
        fixed = {n: n_value, lam_d: lam, w1: a, w2: b}
        residuals = sp.lambdify(
            unknowns, [e.subs(fixed) for e in moduli_equations()], "mpmath"
        )
        root = mp.findroot(
            lambda *x: residuals(*x), (b * lam, mp.mpf(0), j1_limit, j2_limit)
        )
        point = fixed | dict(zip(unknowns, root))
        _assert_solution(point)
        limit_tolerance = mp.mpf(10) ** -9
        assert abs(point[j1] - j1_limit) < limit_tolerance
        assert abs(point[j2] - j2_limit) < limit_tolerance
        assert abs(point[f0] - b * lam) < limit_tolerance * lam
        lam_h = _evaluate(horizon_rod_length(), point)
        assert abs(lam_h - (1 - a**2) * (1 - b**2) / common) < limit_tolerance
        assert abs(_evaluate(balance(), point) - (1 - a**2) ** 2 / common) < limit_tolerance
    print("Myers-Perry limit of the doubly spinning system: match")


def _assert_solution(point: dict) -> None:
    for equation in moduli_equations():
        residual = _evaluate(equation, point)
        assert abs(residual) < TOLERANCE, (equation, residual)


def _assert_close(actual: mp.mpf, expected: mp.mpf) -> None:
    assert abs(actual - expected) < TOLERANCE * (1 + abs(expected)), (actual, expected)


def _evaluate(expression: sp.Expr, point: dict) -> mp.mpf:
    return sp.lambdify(list(point), expression, "mpmath")(*point.values())


if __name__ == "__main__":
    main()
