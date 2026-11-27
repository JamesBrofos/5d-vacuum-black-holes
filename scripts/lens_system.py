"""The algebraic system for the L(n,1) black lens of Lucietti and Tomlinson (2021).

Equation numbers refer to arXiv:2012.00381v2, whose LaTeX source is in
``references/lucietti-tomlinson-2021/source/BLpaperv2.tex``. The seven unknowns are the
dimensionless parameters of equation (24): the finite rod length ``lam_d`` (lambda_D),
the Ernst potentials ``f0`` and ``f1`` (f^D_0, f^D_1), the angular momenta ``j1``, ``j2``
and the angular velocities ``w1``, ``w2`` (omega_1, omega_2). The rod vector of the
finite axis rod is (n, 1).

The finite-endpoint residues used in (19) and (20) are in ``residues.py``.
"""

import sympy as sp

n, lam_d, f0, f1, j1, j2, w1, w2 = sp.symbols("n lam_d f0 f1 j1 j2 w1 w2", real=True)
UNKNOWNS = (lam_d, f0, f1, j1, j2, w1, w2)


def horizon_rod_length() -> sp.Expr:
    """Return lambda_H from the asymptotic conditions (25)."""
    return 1 - w1 * j1 - w2 * j2


def angular_momentum_equations() -> list[sp.Expr]:
    """Return the two conditions (26) on the angular momenta, as expressions equal to 0."""
    return [
        j1 - (w1 - w1 * j2 * (w2 - f0) + (lam_d + n * f1) * (w1 - n * f0)),
        j2 - (-f0 + (1 - w1 * j1) * (w2 - f0) - f1 * (w1 - n * f0)),
    ]


def denominator() -> sp.Expr:
    """Return D from equation (28). The paper shows D != 0 on the moduli space."""
    return (
        (1 - w1 * j1) * (1 - j1 * (w1 - n * w2))
        - (j2 + n * j1) * f0
        + (2 * n * lam_d - w1 * j2 + (n**2 - 1) * f1) * _rod_factor()
    )


def ernst_potential_equations() -> list[sp.Expr]:
    """Return the consistency conditions (27) with D cleared, as expressions equal to 0."""
    return [
        f0 * denominator() - lam_d * (j2 + n * j1 - _rod_factor() * (w1 - n * f0)),
        f1 * denominator() + lam_d**2 * _rod_factor(),
    ]


def balance() -> sp.Expr:
    """Return C from equation (37). A regular black lens needs C = 0."""
    return (
        (1 - w1 * j1) * (1 - j1 * (w1 - n * w2) + 2 * lam_d)
        - (j2 + n * j1) * f0
        + ((n**2 - 2) * f1 - w1 * j2) * _rod_factor()
        + (n * (n**2 - 2) * f1 + n**2 * (1 - w2 * j2 + lam_d) - 1) * lam_d
    )


def moduli_equations() -> list[sp.Expr]:
    """Return the four equations (26) and (27) that define the unbalanced moduli space."""
    return angular_momentum_equations() + ernst_potential_equations()


def _rod_factor() -> sp.Expr:
    """Return n + j2 (omega_1 - n omega_2), which appears in (27), (28) and (37)."""
    return n + j2 * (w1 - n * w2)
