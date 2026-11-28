"""Prove the terminal-mass discriminant using one exact Bernstein rectangle."""
from fractions import Fraction
import sympy as sp

from ring_weighted_terminal_polynomial import bernstein


def check():
    L, z = sp.symbols("L z")
    u = L*z
    N, A, J = 1-u, 1-u+L*(1+u), L+(1-L)*u
    s, a, d = L**2*J*u/N, N/A, L*J*u*(1+N**2)/2
    numerator = (2*N+2*L**2*J*u+L*N)*(2*A-L*J*u*(1+N**2)*A-L*N)-4*A*N
    assert sp.cancel(numerator-4*A*N*((1+s+L/2)*(1-d-L*a/2)-1)) == 0
    polynomial = sp.Poly(sp.cancel(numerator/L**2),L,z,domain=sp.QQ)
    coefficients = bernstein(polynomial)
    assert polynomial.degree_list() == (11,7)
    assert min(min(row) for row in coefficients) == Fraction(16,55)
    print("Positive discriminant margin on one exact rectangle: all 96 coefficients ≥ 16/55.")


if __name__ == "__main__":
    check()
