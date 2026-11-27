"""Check a polynomial positivity certificate modulo the normalized n=1 equations."""

import sympy as sp

from n1_positivity import E, F, H, J, K, L, N, P, W, Y, c, f, left, q, r, x


def check_certificate():
    positive_terms = q*r*(H+q)*F*(1+F) + F*P*left + r**2*(H+q)*P*f**2
    gap = q*F*r*c - positive_terms
    cofactor_n = -r*H-F*Y
    cofactor_e = L*F**2*K - W*cofactor_n
    # J is linear and monic up to sign in x. Only its quotient is needed.
    residual = L*gap - cofactor_n*N - cofactor_e*E
    quotient, remainder = sp.div(residual, J, x)
    assert sp.expand(remainder) == 0
    assert sp.expand(L**2*gap - L*(cofactor_n*N + cofactor_e*E + quotient*J)) == 0

    # Express both the multiplier and its positive terms using only signed
    # residues, positive lengths (in normalized units), and squares.
    p = H + r*L**2
    v = H + r*f**2
    assert sp.expand(p*F-v) == 0
    generated_terms = q*r*(H+q)*v*(p+v) + p*v*P*left + p**2*r**2*(H+q)*P*f**2
    assert sp.expand(q*r*p*v*c-generated_terms - p**2*gap) == 0


if __name__ == "__main__":
    check_certificate()
    print("Polynomial equality verified with explicit cofactors of N, E and J.")
