"""Exact coordinate, residue and balance checks for notes/n1-positivity.md."""

import sympy as sp

from lens_system import balance, denominator, f0, f1, horizon_rod_length
from lens_system import j1, j2, lam_d, moduli_equations, n, w1, w2
from residues import residues


def zero(expr):
    assert sp.expand(expr) == 0, sp.factor(expr)


def multiple(expr, divisor):
    _, remainder = sp.div(expr.expand(), divisor.expand(), b, w, a, q, r)
    zero(remainder)


w, a, b, r, q, x = sp.symbols("w a b r q x")
L = 1 - w*a
p = 1 - w**2
f = w - a
F = 1 + r*(a**2 - 1)
P = 1 + r*a**2
I = 1 - r*L
W = w - r*L*a
K = r*(f - q*a)
A = W - K
H = p - r*L**2
Y = H + K*b
J = I - x - K*(a - b)
E = (x - w*W)*b - W + q*a + a*x
N = (x - w*A)*(x - A*(a - b)) - x*W*f + (2*q - w*K)*I - q
left = H*(x - w*A) + x*K*f + q*I*(x - w*W)
c = (r*L)**2 + H + x - w*A + q*(1 + I)
Z = F*x - w**2*F**2 + r**2*f**2 - q*(r - F)
x_from_rod = I - K*(a - b)


def check_reconstruction():
    U, k, h = sp.symbols("U k h")
    right = r*(h + q) - U*(1 - U + q) + w*k
    angular = k*L - U*(w - (1 + q)*a)
    zero((r*L - U)*(h + q) - L*right + w*angular
         + U*(h - p + U*L))
    zero((k - U*(w-U*a) + a*r*(h+q)) - angular - a*right)
    zero(L*(w-U*a) - a*(p-U*L) - f)
    zero(p*F - H - r*f**2)

    physical = {n: 1, lam_d: q/x, f0: f, f1: -q*I/x,
                j1: A/x, j2: K/x, w1: w, w2: f+b}
    eq1, eq2, eq3, eq4 = moduli_equations()
    # The physical rod factor scales to I−J. The two cleared Ernst residuals
    # then lie in the ideal of J and the residual of (28), with no cancellation by L.
    den_error = N - (2*q-w*K)*J
    zero(sp.cancel(x**2*denominator().subs(physical)-q-den_error))
    zero(sp.cancel(x**2*eq3.subs(physical)-f*den_error+q*a*J))
    zero(sp.cancel(x**3*eq4.subs(physical)+q*I*den_error+q**2*J))
    zero(sp.cancel(x*horizon_rod_length().subs(physical)-H+J))
    zero(sp.cancel(x*eq1.subs(physical) - w*J))
    zero(sp.cancel(x*(eq1+eq2).subs(physical) + E))
    # The identity in the exploration note uses the second Ernst equation.
    d, h = lam_d, horizon_rod_length()
    square_error = (d**2*balance() - denominator()*(d+f1)**2
                    - d**3*(h+1-w1*j1+d-f1)+(f1+2*d)*eq4)
    zero(square_error.subs(n, 1))


def check_generic_and_exceptional():
    zero(L*Z - N + W*E + (w*W-(x-w*A))*J)
    zero(left - F*((p+q)*x - w**2*(H+q)))
    zero(F*c - (H+q)*(F+r*(1-F)) - Z)
    zero(F*Y - q*(r*(1-F)-F**2) + r*P*f**2 - Z - F*J)
    zero((r*left-F*(r*(p+q)*Y + K**2)).subs(x, x_from_rod))
    # The remaining relation is polynomially divisible by E after J eliminates x.
    multiple(r*Y*(Y-H) - P*K**2, E.subs(x, x_from_rod))
    zero(F*(P*(p+q)+Y-H) - r*(H+q) - Z - F*J)
    zero((c-(r*L)**2-Y-p*F-q*(1+F)).subs(x, x_from_rod))

    # With wa=1, x−w²=Y−aK. Only w≠0 is used in this substitution.
    def on_fiber(expr):
        zero(sp.cancel(expr.subs(x, x_from_rod).subs(a, 1/w)))

    on_fiber(H-p)
    on_fiber(K+r*(p+q)*a)
    on_fiber(x-w**2-Y+a*K)
    on_fiber(r*(a*K)*(a*K-H) - P*K**2 - r*q*a*K)


def find_multiplier():
    # Imitate a linear coefficient search in the positive monomials from the proof.
    kF, kP, kQ, kR, sq = sp.symbols("F P q r f_squared")
    coeffs = sp.symbols("c1:5")
    # Remove the common positive factor r(H+q). The two residue identities
    # replace F P ell / [r(H+q)] by F Y.
    FY = kQ*(kR*(1-kF)-kF**2)-kR*kP*sq
    target = kQ*(kF+kR*(1-kF))
    columns = [kQ*kF, kQ*kF**2, FY, kR*kP*sq]
    difference = target - sum(c*v for c, v in zip(coeffs, columns))
    equations = sp.Poly(difference, kQ, kR, kF, kP, sq).coeffs()
    solution = sp.linsolve(equations, coeffs)
    assert solution == {(1, 1, 1, 1)}, solution
    print("Unique exact multiplier-search coefficients:", tuple(next(iter(solution))))


def ring_control():
    ring = {n: 0, lam_d: sp.Rational(9,7), w1: sp.Rational(1,2),
            j1: sp.Rational(8,7), f0: 0, f1: 0, j2: 0, w2: 0}
    assert all(e.subs(ring) == 0 for e in [*moduli_equations(), balance()])
    rs = 2*residues()["R-"].subs(ring)
    point = {r: rs, w: ring[w1], a: ring[w1]-ring[f0]}
    assert rs == sp.Rational(4,3) and F.subs(point) == H.subs(point) == 0
    assert (horizon_rod_length()*lam_d/denominator()).subs(ring) == 3


if __name__ == "__main__":
    check_reconstruction()
    check_generic_and_exceptional()
    find_multiplier()
    ring_control()
    print("All n=1 polynomial identities, L=0 identities and n=0 control passed.")
