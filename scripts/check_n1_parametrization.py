"""Check the quadratic parametrization and the left axis certificate at n = 1."""

import sympy as sp

import lens_system as system
from residues import residues


def equal(left, right=0):
    difference = sp.cancel(left - right)
    assert difference == 0, difference


def check_chart():
    w, a, b, r, q, x = sp.symbols("w a b r q x")
    f = w - a
    L = 1 - w*a
    U = r*L
    I = 1 - U
    H = 1 - w**2 - r*L**2
    W = w - U*a
    K = r*(f - q*a)
    A = W - K
    F = 1 + r*(a**2 - 1)
    P = 1 + r*a**2
    Y = x - w*W + a*K
    X = F*x - w**2*F**2 + r**2*f**2 + q*(F - r)
    J = I - x - K*(a-b)
    E = (x - w*W)*b - W + q*a + a*x
    V = (x - w*A)*(x - A*(a-b)) - x*W*f + (2*q - w*K)*I - q
    PL = H*(x - w*A) + x*K*f + q*I*(x - w*W)
    normalized_balance = U**2 + H + x - w*A + q*(1+I)

    equal(F*(1-w**2), H + r*f**2)
    equal(J, H + b*K - Y)
    equal(r*(E+a*J), r*b*Y - P*K)
    equal(V - W*E - L*X, -(x-2*w*W+w*K)*J)
    equal(r*(Y*(Y-H))-P*K**2, r*K*E + r*(a*K-Y)*J)
    equal(r*PL, F*(r*(q+1-w**2)*Y+K**2))
    equal(F*(P*(q+1-w**2)+Y-H), r*(H+q)+X)
    equal(F*Y, r*q-P*(F*q+r*f**2)+X)
    equal(F*normalized_balance, (H+q)*(F+r*(1-F))+X)
    equal(U*(I+q)-w*K, r*(H+q))

    physical = {
        system.n: 1, system.lam_d: q/x, system.j1: A/x, system.j2: K/x,
        system.w1: w, system.w2: b+f, system.f0: f, system.f1: -I*q/x,
    }
    h = system.horizon_rod_length()
    right = residues()["R-"] * 2*system.lam_d*(h+system.lam_d)
    left = residues()["L+"] * (-2*h*(h+system.lam_d))
    e1, e2, e3, e4 = (e.subs(physical) for e in system.moduli_equations())
    difference_D = V-(2*q-w*K)*J
    equal(x*h.subs(physical), H-J)
    equal(x*e1, w*J)
    equal(x*(e1+e2), -E)
    equal(x**2*system.denominator().subs(physical)-q, difference_D)
    equal(x**2*e3, f*difference_D - q*a*J)
    equal(x**3*e4, -I*q*difference_D - q**2*J)
    equal(x**2*right.subs(physical), q*(r*(H+q)-U*J))
    equal(x**2*left.subs(physical), PL-J*(x-w*A))

    # The square completion off the equations, with its Ernst residual exposed.
    square = system.denominator()*(1+system.f1/system.lam_d)**2
    square += system.lam_d*(h+1-system.w1*system.j1+system.lam_d-system.f1)
    equal(x**2*square.subs(physical), q*normalized_balance + U**2*difference_D-q*J)
    equal(((system.balance()-square)*system.lam_d**2).subs(physical),
          -(system.f1+2*system.lam_d).subs(physical)*e4)

    # The inverse uses only F, r and Y as denominators before recovering t = 1/x.
    root_x = w**2*F-r**2*f**2/F+q*(r/F-1)
    equal(X.subs(x, root_x))
    quadratic = r*Y*(Y-H)-P*K**2
    polynomial = sp.Poly(sp.cancel(quadratic.subs(x, root_x)*F**2), q)
    assert polynomial.degree() == 2
    equal(J.subs(b, P*K/(r*Y)), -quadratic/(r*Y))
    equal((E+a*J).subs(b, P*K/(r*Y)))
    print("Both chart reconstructions, the angular and Ernst equations, and the sign identities agree.")

    # A doubly spinning rational root, including the locus a = 0 omitted by the earlier chart.
    point = {w: sp.Rational(1, 4), a: 0, r: sp.Rational(11, 12), q: sp.Rational(3, 32)}
    point[x] = root_x.subs(point)
    equal(point[x], sp.Rational(5, 16))
    equal(Y.subs(point), sp.Rational(1, 4))
    equal(quadratic.subs(point))
    point[b] = (P*K/(r*Y)).subs(point)
    original = {symbol: sp.sympify(value).subs(point) for symbol, value in physical.items()}
    for equation in system.moduli_equations():
        equal(equation.subs(original))
    equal(h.subs(original), sp.Rational(1, 15))
    equal(system.denominator().subs(original), sp.Rational(24, 25))
    equal(system.balance().subs(original), sp.Rational(1463, 1200))
    expected = {"L+": -sp.Rational(11, 2), "H-": -sp.Rational(1, 8),
                "H+": sp.Rational(1, 24), "D-": 24, "D+": -6, "R-": sp.Rational(11, 24)}
    for label, result in residues().items():
        equal(result.subs(original), expected[label])
    print("The rational doubly spinning point satisfies all six strict endpoint signs.")


def check_controls():
    point = {
        system.n: 0, system.lam_d: sp.Rational(9, 7), system.w1: sp.Rational(1, 2),
        system.j1: sp.Rational(8, 7), system.j2: 0, system.w2: 0,
        system.f0: 0, system.f1: 0,
    }
    equal(system.balance().subs(point))
    t = (system.denominator()/system.lam_d).subs(point)
    equal(system.horizon_rod_length().subs(point)/t, 3)
    w = point[system.w1]
    r = 2*residues()["R-"].subs(point)
    equal(1-w**2-r*(1-w**2)**2)
    equal(1+r*(w**2-1))
    for equation in system.moduli_equations():
        equal(equation.subs(point))
    print("The balanced n=0 ring has C=0 and fails the n=1 coordinate identities.")


if __name__ == "__main__":
    check_chart()
    check_controls()
