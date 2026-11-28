"""Exact four-rod balanced ring data in the LT 2020 normalization (§5.6)."""
import sympy as sp

from general_rod_system import Axis, GeneralRodSystem, verify_signed


def balanced_ring(omega1, t, sign2=1):
    """Use (262), (266)–(270), including the upper singly spinning boundary."""
    w, t = map(sp.sympify, (omega1, t))
    if w.has(sp.Float) or t.has(sp.Float) or sign2 not in (-1, 1):
        raise ValueError("use exact parameters and a sign for omega2")
    z = w**2
    if not (0 < 1-z < t-1 and t <= (1-z)+1/(1-z)):
        raise ValueError("outside the nondegenerate balanced branch")
    d = (1-z)/(z*(t+z))
    w2 = sign2*sp.sqrt(t**2*(z**2-(t-2)*(1-z))/(z*(t-1+z)*(t-2+2*z)))
    j1 = (1+(t-1+2*z)*(t-1+z))/(w*(t+z)**2)
    j2 = w2*(t-1+z)*(t-2+2*z)/(t*(t+z)**2)
    rod = Axis((0, 1), (1, 0), d, w2*(1-z)/t, -w2*w*d/t)
    model = GeneralRodSystem([], [rod], (j1, j2), (w, w2))
    assert sp.simplify(model.h-d*(t-2+z)) == 0
    return model


def two_spin_control(sign1=1, sign2=1):
    return balanced_ring(sign1*sp.Rational(2, 3), sp.Rational(17, 9), sign2)


if __name__ == "__main__":
    q = sp.Rational
    for wsign in (-1, 1):
        for second in (-1, 1):
            model = two_spin_control(wsign, second)
            r = verify_signed(model)
            assert r == tuple(map(q, ("-2/5", "-5/24", "5/18", "8/15", "-9/10", "9/10")))
            assert not any(model.balance())
            print("two-spin ring", model.spins, model.velocities, "h", model.h)
    model = balanced_ring(q(1, 2), q(3, 4)+q(4, 3))
    assert verify_signed(model)[-2:] == (-q(2, 3), q(2, 3)) and not any(model.balance())
