"""Check the four native boundary blocks against the regular metric in Harmark (6.1)."""

import sympy as sp

from general_rod_system import Axis, GeneralRodSystem


def check():
    q = sp.Rational
    u, v, y = sp.symbols("u v y")
    c = q(1, 7)
    b = 2 * c / (1 + c**2)

    def F(x):
        return 1 + b * x

    def G(x):
        return (1 - x**2) * (1 + c * x)

    # alpha = 8M/(3 pi), epsilon = 1/sqrt(1+c^2), scale kappa = 1.
    alpha = 8 * c / ((1 - c) * (1 + c**2))
    epsilon = 1 / sp.sqrt(1 + c**2)
    coupling = sp.sqrt(2 * b * (b - c) * (1 + b) / (1 - b))
    twist = sp.simplify(coupling * epsilon / sp.sqrt(alpha))
    radial = 2 * epsilon**2 / alpha
    assert (twist, radial) == (q(8, 25), q(3, 2))

    z = (1 - u*v) * (2 + c*u + c*v) / (u-v)**2
    doubled_weyl = radial * (z + c)
    tt = -F(v) / F(u)
    t_phi = twist * (1 + v) / F(u)
    phi_phi = -twist**2 * (1 + v)**2 / (F(v) * F(u)) - radial * F(u)*G(v) / ((u-v)**2 * F(v))
    psi_psi = radial * G(u) / (u-v)**2
    metric = sp.Matrix([[tt, t_phi, 0], [t_phi, phi_phi, 0], [0, 0, psi_psi]])

    # The four fixed-basis tuples in PublishedRingExample.branch.
    p, t, u_plus, v_plus = 7*y - 3, 7*y - 12, 7*y + 4, 7*y + 9
    w = 7*y**2 - 19*y + 16
    table = [
        (-u_plus/p, 8/p, -w/p, 0),
        (-t/v_plus, 2*t/v_plus, -4*t/v_plus, y*p/t),
        (-(4*y-3)/(4*y), t/(14*y), -t*u_plus/(49*y), 0),
        (-p/u_plus, 0, 0, y*t/p),
    ]
    ring = GeneralRodSystem([], [Axis((0, 1), (1, 0), q(9, 7))],
                            (q(8, 7), q(0)), (q(1, 2), q(0)))
    for index, (fixed, free) in enumerate([({u: -1}, v), ({v: -7}, u),
                                            ({u: 1}, v), ({v: -1}, u)]):
        coordinate = sp.factor(doubled_weyl.subs(fixed))
        inverse, = sp.solve(coordinate - y, free)
        if index == 1:
            height = (u + c) / (1 + c*u)
            assert sp.cancel(coordinate - q(3, 14)*(1 + height)) == 0
        physical = metric.applyfunc(sp.cancel).subs(fixed).subs(free, inverse)
        a, b01, d, e = table[index]
        displayed = sp.Matrix([[a, b01, 0], [b01, d, 0], [0, 0, e]])
        assert (physical - displayed).applyfunc(sp.cancel) == sp.zeros(3)
        native = sp.Matrix(ring.adapted(index, y))
        block = -native[:2, :2] + native[:2, 2:] * native[2:, :2] / native[2, 2]
        frame = sp.Matrix(ring.rods[index].basis)
        reconstructed = frame * sp.diag(block, 0) * frame.T
        assert (physical - reconstructed).applyfunc(sp.cancel) == sp.zeros(3)
    print("All four fixed-basis tables and native reconstructions agree with Harmark (6.1).")


if __name__ == "__main__":
    check()
