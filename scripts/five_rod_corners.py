"""Check the two five-rod corner contractions with arbitrary remaining matrix factors."""

import sympy as sp


def check():
    n, s = sp.symbols("n s")
    f0, f1, g0, g1, b0, b1 = sp.symbols("f0 f1 g0 g1 b0 b1")
    mat = sp.Matrix(3, 3, sp.symbols("M:9"))
    last = sp.eye(3)[:, 2]

    def finite(m):
        return sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -m, 1]])

    right = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    pairs = [
        (finite(n), (f0, f1), finite(n - 1), (0, 0), 2 - f1),
        (finite(n - 1), (g0, g1), right, (b0, b1), n - 1 + b1 + g1),
    ]
    for a, f, b, g, expected in pairs:
        u, v = last.T * a.inv(), last.T * b.inv()
        ca, cb = a * sp.Matrix([*f, 1]), b * sp.Matrix([*g, 1])
        alpha, beta = (u * cb)[0], (v * ca)[0]
        assert sp.expand(alpha + beta - expected) == 0

        def x(basis, pot):
            return basis * sp.Matrix([[-1, 0, pot[0]], [0, -1, pot[1]], [0, 0, s]]) * basis.inv()

        xa, xb = x(a, f), x(b, g)
        p = xa.inv() * xb
        pinv = xb.inv() * xa
        first = (u * mat * p.T * u.T)[0]
        second = (v * pinv * mat * v.T)[0]
        doubled_gap = -sp.cancel(s * (first + second)).subs(s, 0)
        claimed = (u * mat * u.T + v * mat * v.T - expected * u * mat * v.T)[0]
        assert sp.expand(doubled_gap - claimed) == 0
    print("Both corner contractions agree identically for all nine common-matrix entries.")


if __name__ == "__main__":
    check()
