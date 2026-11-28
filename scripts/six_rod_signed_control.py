"""Rational six-rod (2,1,0) witness and independent determinant expansion."""

from itertools import combinations

from flint import fmpz_mpoly_ctx
import sympy as sp


def rational_witness():
    """Build the individual common-endpoint matrices of LT (2020), eq. (119)."""
    rat = sp.Rational
    y = sp.Symbol("y")
    zero = sp.S.Zero
    identity = sp.eye(3)
    infinity_form = sp.diag(-1, 1, -1)
    slopes = (2, 1, 0)
    lengths = (rat(1, 9), rat(10, 189), rat(95, 189))
    jumps = (-rat(1, 18), -rat(5, 189), rat(10, 189))
    points = [zero, sp.S.One]
    for length in lengths:
        points.append(points[-1] + length)
    left = -sum(jumps)
    right = -sum(m * (length + m * x) for m, length, x in zip(slopes, lengths, jumps))
    bases = [
        identity,
        sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]]),
        *(sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -m, 1]]) for m in slopes),
        sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
    ]
    upper = [left, zero, *jumps]
    lower = [zero, zero, zero, zero, right]

    def endpoint(basis, spatial_jump, offset):
        adapted = sp.Matrix([[-1, 0, 0], [0, -1, spatial_jump], [0, 0, offset]])
        return basis * adapted * basis.inv()

    def clear(matrix):
        return matrix.applyfunc(sp.cancel)

    def residue(entry, point):
        return sp.cancel((y - point) * entry).subs(y, point) / 2

    transitions = []
    product = identity
    for i, point in enumerate(points):
        before = endpoint(bases[i], upper[i], y - point)
        after = endpoint(bases[i + 1], lower[i], y - point)
        transition = clear(before.inv() * after)
        transitions.append(transition)
        product = clear(product * transition)
    assert clear(infinity_form * product) == clear(infinity_form * product).T
    frame = clear(-infinity_form * product.T)
    residues = []
    for i, basis in enumerate(bases):
        adapted = clear(basis.inv() * frame * basis.inv().T)
        assert adapted == adapted.T and sp.cancel(adapted.det()) == -1
        diagonal = adapted[2, 2]
        numerator, denominator = sp.fraction(diagonal)
        lo = points[i - 1] if i else -sp.oo
        hi = points[i] if i < len(points) else sp.oo
        if i == 0:
            sample = hi - 1
        elif i == len(points):
            sample = lo + 1
        else:
            sample = (lo + hi) / 2
        assert sp.Poly(numerator, y).count_roots(lo, hi) == 0
        for root in sp.roots(denominator, y):
            assert not (lo < root < hi)
        assert sp.sign(diagonal.subs(y, sample)) == (-1 if i == 1 else 1)
        if 1 <= i <= 4:
            assert all(residue(adapted[2, j], points[i - 1]) == 0 for j in (0, 1))
        for point in points[max(i - 1, 0):min(i + 1, len(points))]:
            residues.append(residue(diagonal, point))
        if i < len(points):
            backwards = transitions[i].inv()
            frame = clear(backwards * frame * backwards.T)
    expected = [-rat(15, 44), -rat(1, 2), rat(1, 2), rat(31, 3), -rat(5, 2),
                rat(1), -rat(44, 19), rat(95, 124), -rat(19, 12), rat(15, 38)]
    assert residues == expected
    assert [-residues[i] - residues[i + 1] for i in (4, 6, 8)] == [
        rat(3, 2), rat(3651, 2356), rat(271, 228)
    ]
    print("The rational static (2,1,0) datum passes all matrix, gauge and open-rod checks.")
    print("Residues:", residues)


def spatial_determinant():
    """Cauchy–Binet from signed rank-one columns, without expanding matrix entries."""
    ring = fmpz_mpoly_ctx.get(["U", "R", "P", "V", "T", "B"])
    U, R, P, V, T, B = ring.gens()
    u = U + 2
    r = u + R + 1
    p = r + P
    v = V + 1
    w = v + T + B
    # Infinity, the two residue terms at Y, the two at Z, and the one at X.
    terms = [
        (1, (w, 0, w)), (-1, (w, 1, 0)),
        (r, (w, 0, 0)), (-r, (0, 1, -(v + T))),
        (u, (B, 1, 0)), (-u, (0, 0, w)),
        (-p, (w, w, -w * v)),
    ]

    def triple(a, b, c):
        return sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3]
                           - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3))

    determinant = sum(x * y * z * triple(a, b, c) ** 2
                      for (x, a), (y, b), (z, c) in combinations(terms, 3))
    assert determinant.total_degree() == 9
    assert len(determinant) == 1160 and min(determinant.coeffs()) == 1
    print("All 1,160 integer coefficients in the signed Cauchy–Binet expansion are positive.")


if __name__ == "__main__":
    rational_witness()
    spatial_determinant()
