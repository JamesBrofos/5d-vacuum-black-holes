"""Exact joint-balance obstruction on n=1, j2=0 from the five-rod matrices."""

from collections import Counter
import csv
from pathlib import Path

from flint import fmpz_mpoly_ctx
import sympy as sp
from sympy.polys.fields import field

from five_rod_system import five


def matrix_identities():
    d, e, j, w, v, f, x, g, t = sp.symbols("d e j w v f x g t")
    sys = five(1, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    h = sys.h
    X, s, u, p = d + x, d + e, d + h, d + e + h
    K = j * (f + g - h * v)
    M = K - h**2 - 2 * d * u - d + (d + 1) * t
    A = u**2 - X * (u + t)
    r, S, G = sys.endpoint_residues(), sys.symmetry(), sys.lower_gauges()
    spatial_d = (
        (d**2 - X * (d + t)) * (K - h**2)
        + X * (2 * d**2 + 2 * d * e + e**2 - t**2) - d**3 + d**2 * t
    )
    identities = [
        S[1] - 2 * r[0] * (f + g - v),
        u * p * S[2] - A * (j * v - d + t) - X * p**2,
        d * h * s * G[3] - spatial_d,
        G[5] - 2 * t * r[5] + X * (d + 1) * e / (d * u),
        2 * d * e * u * r[4] - (t * M - (d + 1) * e**2),
        2 * d * e * u * r[5] - (X * M + d * u**2),
        -2 * e * s * p * r[6] - (X * M - X * e * (s + 2 * u - t) + s * p**2),
        2 * e * s * p * r[7] - (s + 1) * (e**2 + X * (e - t)),
        4 * r[4] * r[5] + (d + 1) / d - M * G[5] / (d * e * u),
        4 * r[6] * r[7] + (s + 1) / s
        - X * (s + 1) * (j * S[10] - (s + 1) * S[11]) / (e * s**2 * p),
    ]
    for identity in identities:
        assert sp.cancel(identity) == 0
    print("Ten original-variable matrix identities, including both corner residue products.")


def elimination():
    # Polynomial fractions are first formed over Q(a,b,z). The conversions to
    # FLINT below check integrality and the exact canceled factors separately.
    R, a, b, z = field("a b z", sp.QQ)
    ctx = fmpz_mpoly_ctx.get(["a", "b", "z"])
    A, B, Z = ctx.gens()

    def integer_polynomial(poly):
        assert all(c.denominator == 1 for c in poly.values())
        return ctx.from_dict({k: int(c) for k, c in poly.items()})

    d = a**2 / (1 - a**2)
    s = b**2 / (1 - b**2)
    e = s - d
    u = e * (1 - b) / (b - a * z + a * z**2)
    t, X = e * z, a * u * z
    K_minus_h2 = 2 * d * u + d - (d + 1) * t + d * (e / a - u) / (a * z)
    D = (
        (d**2 - X * (d + t)) * K_minus_h2
        + X * (2 * d**2 + 2 * d * e + e**2 - t**2) - d**3 + d**2 * t
    )
    E = d * u / a + u**2 + 2 * s * u + s * e - X * (s + 2 * u - t) - s * (u + e) / b
    Delta = A * Z**2 - A * Z + B
    assert integer_polynomial(D.denom) == Z * (B - 1)**2 * Delta**2 * (B + 1)**3 * (A**2 - 1)**4
    assert integer_polynomial(E.denom) == (B + 1)**2 * (A**2 - 1)**2 * Delta**2
    P, rem = divmod(integer_polynomial(D.numer), A**2 * B * (A**2 - B**2))
    assert rem == 0
    Q, rem = divmod(integer_polynomial(E.numer), A * (A**2 - B**2))
    assert rem == 0
    assert P.degrees() == (6, 4, 6) and Q.degrees() == (3, 2, 4)
    result = P.resultant(Q, "z")
    V = (
        -(3 * A**3 + A**2 + 4 * A + 1) * B**4
        + (A**5 + 11 * A**3 + 4 * A**2 + 2 * A) * B**2
        - (3 * A**5 + A**4 + 4 * A**3 + A**2)
    )
    factors = (
        -A**4 * B**4 * (A**2 - 1)**4 * (B**2 - 1)**2 * (A**2 - B**2)**2
        * (A * B - A + B) * (4 * A * B - 2 * A + 1) * V
    )
    W, rem = divmod(result, factors)
    assert rem == 0 and W.degrees() == (10, 6, 0) and len(W) == 41
    coeff1 = A**5 + 11 * A**3 + 4 * A**2 + 2 * A
    coeff2 = -(3 * A**3 + A**2 + 4 * A + 1)
    coeff0 = -(3 * A**5 + A**4 + 4 * A**3 + A**2)
    assert V == coeff2 * B**4 + coeff1 * B**2 + coeff0
    assert coeff1**2 - 4 * coeff2 * coeff0 == A**3 * (A - 4) * (A**2 - 1)**2 * (A + 2)**2
    # The generators A,B in this one expression stand for the positive
    # variables a/(b-a), b/(1-b); multiply by (1+A)^10(1+B)^12.
    assert max(i + j for (i, j, _), c in W.terms()) == 12
    positive = sum(
        c * A**i * B**(i + j) * (1 + A)**(10 - i) * (1 + B)**(12 - i - j)
        for (i, j, _), c in W.terms()
    )
    assert len(positive) == 87 and min(positive.coeffs()) == 4 and max(positive.coeffs()) == 115572
    print("Eliminant of degrees 6 and 4. The last factor has 87 strictly positive coefficients.")
    return P, Q, V, W


def sample_signs(path):
    counts = Counter()
    minimum = None
    with path.open(newline="") as fd:
        for row in csv.DictReader(fd):
            if row["n"] != "1" or float(row["j2"]) != 0:
                continue
            d, e, h, X, Xt, N = (float(row[k]) for k in ("d", "e", "h", "X", "X_plus_t", "N"))
            inner, outer = (sum(abs(float(row[k])) for k in pair) for pair in (("rDp", "rEm"), ("rEp", "rRm")))
            scale = 2 * e * (d * (d + h) * abs(X) * inner + (d + e) * (d + e + h) * abs(Xt) * outer)
            signs = tuple((v > 0) - (v < 0) for v in (X, Xt, N))
            counts[signs] += 1
            if scale > 0:
                item = N / scale, d, e, float(row["j1"]), row["source"]
                if minimum is None or item[0] < minimum[0]:
                    minimum = item
    print("Numerical sample signs (X, X+t, N)", dict(counts))
    print("Minimum normalized N, d, e, j1, source", minimum)


if __name__ == "__main__":
    matrix_identities()
    elimination()
    path = Path(__file__).resolve().parents[1] / "data/five-rod-surfaces/n+1.csv"
    if path.exists():
        sample_signs(path)
