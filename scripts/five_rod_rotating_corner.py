"""Certify rotating n=1 full-symmetry data with B_ER=0, using rational intervals."""

from math import comb
from typing import NamedTuple

import sympy as sp

from five_rod_system import C, five


class Interval(NamedTuple):
    lo: sp.Rational
    hi: sp.Rational

    def plus(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def times(self, other):
        p = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(p), max(p))

    def scale(self, value):
        return (
            Interval(self.lo * value, self.hi * value)
            if value >= 0
            else Interval(self.hi * value, self.lo * value)
        )

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ValueError("interval denominator contains zero")
        return Interval(1 / self.hi, 1 / self.lo)

    def sup(self):
        return max(abs(self.lo), abs(self.hi))


ZERO = Interval(sp.S.Zero, sp.S.Zero)


def verify():
    q = sp.symbols("j w v f x g t")
    j, w, v, f, x, g, t = q
    d, e = sp.Rational(1, 100), sp.Rational(9, 7)
    system = five(1, d, e, j, sp.S.Zero, w, v, f, x, g, t)
    rows = system.symmetry().reshape(4, 3)
    # Sums of the 02 and 12 components in the spectral skew part vanish identically.
    for pair in (1, 2):
        assert sp.cancel(sum(rows[:, pair])) == 0
    selected = [
        rows[0, 1],
        rows[0, 2],
        rows[1, 0],
        rows[1, 1],
        rows[2, 1],
        rows[2, 2],
        system.balance()[1],
    ]
    fractions = [sp.cancel(expr).as_numer_denom() for expr in selected]
    polynomials = sp.Matrix([top for top, _ in fractions])
    jac = polynomials.jacobian(q)
    centre = list(
        map(
            sp.Rational,
            (
                "1.1524516420131486216900058388940475353",
                ".50701613670152839972951812191899390779",
                ".00029765429712328017011735172250680278024",
                ".0050147991724655278048111603596701525069",
                "-.0099897098625643981737062789161946295937",
                "-.0047171448753422476346938086371633497266",
                ".0094906446814394089541268839351886322327",
            ),
        )
    )
    radius = sp.Rational(1, 10**22)
    box = [Interval(m - radius, m + radius) for m in centre]
    powers = [[Interval(sp.S.One, sp.S.One)] for a in box]

    def enclose_poly(expression):
        out = ZERO
        for monomial, coeff in sp.Poly(expression, *q).terms():
            term = Interval(coeff, coeff)
            for i, power in enumerate(monomial):
                while len(powers[i]) <= power:
                    powers[i].append(powers[i][-1].times(box[i]))
                term = term.times(powers[i][power])
            out = out.plus(term)
        return out

    def enclose(expression):
        num, den = sp.cancel(expression).as_numer_denom()
        return enclose_poly(num).times(enclose_poly(den).reciprocal())

    at_centre = dict(zip(q, centre))
    # The operator T(x)=x-A P(x) is a contraction for the maximum norm, and
    # maps the closed box into itself. A and all bounds here are rational.
    A = jac.subs(at_centre).inv().applyfunc(lambda b: sp.floor(b * 10**25) / 10**25)
    assert A.det() != 0
    correction = A * polynomials.subs(at_centre)
    bounds = [[enclose_poly(jac[i, k]) for k in range(7)] for i in range(7)]
    row_sums = []
    for i in range(7):
        row = 0
        for k in range(7):
            entry = Interval(sp.Integer(i == k), sp.Integer(i == k))
            for ell in range(7):
                entry = entry.plus(bounds[ell][k].scale(-A[i, ell]))
            row += entry.sup()
        row_sums.append(row)
        assert abs(correction[i]) + row * radius < radius
    assert max(row_sums) < sp.Rational(1, 1000)
    for _, den in fractions:
        enclose_poly(den).reciprocal()
    # Each CQ residue has rank at most one since exactly one factor of its
    # product is singular and that factor has a rank-one residue. A nonzero
    # diagonal pivot implies R_ab = R_ap R_pb / R_pp. The two skew conditions
    # through this pivot imply the third one. At the last pole both through-
    # pivot conditions follow from the two exact sum identities above.
    for pole, pivot in enumerate((2, 0, 2, 2)):
        mat = -C @ system.adapted(0, system.z[pole], pole).T @ C
        enclose(mat[pivot, pivot]).reciprocal()

    assert enclose(system.h).lo > 0
    residues = [enclose(a) for a in system.endpoint_residues()]
    signs = (-1, -1, 1, 1, -1, 1, -1, 1)
    assert all(r.scale(sign).lo > 0 for r, sign in zip(residues, signs))
    inner = enclose(system.balance()[0])
    assert 152 < inner.lo < inner.hi < 153

    # Compute all 20 cubic Bernstein coefficients with rational intervals.
    # Signs of the common denominator and of the desired spectral entry are
    # constant on each open rod. Both semi-infinite intervals are compactified.
    spectral = system.diagonal_spectral_residues()
    starts = system.z
    min_bernstein = None
    for a, row in enumerate(spectral):
        left = (starts[a - 1] if a else starts[0]) - starts
        right = [sp.Integer(-1 if a == 0 else 1)] * 4 if a in (0, 4) else starts[a] - starts
        left = [enclose(s) for s in left]
        right = [enclose(s) for s in right]
        coeff = [ZERO] * 4
        for idx, r in enumerate(row):
            factors = [enclose(r)]
            for other_pole in range(4):
                if idx == other_pole:
                    continue
                factors = [
                    u.plus(v)
                    for u, v in zip(
                        [c.times(left[other_pole]) for c in factors] + [ZERO],
                        [ZERO] + [c.times(right[other_pole]) for c in factors],
                    )
                ]
            coeff = [u.plus(v) for u, v in zip(coeff, factors)]
        sign = (-1) ** (4 - a) * (-1 if a == 1 else 1)
        for k, c in enumerate(coeff):
            low = c.scale(sp.Rational(sign, comb(3, k))).lo
            assert low > 0
            min_bernstein = low if min_bernstein is None else min(min_bernstein, low)
    print("Rational contraction constant < 1/1000; box radius 10^-22; all twelve symmetry equations.")
    print("Rotating n=1, j2=0: B_ER=0, 152 < B_DE < 153, all eight endpoints and five whole rods.")
    print(
        "For display: largest Jacobian row bound",
        float(max(row_sums)),
        "smallest Bernstein lower bound",
        float(min_bernstein),
    )


if __name__ == "__main__":
    verify()
