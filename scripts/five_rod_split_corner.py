"""Algebraic rotating points balancing either corner of the opposite-side diagram."""

from math import comb

import sympy as sp

from five_rod_split import SplitSystem


def check():
    j = sp.Symbol("j")
    q = sp.Rational
    u = q(3, 5)
    d_of_j = (2*u - j**2)/u**2
    polynomial = sp.Poly(126*d_of_j**3 + 1015*d_of_j**2 - 1175*d_of_j + 125, j)
    assert polynomial.is_irreducible
    coarse = (q(107, 100), q(108, 100))
    assert polynomial.count_roots(*coarse) == 1
    narrow = next(interval for interval, _ in polynomial.intervals(eps=q(1, 10**20))
                  if coarse[0] < interval[0] <= interval[1] < coarse[1])
    field = sp.QQ.alg_field_from_poly(polynomial)
    spin = field.unit
    u = field.convert(u)
    d = (2*u - spin**2)/u**2
    e = field.one
    h = 1-u-u*d*(3-u)/2
    vel = (1-h)/spin
    jump = u*d/spin
    zero = field.zero

    def positive(value):
        lo = hi = sp.S.Zero
        for coeff in field.convert(value).to_list():
            c = sp.Rational(coeff.numerator, coeff.denominator)
            prod = [x*y for x in (lo,hi) for y in narrow]
            lo, hi = min(prod) + c, max(prod) + c
        return lo > 0

    assert all(positive(x) for x in (d,e,h,spin))
    for reverse in (False, True):
        if reverse:
            model = SplitSystem(0,0,e,d,zero,spin,zero,vel,zero,zero,jump,zero)
        else:
            model = SplitSystem(0,0,d,e,spin,zero,vel,zero,jump,zero,zero,zero)
        assert model.h == h
        assert all(v == zero for v in model.symmetry())
        assert all(v == zero for v in model.lower_gauges())
        residues = model.endpoint_residues()
        assert all(positive(v*s) for v,s in zip(residues,(-1,1,-1,-1,1,1,-1,1)))
        ld, er = model.balance()
        assert (ld == zero and positive(er)) if reverse else (er == zero and positive(-ld))
        for i, row in enumerate(model.diagonal_spectral_residues()):
            left = [model.z[max(i-1,0)]-p for p in model.z]
            right = ([field.convert(-1 if i==0 else 1)]*4 if i in (0,4) else
                     [model.z[i]-p for p in model.z])
            coeffs = [zero]*4
            for k, value in enumerate(row):
                term = [value]
                for ell in range(4):
                    if ell == k:
                        continue
                    term = [x+y for x,y in zip([t*left[ell] for t in term]+[zero],
                                                [zero]+[t*right[ell] for t in term])]
                coeffs = [x+y for x,y in zip(coeffs,term)]
            sign = (-1)**(4-i) * (-1 if i==2 else 1)
            assert all(positive(sign*c/comb(3,k)) for k,c in enumerate(coeffs))
        print("split cubic, reflected" if reverse else "split cubic, direct",
              "all gauges, full symmetry, eight residues, five open rods and single balance.")


if __name__=="__main__":
    check()
