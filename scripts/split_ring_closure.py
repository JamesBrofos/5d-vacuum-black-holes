"""Exact scalar identities for the two opposing split-corner product bounds."""

import sympy as sp


def equal(left, right):
    assert sp.cancel(left - right) == 0


def main():
    h, d, e, p, q = sp.symbols("h d e P Q", positive=True)
    y, w, z = d + h, e + h, d + h + e
    beta_sq, alpha_sq, extra_left, extra_right = sp.symbols(
        "beta_sq alpha_sq extra_left extra_right", nonnegative=True
    )
    slope_sq = sp.symbols("slope_sq", positive=True)
    for magnitude, time_sq, weight, other_length, opposite, extra in (
        (p, beta_sq, y, e, q, extra_left),
        (q, alpha_sq, w, d, p, extra_right),
    ):
        # At balance the determinant difference is nonnegative. Subtract the
        # unit-slope case, then split the bound into visibly positive terms.
        residue_offset = magnitude - 1
        determinant = residue_offset * (1 - magnitude + magnitude * time_sq)
        lower = residue_offset + 1 + 1 / residue_offset
        equal(magnitude * time_sq - lower,
              (determinant - magnitude * slope_sq
               + magnitude * (slope_sq - 1)) / residue_offset)
        equal(lower - 3, (residue_offset - 1)**2 / residue_offset)
        equal(lower / magnitude - 1 - 1 / magnitude**2,
              1 / (magnitude**2 * residue_offset))

        # Shifted time equation. Extra is the nonnegative inner time-jump
        # square divided by its rod length. The two residuals agree off shell.
        ratio = other_length / (z * opposite)
        original = 1 - (1 - ratio) * time_sq - weight * (1 - 1 / magnitude**2) - extra
        difference = ((1 - weight) * (time_sq - 1 - 1 / magnitude**2)
                      + (1 - 2 * weight) / magnitude**2 + extra)
        equal((ratio - weight) * time_sq - difference, original)

    # Upper bound minus lower bound for PQ, in manifestly negative form.
    equal(y * w - d * e, h * z)
    lower_product = y * w / (d * e * z**2)
    upper_product = d * e / (y * w * z**2)
    equal(lower_product - upper_product, h * (y * w + d * e) / (d * e * y * w * z))

    # The unequal lengths admitted by the earlier horizon/length exclusion.
    example = {h: sp.Rational(1, 100), d: sp.Rational(1, 100), e: sp.Rational(1, 5)}
    assert ((1-h)**2 * z**2 * d * e - 4*y**2*w**2).subs(example) > 0
    assert ((1-h)**2 - 16*h).subs(example) > 0
    assert lower_product.subs(example) > upper_product.subs(example)
    print("Both shifted-time identities and the strict split product gap passed exactly.")


if __name__ == "__main__":
    main()
