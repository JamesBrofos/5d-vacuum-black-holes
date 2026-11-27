"""Test (16) at the exceptional n=3 rational witness in notes/exceptions-nonzero.md."""

import sympy as sp


def symmetry_numerator(n, d, f0, f1, j1, j2, w1, w2):
    """Return entry (0,2) of x(x-h)(x-h-d) (F_L - F_L.T), with x=2k, z1=0."""
    x = sp.Symbol("x")
    h = 1 - w1*j1 - w2*j2
    bases = [
        sp.eye(3),
        sp.Matrix([[-w1, -w2, 1], [1, 0, 0], [0, 1, 0]]),
        sp.Matrix([[1, 0, 0], [0, 1, 0], [0, -n, 1]]),
        sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
    ]
    # Endpoint values from (25), in units 8M/(3π)=1.
    junctions = [
        (0, (w2-f0, -w2*j1-f1), (0, 0)),
        (h, (j1, j2), (0, 0)),
        (h+d, (f0, f1), (n*f0-w1, w1*j2-n*(d+n*f1))),
    ]
    product = sp.eye(3)
    for i, (endpoint, left, right) in enumerate(junctions):
        y = x-endpoint
        # 2020 (106) evaluated at the common endpoint: P_i = X_left^-1 X_right.
        left_inverse = sp.Matrix([[-y, 0, left[0]], [0, -y, left[1]], [0, 0, 1]])
        right_block = sp.Matrix([[-1, 0, right[0]], [0, -1, right[1]], [0, 0, y]])
        transfer = (bases[i] * left_inverse * bases[i].inv()
                    * bases[i+1] * right_block * bases[i+1].inv())
        product = (product * transfer).applyfunc(sp.expand)

    # 2020 (119) or 2021 (10): F_L = -diag(-1,1,-1) (P_1 P_2 P_3)^T.
    return sp.expand(product[2, 0] - product[0, 2])


if __name__ == "__main__":
    r = sp.Rational
    defect = symmetry_numerator(
        3, r(1940253, 40000000), -r(13, 380), -r(646751, 40000000),
        r(949943, 1000000), -r(57, 500000), r(19, 20), -r(213, 380),
    )
    assert defect == -r(11373279997779, 1520000000000000)
    assert symmetry_numerator(0, r(9, 7), 0, 0, r(8, 7), 0, r(1, 2), 0) == 0
    print(f"Cleared (0,2) symmetry defect is {defect} at n=3 and zero at the n=0 control.")
